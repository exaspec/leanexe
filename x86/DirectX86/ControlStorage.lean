module

public import DirectX86.ControlCompiler

/-! A caller supplies memory for the selected machine frame and its
callees. The storage requirement contains no execution premise. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

inductive Storage where
  | scalar
  | temporaries
  | direct
  | descendants (calls : Program) (bound : Nat → Control.Depth)

def storage (m : Module) (im : Native.Image) (i : Nat) (fn : Function) : Storage :=
  if Typed.useScalar m fn && !im.verifyCall m i fn then
    if Typed.needsDepth m fn then .descendants (fn.body ++ Control.sites fn) Control.Depth.limit
    else if Typed.transfers fn || Typed.calls fn then .descendants (fn.body ++ Control.sites fn) (fun _ => .unlimited)
    else .scalar
  else if Control.recursive m fn && !im.verifyCall m i fn then
    .descendants (Control.sites fn) Control.Depth.limit
  else if Control.usesRoute m fn && !im.verifyCall m i fn then
    .descendants (Control.sites fn) (fun _ => .unlimited)
  else if im.nested m i fn then
    if needsSeries m fn then .descendants fn.body (fun _ => .unlimited) else .direct
  else .temporaries

def Storage.ready (plan : Storage) (m : Module) (im : Native.Image) (e : Disk)
    (pos i : Nat) (fn : Function) (off fuel : Nat) (X : Setting) (v : MachineView)
    (base count : Nat) (sp bp low p q balance : U64) : Prop :=
  let idx := m.imports.length+i
  let stop := im.entries[idx+1]?.getD im.code.size
  let charge := readWord im.code (off+1)
  match plan with
  | .scalar => low = bp
  | .temporaries =>
    ∃ tmp, Temporaries e (pos+off) (stop-off) (extraWords m idx fn)
      X v (base+off) count sp bp p q low tmp
  | .direct =>
    ∀ j target, Instruction.call (m.imports.length+j) ∈ fn.body →
      im.entries[m.imports.length+j]? = some target →
      let childStop := im.entries[m.imports.length+j+1]?.getD im.code.size
      let childSize := readWord im.code (target+34)
      charge + readWord im.code (target+1) ≤ balance.toNat ∧
      ∃ inner saves tmp, Subframe e (pos+target) (childStop-target) childSize (childSize/8)
        X v (base+target) inner low bp p saves tmp
  | .descendants calls bound =>
    Control.Available m im e pos X v base bp low p (balance - Bits.ofNat 64 charge)
      calls (bound fuel)

inductive Convention where
  | words
  | typed

def convention (m : Module) (im : Native.Image) (i : Nat) (fn : Function) : Convention :=
  if Typed.useScalar m fn && !im.verifyCall m i fn then .typed else .words

abbrev Invocation (abi : Convention) (m : Module) (idx : Nat) (fn : Function) {α : Type}
    (st : Store α) (host : HostEnv α) (fuel : Nat) (args : Words) (y : UInt64) : Prop :=
  match abi with
  | .words => run fuel m idx st (arguments fn.numParams args).reverse host = .Success [.i64 y] st
  | .typed => ∃ v, Typed.bits v = y ∧
      run fuel m idx st (Typed.params fn.params args).reverse host = .Success [v] st

/-- The same path postcondition holds for every checked function.
The arguments, source fuel, store and host are chosen by the caller.
The budget-rejection rule is independent of source success. -/
def Implements (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat)
    (fn : Function) (plan : Storage) (abi : Convention := .words) : Prop :=
  let idx := m.imports.length+i
  let stop := im.entries[idx+1]?.getD im.code.size
  ∃ off, im.entries[idx]? = some off ∧
    let size := readWord im.code (off+34)
    let charge := readWord im.code (off+1)
    RejectsLinked e (pos+off) (stop-off) size charge ∧
    ∀ {α : Type} {st : Store α} {host : HostEnv α} {fuel : Nat} {args : Words} {y : UInt64},
      Invocation abi m idx fn st host fuel args y →
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {base count : Nat}
        {sp bp low p q balance : U64} {caller scratch : Words},
        MappedCall e (pos+off) (stop-off) size (size/8) X a v (base+off) count sp bp p q
          balance caller args scratch →
        plan.ready m im e pos i fn off fuel X v base count sp bp low p q balance →
        base+stop ≤ low.toNat → low.toNat ≤ bp.toNat →
        (q.toNat + 8*count ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat) →
        Budget.restartSafe X.config → charge ≤ balance.toNat →
        fn.numParams ≤ count → 0 < count →
        Path X (Copy.Success X a v (caller 2).toBitVec p q balance low sp count args y) a v

end LeanExe.X86.Link
