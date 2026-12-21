module

public import DirectX86.Response
public import DirectX86.Artifact

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type}

def reported (h : Host α) : TrapReason → Option UInt32
  | .unreachable => some 1
  | .outOfBoundsMemory => some 2
  | .integerDivideByZero => some 3
  | .host msg => some (h.failure msg)
  | _ => none

def matchesResult (m : Module) (im : Native.Image) (X : _root_.X86.Demo.Setting) (s : Site)
    (h : Host α) (x : Machine) (st : Store α) : ObservableOutcome → Machine → Prop
  | .done vs => Returned m im X s h x st 0 vs.reverse
  | .trapped reason => fun y =>
    ∃ code, reported h reason = some code ∧ Returned m im X s h x st code [] y

def interval (trace : Nat → List (Request α)) (i n : Nat) : List (Request α) :=
  (List.range' i n).flatMap trace

/-- The invariant advances along one fixed source execution.  Each segment
must fetch at least one instruction and match a nonempty source prefix. -/
def Continues (X : _root_.X86.Demo.Setting)
    (host : Request α → Machine → (Machine → Prop) → Prop)
    (x : Machine) (trace : Nat → List (Request α)) : Prop :=
  ∃ inv : Nat → Machine → Prop, inv 0 x ∧ ∀ i a, inv i a →
    ∃ n, Instruction X a (Runs X host (inv (i+n+1)) (interval trace i (n+1)))

/-- The fuel interpreter supplies many existing source proofs.  A
conclusive result must have a finite small-step derivation. -/
def Corresponds (m : Module) (im : Native.Image) (start : Source α)
    (r : Result α) : Prop :=
  r = .OutOfFuel ∨ ∃ bound xs last out, Prefix m im bound start xs last ∧
    terminal last out ∧ result last out = r

structure Simulation (m : Module) (im : Native.Image) (X : _root_.X86.Demo.Setting)
    (s : Site) (h : Host α) (x : Machine) (start : Source α) : Prop where
  safe : start.config.Safe
  finishAt : ∀ {n}, n ≤ s.budget.toNat → ∀ xs last out,
    Prefix m im n start xs last → terminal last out →
    Runs X (callbackAt m im X s h n)
      (matchesResult m im X s h x last.config.store.wasm out) xs x
  exhaustAt : ∀ {n}, n ≤ s.budget.toNat → ∀ xs st,
    StoppedAt m im s.budget.toNat n start xs st →
    Runs X (callbackAt m im X s h n) (Returned m im X s h x st 4 []) xs x
  divergeAt : ∀ {n}, n ≤ s.budget.toNat → ∀ run trace,
    Infinite m im n start run trace → Continues X (callbackAt m im X s h n) x trace

section
variable {m : Module} {im : Native.Image} {X : _root_.X86.Demo.Setting}
    {s : Site} {h : Host α} {x : Machine} {start : Source α}

theorem Simulation.exhaust (sim : Simulation m im X s h x start) :
    ∀ xs st, Stopped m im s.budget.toNat start xs st →
    Runs X (callback m im X s h) (Returned m im X s h x st 4 []) xs x :=
  sim.exhaustAt (Nat.le_refl _)

theorem Simulation.diverge (sim : Simulation m im X s h x start) :
    ∀ run trace, Infinite m im s.budget.toNat start run trace →
    Continues X (callback m im X s h) x trace :=
  sim.divergeAt (Nat.le_refl _)

theorem Simulation.finish
    (sim : Simulation m im X s h x start) :
    ∀ xs last out, Prefix m im s.budget.toNat start xs last → terminal last out →
      Runs X (callback m im X s h)
        (matchesResult m im X s h x last.config.store.wasm out) xs x :=
  sim.finishAt (Nat.le_refl _)

end

def Covered (m : Module) (im : Native.Image) (s : Site) (start : Source α) :=
  ∀ xs b, Prefix m im s.budget.toNat start xs b → b.charges.sum ≤ s.stackBytes

def Reserved (m : Module) (im : Native.Image) (s : Site) (env : HostEnv α)
    (i : Nat) (st : Store α) (args : List Value) :=
  ∀ a, beginCall m im env i st args a → Covered m im s a

def Implements (m : Module) (im : Native.Image) : Prop :=
  ∀ {world : Type} (h : Host world) X s x i st args,
    h.resolved m → h.stable X → h.responsive m im X →
    Start m im X s h i st args x →
    (∃ off, im.entries[i]? = some off ∧ x.a.rip = Dispatch.pc s.code off) →
    Reserved m im s h.env i st args →
    ∃ start, beginCall m im h.env i st args start ∧
      (∀ fuel, Corresponds m im start (run fuel m i st args.reverse h.env)) ∧
      Simulation m im X s h x start

/-- The execution obligation for successful ordinary compilation. -/
def CompilerCorrect : Prop :=
  ∀ (src obj : ByteArray) (m : Module), Encoding.Spec.Validity.Module m →
    Encoding.decode src = .ok m → Native.Object.compileObject src = .ok obj →
    ∃ im info, Native.compile m = .ok im ∧ Native.Object.describe m im = .ok info ∧
      obj = Native.Object.elf im.code info ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧ Implements m im

end LeanExe.X86.Execution
