module

public import DirectX86.TypedBody

/-! Typed scalar call through the native return instruction. The result
is independent of the scratch words in the newly allocated frame. -/

@[expose] public section

open X86 X86.User X86.Demo Wasm
namespace LeanExe.X86.Native.Typed
open LeanExe.X86.Link LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch

structure Checked (m : Module) (im : Native.Image) (i : Nat) (fn : Function) where
  off : Nat
  here : im.entries[m.imports.length+i]? = some off
  n : Nat
  body : List UInt8
  frame : checkFlow im.code im.entries (m.imports.length+i) fn.numParams n body
    (fn.numParams+fn.locals.length) = true
  valid : Body fn n body

def inspect (m : Module) (im : Native.Image) (i : Nat) (fn : Function) :
    Option (Checked m im i fn) := do
  let idx := m.imports.length+i
  let k := fn.numParams
  let ⟨off, here⟩ ← (im.entries[idx]?).attach
  let (n, body) := Dynamic.recover im.code im.entries idx k
  let r := k+fn.locals.length
  let text := Copy.window k body r
  let plan ← check text (fn.params ++ fn.locals) n fn.body [] (Control.localStart k fn.locals.length)
  let [t] ← pure plan.out | none
  if ok : fn.params.all scalar = true ∧ fn.locals.all scalar = true ∧ r ≤ n ∧
      Control.checkZero text k fn.locals.length ∧ fn.results = [t] ∧ plan.out = [t] ∧
      plan.last = 15*k+body.length ∧ checkFlow im.code im.entries idx k n body r then
    return ⟨off, here, n, body, ok.2.2.2.2.2.2.2,
      ⟨t, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, plan.packed, ok.2.2.2.2.1, plan.floor, plan.depth, by
        rw [← ok.2.2.2.2.2.1, ← ok.2.2.2.2.2.2.1]
        exact plan.proof⟩⟩
  else none

def Call (m : Module) (im : Native.Image) (e : Disk) (pos i : Nat) (fn : Function) : Prop :=
  let idx := m.imports.length+i
  let stop := im.entries[idx+1]?.getD im.code.size
  ∃ off t, im.entries[idx]? = some off ∧ fn.params.all scalar = true ∧ fn.results = [t] ∧
    let size := readWord im.code (off+34)
    let charge := readWord im.code (off+1)
    RejectsLinked e (pos+off) (stop-off) size charge ∧
    ∀ args, ∃ y depth, Encodes t (bits y) y ∧ Source m i fn args y depth ∧
      ∀ {X : Setting} {a : IntRegs} {v : MachineView} {start count : Nat}
        {sp bp p q balance : U64} {caller scratch : Words},
        MappedCall e (pos+off) (stop-off) size (size/8) X a v start count sp bp p q
          balance caller args scratch →
        Budget.restartSafe X.config → charge ≤ balance.toNat → fn.numParams ≤ count → 0 < count →
        Path X (Copy.Success X a v (caller 2).toBitVec p q balance bp sp count args (bits y)) a v

variable {m : Module} {im : Native.Image} {fn : Function} {e : Disk} {pos i : Nat}

theorem Source.unique {args : Words} {y z : Value} {d g : Nat}
    (s : Source m i fn args y d) (t : Source m i fn args z g) : y = z := by
  have a := s g (m.initialStore : Store Unit) {} []
  rw [Nat.add_comm g d] at a
  have eq := a.symm.trans (t d m.initialStore {} [])
  exact (List.cons.inj (Result.Success.inj eq).1).1

theorem Checked.call (h : Checked m im i fn) (image : compile m = .ok im)
    (same : im.code.data.toList = e.bytes pos im.code.size)
    (lookup : m.funcs[i]? = some fn) : Call m im e pos i fn := by
  obtain ⟨off, here, n, body, frame, valid⟩ := h
  obtain ⟨reject, stop, size, space, checks, contract, mapped⟩ :=
    linkedFrame image same lookup here frame
  refine ⟨off, valid.result, here, valid.scalarParams, valid.results, reject, ?_⟩
  intro args
  obtain ⟨y, enc, src, _⟩ := valid.run lookup args args
  refine ⟨y, valid.depth, enc, src, ?_⟩
  rw [← stop, Nat.add_sub_cancel_left, size]
  intro X a v start count sp bp p q balance caller scratch init policy paid room nonempty
  obtain ⟨z, _, second, path⟩ := valid.run lookup args scratch
  rw [Source.unique src second]
  exact Copy.invokeAt contract policy paid (init.layout mapped) checks room nonempty space
    (Nat.le_add_right _ _)
    (path X start bp)

#print axioms inspect
#print axioms Checked.call

end LeanExe.X86.Native.Typed
