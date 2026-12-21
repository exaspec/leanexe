module

public import DirectX86.EmitSpan
public import DirectX86.Module

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm

set_option maxRecDepth 12000

variable {α β : Type} {a b c : Builder} {pol : Policy}

theorem frame_write {p n : Nat} (run : (patch p n).run a = .ok ((),b)) :
    p+4 ≤ a.code.size ∧ n < 2^31 ∧ b = {a with code := put32 a.code p n} := by
  simp only [patch, StateT.run, StateT.bind, StateT.pure, Bind.bind, Pure.pure, get, getThe,
    MonadStateOf.get, StateT.get, Except.bind, Except.pure, here] at run
  split at run
  · rename_i good
    obtain ⟨room, small⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨of_decide_eq_true room, of_decide_eq_true small, (Prod.mk.inj (Except.ok.inj run)).2.symm⟩
  · contradiction

namespace Stays

theorem field {f : Frame} {p : Nat} {n : Nat}
    (pos : p = f.reservePos ∨ p = f.budgetPos) : Stays (ending f) (patch p n) := by
  intro a b x run
  obtain ⟨room, _, rfl⟩ := frame_write run
  refine ⟨Nat.le_of_eq (placed_size _ _ _ room).symm, fun _ => Nat.le_refl _, ?_, id, id, Or.inl⟩
  intro i _ keep
  cases pos with
  | inl eq => exact placed_other _ _ _ _ room (eq.symm ▸ keep.1)
  | inr eq => exact placed_other _ _ _ _ room (eq.symm ▸ keep.2)

theorem slots_reset (n : Nat) :
    Stays whole (modify fun b => {b with slots := n}) := by
  intro a b x run
  cases run
  exact ⟨Nat.le_refl _, by intro; contradiction, fun _ _ _ => rfl, id, id, Or.inl⟩

theorem jcc_t (cc : UInt8) (l : Label) : Stays pol (jcc cc l) := rel_t _ _
theorem jump_t (l : Label) : Stays pol (jump l) := rel_t _ _

scoped macro "span_step" : tactic =>
  `(tactic| first
    | assumption
    | apply raw_t | apply slot_t | apply here_t | apply fresh_t | apply mark_t
    | apply rel_t | apply jcc_t | apply jump_t | apply get_t
    | apply ret | apply fail | apply lift | apply choose | apply forList | apply forRange
    | apply Stays.bind)

scoped macro "span_steps" : tactic =>
  `(tactic| with_reducible (repeat' first | span_step | intro))

theorem loadA_t (i : Nat) : Stays pol (loadA i) := by unfold loadA; span_steps
theorem loadC_t (i : Nat) : Stays pol (loadC i) := by unfold loadC; span_steps
theorem saveA_t (i : Nat) : Stays pol (saveA i) := by unfold saveA; span_steps
theorem move_t (j i : Nat) : Stays pol (moveSlot j i) := by unfold moveSlot loadA saveA; span_steps
theorem constant_t (i : Nat) (v : UInt64) : Stays pol (constant i v) := by
  unfold constant saveA
  span_steps

scoped macro "range_step" : tactic =>
  `(tactic| first
    | apply loadA_t | apply loadC_t | apply saveA_t | apply move_t | apply constant_t
    | span_step)

scoped macro "range_steps" : tactic =>
  `(tactic| with_reducible (repeat' first | range_step | intro))

theorem narrow_t (t : ValueType) : Stays pol (narrow t) := by unfold narrow; range_steps
theorem fault_t (f : Frame) (n : UInt8) : Stays pol (fault f n) := by unfold fault; range_steps
theorem stub_t (i : Nat) : Stays pol (importStub i) := by unfold importStub; range_steps
theorem access_t (f : Frame) (i : Nat) (off : UInt32) (width : UInt8) (write : Bool) :
    Stays pol (access f i off width write) := by unfold access; range_steps
theorem pages_t (i : Nat) (grow : Bool) : Stays pol (pages i grow) := by unfold pages; range_steps
theorem global_t (i j : Nat) (write : Bool) (t : ValueType) :
    Stays pol (global i j write t) := by unfold global narrow; range_steps
theorem invoke_t (f : Frame) (i pos n : Nat) : Stays pol (invoke f i pos n) := by
  unfold invoke
  range_steps

theorem enter_t (fn : Function) : Stays whole (enter fn) := by
  unfold enter
  with_reducible (repeat' first | apply slots_reset | range_step | intro)

theorem leave_t (f : Frame) (n : Nat) : Stays (ending f) (leave f n) := by
  unfold leave
  with_reducible (repeat' first
    | apply fault_t | (apply field; first | exact .inl rfl | exact .inr rfl)
    | range_step | intro)

theorem register_t (f : Frame) {n : Nat} (t : Runtime.Tree n) :
    Stays (ending f) (registerBody f t) := by
  unfold registerBody loadArgs
  with_reducible (repeat' first | apply leave_t | range_step | intro)

end Stays

#print axioms Stays.leave_t
#print axioms Stays.register_t

end LeanExe.X86.Native.Interval
