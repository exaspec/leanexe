module

public import DirectX86.PackedEmit
public import DirectX86.Module

@[expose] public section

namespace LeanExe.X86.Native.Packed
open Wasm

scoped macro "emit_step" : tactic =>
  `(tactic| first
    | assumption
    | apply raw_same | apply slot_same | apply here_same | apply fresh_same | apply mark_same
    | apply rel_same | apply jcc_same | apply jump_same | apply patch_same
    | apply loadA_same | apply loadC_same | apply saveA_same | apply move_same | apply constant_same
    | apply ret | apply fail | apply lift | apply choose | apply forList | apply forRange
    | apply Packed.bind)

scoped macro "same_emit" : tactic =>
  `(tactic| with_reducible (repeat' first | emit_step | intro))

theorem narrow_same (t : ValueType) : Same (narrow t) (narrow t) := by
  unfold narrow
  same_emit

theorem fault_same (f : Frame) (n : UInt8) : Same (fault f n) (fault f n) := by
  unfold fault
  same_emit

theorem stub_same (i : Nat) : Same (importStub i) (importStub i) := by
  unfold importStub
  same_emit

theorem access_same (f : Frame) (i : Nat) (off : UInt32) (width : UInt8) (write : Bool) :
    Same (access f i off width write) (access f i off width write) := by
  unfold access
  same_emit

theorem pages_same (i : Nat) (grow : Bool) : Same (pages i grow) (pages i grow) := by
  unfold pages
  same_emit

theorem global_same (i j : Nat) (write : Bool) (t : ValueType) :
    Same (global i j write t) (global i j write t) := by
  unfold global narrow
  same_emit

theorem invoke_same (f : Frame) (i pos n : Nat) : Same (invoke f i pos n) (invoke f i pos n) := by
  unfold invoke
  same_emit

theorem set_slots_same (n : Nat) : Same (modify fun b => {b with slots := n})
    (modify fun b => {b with slots := n}) := by intro; rfl

theorem read_same {α : Type} {f : Builder → Build α} {g : State → Emit PackedText α}
    (rest : ∀ b, Same (f b) (g (pack b))) :
    Same (get >>= f) (get >>= g) := by
  intro b
  exact rest b b

theorem enter_same (fn : Function) : Same (enter fn) (enter fn) := by
  unfold enter
  with_reducible (repeat' first | apply set_slots_same | emit_step | intro)

theorem leave_same (f : Frame) (n : Nat) : Same (leave f n) (leave f n) := by
  unfold leave
  with_reducible (repeat' first | apply read_same | apply fault_same | emit_step | intro)
  all_goals dsimp only [pack]; same_emit

theorem loads_same (n : Nat) : Same (loadArgs n) (loadArgs n) := by
  unfold loadArgs
  same_emit

theorem register_same (f : Frame) {n : Nat} (t : Runtime.Tree n) :
    Same (registerBody f t) (registerBody f t) := by
  unfold registerBody
  with_reducible (repeat' first | apply leave_same | apply loads_same | emit_step | intro)

#print axioms enter_same
#print axioms leave_same
#print axioms register_same
#print axioms invoke_same

end LeanExe.X86.Native.Packed
