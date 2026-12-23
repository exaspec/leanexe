module

public import DirectX86.ControlFlat

/-! Local numbering is preserved by checked word instructions, including
the operand prefix underneath a nested call. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control.Flat
open LeanExe.X86.Slot

theorem linearOp (op : Linear.Op) : One op.instr := by
  cases op with
  | read i => exact localRead i
  | write tee i => exact localWrite i tee
  | lit =>
    intro α fuel m st s host
    cases fuel <;> rw [execOne.eq_def, execOne.eq_def] <;> rfl
  | nop =>
    intro α fuel m st s host
    cases fuel <;> rw [execOne.eq_def, execOne.eq_def] <;> rfl
  | drop =>
    intro α fuel m st s host
    cases fuel <;> simp only [Linear.Op.instr, execOne.eq_def, values] <;> cases s.values <;> rfl
  | bin b =>
    intro α fuel m st s host
    cases fuel with
    | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
    | succ => cases b <;> simp only [Linear.Op.instr, source, execOne.eq_def, values] <;> split <;> rfl
  | shift b =>
    intro α fuel m st s host
    cases fuel with
    | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
    | succ => cases b <;> simp only [Linear.Op.instr, ShiftKind.op, execOne.eq_def, values] <;> split <;> rfl

#print axioms linearOp

end LeanExe.X86.Native.Control.Flat
