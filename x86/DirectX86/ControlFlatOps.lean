module

public import DirectX86.ControlFlat
public import DirectX86.ControlSeries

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

theorem predicate (c : Condition) : One c.op := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ =>
    cases c with
    | zero => simp only [Condition.op, execOne.eq_def, values]; split <;> rfl
    | binary r =>
      cases r <;> simp only [Condition.op, Relation.op, execOne.eq_def, values] <;>
        split <;> rfl

theorem linear {p : Program} {k n h : Nat} {a : Linear.Effect}
    (ok : Linear.analyze k n h p = some a) : Uniform p := by
  induction p generalizing h a with
  | nil => exact empty
  | cons i p ih =>
    rw [Linear.analyze] at ok
    obtain ⟨op, found, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, rest, _⟩ := Option.bind_eq_some_iff.mp ok
    rw [← Linear.parsed found]
    exact cons (linearOp op) (ih rest)

theorem series {m : Module} {im : Image} {entry arity k n want last off h : Nat}
    {body : List UInt8} {p : Program}
    (s : Series m im entry arity k n body want last off h p) : Uniform p := by
  induction s with
  | done _ valid _ _ _ => exact linear valid
  | step _ _ _ valid _ _ _ _ _ ih => exact append (linear valid) (cons (call _) ih)

#print axioms linearOp
#print axioms predicate
#print axioms series

end LeanExe.X86.Native.Control.Flat
