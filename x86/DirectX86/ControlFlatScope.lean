module

public import DirectX86.ControlFlat
public import DirectX86.ControlWhile

/-! Packing the frame commutes with structured control, including loop
restarts. The proof does not assume that a loop terminates. -/

@[expose] public section

open Wasm
namespace LeanExe.X86.Native.Control.Flat

variable {pa ra : Nat} {ps rs : List ValueType} {p q : Program}

theorem block (h : Uniform p) : One (.block pa ra p ps rs) := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ f =>
    simp only [execOne.eq_def, h f m st s host, values]
    cases exec f m st s p host with
    | Break n _ _ => cases n <;> rfl
    | _ => rfl

theorem branch (l : Uniform p) (r : Uniform q) : One (.iff pa ra p q ps rs) := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ f =>
    simp only [execOne.eq_def, values]
    cases s.values with
    | nil => rfl
    | cons v vs =>
      cases v <;> try rfl
      rename_i c
      have h : Uniform (if c ≠ 0 then p else q) := by split <;> assumption
      have same := h f m st {s with values := vs} host
      simp only [pack] at same ⊢
      rw [same]
      cases exec f m st {s with values := vs} (if c ≠ 0 then p else q) host with
      | Break n _ _ => cases n <;> rfl
      | _ => rfl

theorem loop (h : Uniform p) : One (.loop pa ra p ps rs) := by
  intro α fuel m st s host
  induction fuel generalizing st s with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ f ih =>
    rw [execOne_loop_succ f m st (pack s) host pa ra p ps rs,
      execOne_loop_succ f m st s host pa ra p ps rs, h f m st s host]
    cases exec f m st s p host with
    | Break n t u =>
      cases n with
      | zero => exact ih t {u with values := u.values.take pa ++ s.values.drop pa}
      | succ => rfl
    | _ => rfl

theorem breakIf (i : Nat) : One (.br_if i) := by
  intro α fuel m st s host
  cases fuel with
  | zero => rw [execOne.eq_def, execOne.eq_def]; rfl
  | succ =>
    simp only [execOne.eq_def, values]
    split <;> rfl

theorem br (i : Nat) : One (.br i) := by
  intro α fuel m st s host
  cases fuel <;> rw [execOne.eq_def, execOne.eq_def] <;> rfl

theorem exit (h : Uniform p) {d : Nat} {i : Instruction} (kind : i = .ret ∨ i = .br d) :
    Uniform (p ++ i :: q) := by
  intro α fuel m st s host
  rw [exec_append, exec_append, h]
  cases exec fuel m st s p host with
  | Fallthrough =>
    rcases kind with rfl | rfl <;> cases fuel <;>
      simp only [out, exec, execOne.eq_def, values]
  | _ => rfl

#print axioms loop
#print axioms branch
#print axioms exit

end LeanExe.X86.Native.Control.Flat
