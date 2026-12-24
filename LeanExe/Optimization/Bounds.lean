module

public import LeanExe.Optimization.Walk
public import LeanExe.ProofKit.Locals

@[expose] public section

/-! Remove proved-false upper bound checks. Preserve the write of the
checked length, even when it is only used after the guard. -/

namespace LeanExe.Optimization.Bounds

open Wasm

theorem fixedSize (n limit : UInt64) (lt : n < limit) (i : Nat)
    (reject tail : Program) :
    SameCode (.constI64 n :: .localTee i :: .constI64 limit :: .geUI64 ::
      .iff 0 0 reject [] :: tail) (.constI64 n :: .localSet i :: tail) := by
  intro fuel m σ st s env
  have safe : ¬n ≥ limit := UInt64.not_le.mpr lt
  cases fuel with
  | zero => apply Or.inl; simp only [exec, execOne.eq_def]
  | succ f =>
    by_cases hp : i < s.params.length <;> by_cases hl : i < s.params.length + s.locals.length <;>
      simp only [exec, execOne.eq_def, Locals.set?, hp, hl, safe,
        ne_eq, not_true_eq_false, ↓reduceIte, List.take_zero, List.drop_zero, List.nil_append] <;>
      first | exact .inl rfl | exact .inr ⟨_, _, rfl, rfl⟩

def fixed : Rule
  | .constI64 n, .localTee i :: .constI64 limit :: .geUI64 ::
      .iff 0 0 reject [] [] [] :: tail =>
    if h : n < limit then
      ⟨_, fixedSize n limit h i reject tail⟩
    else ⟨_, SameCode.refl _⟩
  | _, _ => ⟨_, SameCode.refl _⟩

end LeanExe.Optimization.Bounds
