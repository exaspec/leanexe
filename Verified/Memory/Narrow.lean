module

public import LeanExe.Dialect.Bytes
public import LeanExe.Dialect.Build

@[expose] public section

/-! Narrow a word array whose only observation is the low byte of each
element. The position is a word throughout, including out-of-range writes. -/

namespace Verified.Memory

def lowBytes (a : Array UInt64) : LeanExe.Bytes := ⟨⟨a.map UInt64.toUInt8⟩⟩

theorem lowBytes_set (a : Array UInt64) (i v : UInt64) :
    (lowBytes a).set i v = lowBytes (a.set! i.toNat v) := by
  rw [Array.set!_eq_setIfInBounds]
  unfold lowBytes LeanExe.Bytes.set
  rw [Array.map_setIfInBounds, Array.setIfInBounds_def]
  by_cases h : i.toNat < (a.map UInt64.toUInt8).size
  · rw [dite_eq_left h]; erw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]; erw [dite_eq_right h]

theorem lowBytes_build (n : UInt64) (f : UInt64 → UInt64) :
    LeanExe.Bytes.build n f = lowBytes (LeanExe.build n f) := by
  simp [LeanExe.Bytes.build, lowBytes, LeanExe.build, Array.map_ofFn, Function.comp_def]

/-- Once the fold's step commutes with a representation change, its whole
result does as well, including the case of an empty input. -/
theorem foldMap {α β γ : Type} (φ : β → γ) (xs : Array α)
    (before : β → α → β) (after : γ → α → γ) (s : β)
    (step : ∀ t x, after (φ t) x = φ (before t x)) :
    xs.foldl after (φ s) = φ (xs.foldl before s) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction xs.toList generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, step, ih]

end Verified.Memory
