module

public import Demos.Navigation.Control
public import Demos.Navigation.Extraction
public import Library.Numerics.Filters.Kalman.Soundness

@[expose] public section
namespace Demos.Navigation
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open CodeLib.IEEE64 (Finite value)

set_option exponentiation.threshold 4096

private theorem half : realOf 0.5 = 1 / 2 := by
  have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
  simp only [realOf, hb, value, hs]
  push_cast
  norm_num

private theorem radius {i : Interval} {d w : ℝ} (hi : Contains i (Real.sqrt d))
    (h : w^2 ≤ d) : Encloses (make (-i.hi) i.hi) w := by
  have a := (Real.sqrt_le_sqrt h).trans hi.2.2.2.2
  rw [Real.sqrt_sq_eq_abs] at a
  intro ok
  apply (make_sound ok).2.2.2
  · rw [(neg_value hi.2.2.1).2]
    exact (abs_le.mp a).1
  · exact (abs_le.mp a).2

/-- The arithmetic at the end of coordinate, before substituting matrix
indices. The product uses widths of two diagonals, even if the two
off-diagonal values happen to be in reverse order. -/
private theorem endpoints (l u b c x y : Float) (w : ℝ)
    (ha : 0 ≤ realOf u - realOf l) (hb : 0 ≤ realOf c - realOf b)
    (err : (2*w - realOf x - realOf y)^2 ≤ (realOf u-realOf l) * (realOf c-realOf b)) :
    let a := sub (point u) (point l)
    let d := sub (point c) (point b)
    let width := mul (clamp a 0.0 a.hi) (clamp d 0.0 d.hi)
    let root := Library.Numerics.Interval.sqrt (clamp width 0.0 width.hi)
    let total := add (point x) (point y)
    root.status = 0 → Encloses (mul (point 0.5) (add total (make (-root.hi) root.hi))) w := by
  intro a d width root total ok
  have ea := binary64_laws.clip (encloses_sub (binary64_laws.pt u) (binary64_laws.pt l)) ha
  have ed := binary64_laws.clip (encloses_sub (binary64_laws.pt c) (binary64_laws.pt b)) hb
  have er := encloses_sqrt (binary64_laws.clip (encloses_mul ea ed) (mul_nonneg ha hb))
  have et := encloses_add (binary64_laws.pt x) (binary64_laws.pt y)
  have out := encloses_mul (binary64_laws.pt 0.5) (encloses_add et (radius (er ok) err))
  rw [half, show 1 / 2 * (realOf x + realOf y + (2*w - realOf x - realOf y)) = w by ring] at out
  exact out

/-- Interpret each stored endpoint in row-major order. -/
noncomputable def stored (a : Array Float) : Mat 7 7 :=
  fun i j => realOf a[(7 * i.val.toUInt64 + j.val.toUInt64).toNat]!

/-- Whenever the stored matrices enclose the ideal matrix W in the
symmetric order, every coordinate successfully returned by the executable
contains its ideal mean, including all floating-point rounding. -/
theorem coordinate_sound (s : Track) (W : Mat 7 7) (i : Fin 6)
    (br : Model.Bracket (stored s.lower) W (stored s.upper))
    (lo : (stored s.lower).transpose = stored s.lower) (mid : W.transpose = W)
    (hi : (stored s.upper).transpose = stored s.upper) :
    Encloses (coordinate s i.val.toUInt64) (W i.castSucc 6) := by
  have bound := Model.entry_bounds br lo mid hi i.castSucc 6
  have a := Model.diag_bounds br i.castSucc
  have b := Model.diag_bounds br 6
  have index : ∀ j : Fin 6, 7 * j.val.toUInt64 + j.val.toUInt64 = 8 * j.val.toUInt64 := by
    decide +kernel
  simp only [stored, Fin.val_castSucc, index i] at a b bound
  unfold coordinate
  split
  · dsimp only
    split
    · rename_i good
      simp only [Bool.and_eq_true, beq_iff_eq] at good
      exact endpoints _ _ _ _ _ _ _ (sub_nonneg.mpr (a.1.trans a.2))
        (sub_nonneg.mpr (b.1.trans b.2)) bound good.1.1
    · simp [Encloses, rejected]
  · simp [Encloses, rejected]

/-- Given the distance enclosure, the executable makes the same decision
as the real comparison. -/
theorem decision_sound {s coast : Track} {g : Float} {d : ℝ} (h : Decision s coast g)
    (ok : s.status = 0) (hg : Finite g.toBits) (hd : Contains s.distance d) :
    (s.verdict = 1 ∧ d ≤ realOf g) ∨ (s.verdict = 2 ∧ realOf g < d) := by
  rcases h ok with ⟨v, yes⟩ | ⟨v, no, _⟩
  · exact Or.inl ⟨v, hd.2.2.2.2.trans ((le_iff_value hd.2.2.1 hg).mp yes)⟩
  · exact Or.inr ⟨v, lt_of_lt_of_le ((lt_iff_value hg hd.2.1).mp no) hd.2.2.2.1⟩

#print axioms coordinate_sound
#print axioms decision_sound
end Demos.Navigation
