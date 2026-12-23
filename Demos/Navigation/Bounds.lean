module

public import Demos.Navigation.Model
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Demos.Navigation.Model
open Library.Numerics.LinearAlgebra.Symmetric

/-- The diagonal padding budget for a symmetric entrywise error bound.
The same inequality applied to -E gives the other side. -/
theorem pad_bound {n : ℕ} (E R : Mat n n) (sym : ∀ i j, R i j = R j i)
    (h : ∀ i j, -R i j ≤ E i j ∧ E i j ≤ R i j) (x : Fin n → ℝ) :
    (∑ i, ∑ j, x i * E i j * x j) ≤ ∑ i, (∑ j, R i j) * x i ^ 2 := by
  have one (i j : Fin n) :
      x i * E i j * x j ≤ (R i j * x i ^ 2 + R j i * x j ^ 2) / 2 := by
    rw [sym j i]
    have ha : 0 ≤ R i j + E i j := by linarith [(h i j).1]
    have hb : 0 ≤ R i j - E i j := by linarith [(h i j).2]
    linarith only [mul_nonneg ha (sq_nonneg (x i - x j)),
      mul_nonneg hb (sq_nonneg (x i + x j))]
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j) ?_
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => R j i * x j ^ 2)]
  simp only [Finset.sum_mul]
  exact le_of_eq (by ring)

/-- The two opposite quadratic-form inequalities on a principal 2 by 2
block, evaluated on (1,t) and (1,-t). Diagonal terms of the error and
cross terms of the width cancel. The error e is twice the deviation of
the off-diagonal entry from the endpoint midpoint. -/
theorem coordinate_width (di dj cross a e c : ℝ) (hj : 0 ≤ dj)
    (h : ∀ t : ℝ, -(di + 2*cross*t + dj*t^2) ≤ a + 2*e*t + c*t^2 ∧
        a + 2*e*t + c*t^2 ≤ di + 2*cross*t + dj*t^2) :
    e ^ 2 ≤ di * dj := by
  have aux (t : ℝ) : 2*e*t ≤ di + dj*t^2 := by
    linarith only [(h t).2, (h (-t)).1]
  rcases hj.eq_or_lt with h0 | hp
  · subst dj
    by_cases he : e = 0
    · simp [he]
    · have hh := aux ((di + 1) / (2*e))
      rw [mul_div_cancel₀ _ (show 2 * e ≠ 0 from mul_ne_zero (by norm_num) he)] at hh
      linarith
  · have hh := aux (e / dj)
    field_simp at hh
    linarith

/-- A decision away from the threshold is stable under the enclosure.
An inconclusive result is intentionally absent from the conclusions. -/
theorem gate_decision {l d u g : ℝ} (h : l ≤ d ∧ d ≤ u) :
    (u ≤ g → d ≤ g) ∧ (g < l → g < d) :=
  ⟨fun hu => h.2.trans hu, fun hl => lt_of_lt_of_le hl h.1⟩

#print axioms pad_bound
#print axioms coordinate_width
end Demos.Navigation.Model
