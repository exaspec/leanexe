module

public import Demos.Navigation.Bounds

@[expose] public section
namespace Demos.Navigation.Model
open Library.Numerics.LinearAlgebra.Symmetric Matrix

variable {n : ℕ} {L W U : Mat n n}

theorem diag_bounds (h : Bracket L W U) (i : Fin n) :
    L i i ≤ W i i ∧ W i i ≤ U i i := by
  have a := h.1 (Pi.single i 1)
  have b := h.2 (Pi.single i 1)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply] at a b
  exact ⟨a, b⟩

/-- The last diagonal of the augmented state decreases by the squared
innovation distance. Interval subtraction of two successive bounds
encloses that distance even without independence between the bounds. -/
theorem distance_bounds {L' W' U' : Mat n n} (h : Bracket L W U)
    (k : Bracket L' W' U') (i : Fin n) :
    L i i - U' i i ≤ W i i - W' i i ∧ W i i - W' i i ≤ U i i - L' i i :=
  ⟨sub_le_sub (diag_bounds h i).1 (diag_bounds k i).2,
    sub_le_sub (diag_bounds h i).2 (diag_bounds k i).1⟩

private theorem pair_form (P : Mat n n) (hs : Pᵀ = P) (i j : Fin n) (t : ℝ) :
    let v : Fin n → ℝ := Pi.single i (1 : ℝ) + Pi.single j t
    v ⬝ᵥ (P *ᵥ v) = P i i + 2 * P i j * t + P j j * t^2 := by
  have eq : P j i = P i j := congrArg (fun a : Mat n n => a i j) hs
  simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    mulVec, dotProduct_single, eq]
  ring

/-- Extract an arbitrary off-diagonal entry directly from the order.
For j the final index this bounds the mean in coordinate i. -/
theorem entry_bounds (h : Bracket L W U)
    (l : Lᵀ = L) (w : Wᵀ = W) (u : Uᵀ = U) (i j : Fin n) :
    (2 * W i j - L i j - U i j)^2 ≤ (U i i - L i i) * (U j j - L j j) := by
  have hj := diag_bounds h j
  refine coordinate_width _ _ (U i j - L i j) (2*W i i - L i i - U i i) _
    (2*W j j - L j j - U j j) (sub_nonneg.mpr (hj.1.trans hj.2)) ?_
  intro t
  let v : Fin n → ℝ := Pi.single i (1 : ℝ) + Pi.single j t
  have low := h.1 v
  have high := h.2 v
  have eq (P : Mat n n) (hP : Pᵀ = P) :
      v ⬝ᵥ (P *ᵥ v) = P i i + 2 * P i j * t + P j j * t^2 := pair_form P hP i j t
  rw [eq L l, eq W w] at low
  rw [eq W w, eq U u] at high
  constructor <;> linarith only [low, high]

private theorem error_form (E : Mat n n) (v : Fin n → ℝ) :
    v ⬝ᵥ (E *ᵥ v) = ∑ i, ∑ j, v i * E i j * v j := by
  simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Outward padding of a point matrix by the row sums of a symmetric
error budget gives a bracket in quadratic-form order. -/
theorem pad_bracket (W M R : Mat n n) (sym : ∀ i j, R i j = R j i)
    (err : ∀ i j, -R i j ≤ W i j - M i j ∧ W i j - M i j ≤ R i j) :
    let D := Matrix.diagonal (fun i => ∑ j, R i j)
    Bracket (M - D) W (M + D) := by
  intro D
  have diag (v : Fin n → ℝ) : v ⬝ᵥ (D *ᵥ v) = ∑ i, (∑ j, R i j) * v i ^ 2 := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [show (D *ᵥ v) i = (∑ j, R i j) * v i from mulVec_diagonal _ v i]
    ring
  have back : ∀ i j, -R i j ≤ (M - W) i j ∧ (M - W) i j ≤ R i j := by
    intro i j
    rw [Matrix.sub_apply]
    constructor <;> linarith only [(err i j).1, (err i j).2]
  constructor
  · intro v
    have h := pad_bound (M-W) R sym back v
    rw [← error_form, Matrix.sub_mulVec, dotProduct_sub, ← diag] at h
    rw [Matrix.sub_mulVec, dotProduct_sub]
    linarith only [h]
  · intro v
    have h := pad_bound (W-M) R sym err v
    rw [← error_form, Matrix.sub_mulVec, dotProduct_sub, ← diag] at h
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith only [h]

#print axioms pad_bracket
#print axioms entry_bounds
#print axioms distance_bounds
end Demos.Navigation.Model
