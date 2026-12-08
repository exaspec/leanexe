module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec

@[expose] public section

/-!
The real specification of the interval matrix product.  An array `A` of `m k` binary64 words
stores the matrix `M = mat m k A` by rows, and the ends `lo` and `hi` of `k p` words store the
matrices `L = mat k p lo` and `U = mat k p hi`.  The admissible inputs are the matrices `Z` with
`L ≤ Z ≤ U` entrywise, and entry `(i, j)` of `M Z` is the dot product of row `i` of `M` with column
`j` of `Z`, so its range over the box is the range of the interval dot product's specification
over the box of column `j`: from `(M⁺ L + M⁻ U)ᵢⱼ` to `(M⁺ U + M⁻ L)ᵢⱼ`, with `M⁺ = max(M, 0)` and
`M⁻ = min(M, 0)` entrywise (`prodLower_apply`, `prodUpper_apply`, `image_prod_entry`).
`prod_mem_box` states that every entry of `M Z` lies in its range for every `Z` of the box at once.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (mat sel_parts)
open scoped Matrix

/-- Valid input of the product: `m`, `k`, and `p` below `2^32`, `A` of `m k` finite elements, and
`lo` and `hi` of `k p` finite elements with the value of `lo[e]` at most that of `hi[e]`. -/
def ValidProd (A lo hi : Array Float) (m k p : ℕ) : Prop :=
  m < 2 ^ 32 ∧ k < 2 ^ 32 ∧ p < 2 ^ 32 ∧ A.size = m * k ∧ lo.size = k * p ∧ hi.size = k * p ∧
    (∀ e < m * k, Finite A[e]!.toBits) ∧
    ∀ e < k * p, Finite lo[e]!.toBits ∧ Finite hi[e]!.toBits ∧
      value lo[e]!.toBits ≤ value hi[e]!.toBits

/-- The order of the floating-point sums: the products of row `i` of `A` with the ends of column
`j` of the box that the weights' signs select, the lower ends for `up = false` and the upper ends
for `up = true`, each product and each sum rounded to nearest in binary64, added left to right over
`t` from `0.0`. -/
def rowColSum (up : Bool) (A lo hi : Array Float) (k p i j : ℕ) : Float :=
  (List.range k).foldl (fun acc t => acc + A[i * k + t]! *
    (if 0.0 ≤ A[i * k + t]! then (if up then hi[t * p + j]! else lo[t * p + j]!)
      else (if up then lo[t * p + j]! else hi[t * p + j]!))) 0.0

/-- The lower bound `M⁺ L + M⁻ U` of `M Z` over the box `L ≤ Z ≤ U`. -/
noncomputable def prodLower {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (L U : Matrix (Fin k) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Affine.posPart M * L + Affine.negPart M * U

/-- The upper bound `M⁺ U + M⁻ L` of `M Z` over the box `L ≤ Z ≤ U`. -/
noncomputable def prodUpper {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (L U : Matrix (Fin k) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Affine.posPart M * U + Affine.negPart M * L

/-- Entry `(i, j)` of `M Z` is the dot product of row `i` of `M` with column `j` of `Z`. -/
theorem mul_apply_col {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (Z : Matrix (Fin k) (Fin p) ℝ)
    (i : Fin m) (j : Fin p) : (M * Z) i j = M i ⬝ᵥ Zᵀ j := by
  simp [Matrix.mul_apply, dotProduct]

/-- Entry `(i, j)` of `prodLower` is the interval dot product's `lowerEnd` for row `i` of `M` and
column `j` of the box. -/
theorem prodLower_apply {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (L U : Matrix (Fin k) (Fin p) ℝ)
    (i : Fin m) (j : Fin p) : prodLower M L U i j = lowerEnd (M i) (Lᵀ j) (Uᵀ j) := by
  simp only [prodLower, Affine.posPart, Affine.negPart, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    lowerEnd, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => (sel_parts (M i t) (L t j) (U t j)).1.symm

/-- Entry `(i, j)` of `prodUpper` is the interval dot product's `upperEnd` for row `i` of `M` and
column `j` of the box. -/
theorem prodUpper_apply {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (L U : Matrix (Fin k) (Fin p) ℝ)
    (i : Fin m) (j : Fin p) : prodUpper M L U i j = upperEnd (M i) (Lᵀ j) (Uᵀ j) := by
  simp only [prodUpper, Affine.posPart, Affine.negPart, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    upperEnd, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => (sel_parts (M i t) (L t j) (U t j)).2.symm

/-- A column of a matrix of the box lies in the box of the column. -/
theorem col_mem {k p : ℕ} {L U Z : Matrix (Fin k) (Fin p) ℝ}
    (hZ : ∀ t j, L t j ≤ Z t j ∧ Z t j ≤ U t j) (j : Fin p) :
    Zᵀ j ∈ Set.Icc (Lᵀ j) (Uᵀ j) :=
  ⟨fun t => (hZ t j).1, fun t => (hZ t j).2⟩

/-- **All entries at once.**  For every `Z` of the box, every entry of `M Z` lies between the
entries of `prodLower` and `prodUpper`. -/
theorem prod_mem_box {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) {L U Z : Matrix (Fin k) (Fin p) ℝ}
    (hZ : ∀ t j, L t j ≤ Z t j ∧ Z t j ≤ U t j) (i : Fin m) (j : Fin p) :
    prodLower M L U i j ≤ (M * Z) i j ∧ (M * Z) i j ≤ prodUpper M L U i j := by
  rw [prodLower_apply, prodUpper_apply, mul_apply_col]
  exact ⟨lowerEnd_le (col_mem hZ j), le_upperEnd (col_mem hZ j)⟩

/-- **The exact range of each entry.**  For `L ≤ U` entrywise, the values of `(M Z)ᵢⱼ` over the box
`L ≤ Z ≤ U` form the interval from `(M⁺ L + M⁻ U)ᵢⱼ` to `(M⁺ U + M⁻ L)ᵢⱼ`. -/
theorem image_prod_entry {m k p : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) {L U : Matrix (Fin k) (Fin p) ℝ}
    (h : ∀ t j, L t j ≤ U t j) (i : Fin m) (j : Fin p) :
    (fun Z : Matrix (Fin k) (Fin p) ℝ => (M * Z) i j) ''
        {Z | ∀ t j, L t j ≤ Z t j ∧ Z t j ≤ U t j} =
      Set.Icc (prodLower M L U i j) (prodUpper M L U i j) := by
  ext x
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    exact prod_mem_box M hZ i j
  · intro hx
    have hlu : Lᵀ j ≤ Uᵀ j := fun t => h t j
    rw [prodLower_apply, prodUpper_apply, ← image_dot_box (M i) (Lᵀ j) (Uᵀ j) hlu] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨Matrix.of fun t c => if c = j then z t else L t c, fun t c => ?_, ?_⟩
    · by_cases hc : c = j
      · subst hc
        simp only [Matrix.of_apply, ite_true]
        exact ⟨hz.1 t, hz.2 t⟩
      · simp only [Matrix.of_apply, hc, ite_false]
        exact ⟨le_rfl, h t c⟩
    · show (M * Matrix.of fun t c => if c = j then z t else L t c) i j = M i ⬝ᵥ z
      rw [mul_apply_col]
      congr 1
      funext t
      simp [Matrix.transpose_apply, Matrix.of_apply]

end Library.Numerics.LinearAlgebra.Inflated.MatMul
