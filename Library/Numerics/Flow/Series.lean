module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The comparison series of the flow enclosure.  For a matrix `A` and vectors `R` and `u`,
`bound A R u J s` is the vector `Σ_{j<J} s^(j+1)/(j+1)! A^j R + s^J/J! A^J u`.  It equals `u` at
`J = 0`, and `bound A R u (J + 1)` vanishes at `s = 0` and has the derivative
`A (bound A R u J s) + R`, so it is the integral from 0 of `A (bound A R u J) + R`.  With
nonnegative entries of `A`, `R`, and `u` the bound is nonnegative and increases with `s ≥ 0`.  The
facts about `A v` entry by entry, for a matrix of any shape, serve the proofs of the segment and
of the knot.
-/

namespace Library.Numerics.Flow

open Matrix

variable {ι κ : Type*}

/-- An entry of `A v` is at most the sum of the products of the absolute values. -/
theorem abs_mulVec_le [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) (i : ι) :
    |(A *ᵥ v) i| ≤ ∑ k, |A i k| * |v k| := by
  rw [mulVec_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun k _ => abs_mul _ _

/-- An entry of `A v` is at most the entry of `|A| b` for a bound `b` of `|v|`. -/
theorem abs_mulVec_le_of_le [Fintype κ] (A : Matrix ι κ ℝ) {v b : κ → ℝ} (h : ∀ k, |v k| ≤ b k)
    (i : ι) : |(A *ᵥ v) i| ≤ ∑ k, |A i k| * b k :=
  (abs_mulVec_le A v i).trans
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (abs_nonneg _))

/-- An entry of `A v` is at most the entry of `Ā |v|` for a bound `Ā` of `|A|`. -/
theorem abs_mulVec_le_mulVec [Fintype κ] {A Abar : Matrix ι κ ℝ} (hA : ∀ i k, |A i k| ≤ Abar i k)
    (v : κ → ℝ) (i : ι) : |(A *ᵥ v) i| ≤ (Abar *ᵥ fun k => |v k|) i := by
  refine (abs_mulVec_le A v i).trans ?_
  rw [mulVec_apply_eq_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hA i k) (abs_nonneg _)

/-- A matrix with nonnegative entries preserves the order of vectors. -/
theorem mulVec_le_mulVec [Fintype κ] {A : Matrix ι κ ℝ} (hA : ∀ i k, 0 ≤ A i k) {v w : κ → ℝ}
    (h : ∀ k, v k ≤ w k) (i : ι) : (A *ᵥ v) i ≤ (A *ᵥ w) i := by
  rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hA i k)

variable [Fintype ι]

/-- `iter A v j` is `A^j v`. -/
noncomputable def iter (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℕ → ι → ℝ
  | 0 => v
  | j + 1 => A *ᵥ iter A v j

theorem iter_zero (A : Matrix ι ι ℝ) (v : ι → ℝ) : iter A v 0 = v := rfl

theorem iter_succ (A : Matrix ι ι ℝ) (v : ι → ℝ) (j : ℕ) :
    iter A v (j + 1) = A *ᵥ iter A v j := rfl

theorem iter_nonneg {A : Matrix ι ι ℝ} {v : ι → ℝ} (hA : ∀ i k, 0 ≤ A i k) (hv : ∀ i, 0 ≤ v i)
    (j : ℕ) (i : ι) : 0 ≤ iter A v j i := by
  induction j generalizing i with
  | zero => exact hv i
  | succ j ih =>
    rw [iter_succ, mulVec_apply_eq_sum]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (ih k)

/-- The comparison bound of order `J` at `s`:
`Σ_{j<J} s^(j+1)/(j+1)! A^j R + s^J/J! A^J u`. -/
noncomputable def bound (A : Matrix ι ι ℝ) (R u : ι → ℝ) (J : ℕ) (s : ℝ) : ι → ℝ :=
  (∑ j ∈ Finset.range J, (s ^ (j + 1) / ((j + 1).factorial : ℝ)) • iter A R j) +
    (s ^ J / (J.factorial : ℝ)) • iter A u J

theorem bound_apply (A : Matrix ι ι ℝ) (R u : ι → ℝ) (J : ℕ) (s : ℝ) (i : ι) :
    bound A R u J s i =
      (∑ j ∈ Finset.range J, s ^ (j + 1) / ((j + 1).factorial : ℝ) * iter A R j i) +
        s ^ J / (J.factorial : ℝ) * iter A u J i := by
  simp only [bound, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The bound of order 0 is `u`. -/
theorem bound_order_zero (A : Matrix ι ι ℝ) (R u : ι → ℝ) (s : ℝ) : bound A R u 0 s = u := by
  simp [bound, iter_zero]

/-- A bound of positive order vanishes at `s = 0`. -/
theorem bound_at_zero (A : Matrix ι ι ℝ) (R u : ι → ℝ) (J : ℕ) (i : ι) :
    bound A R u (J + 1) 0 i = 0 := by
  rw [bound_apply]
  simp

theorem bound_nonneg {A : Matrix ι ι ℝ} {R u : ι → ℝ} (hA : ∀ i k, 0 ≤ A i k)
    (hR : ∀ i, 0 ≤ R i) (hu : ∀ i, 0 ≤ u i) (J : ℕ) {s : ℝ} (hs : 0 ≤ s) (i : ι) :
    0 ≤ bound A R u J s i := by
  rw [bound_apply]
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) ?_
  · exact mul_nonneg (div_nonneg (pow_nonneg hs _) (Nat.cast_nonneg _)) (iter_nonneg hA hR j i)
  · exact mul_nonneg (div_nonneg (pow_nonneg hs _) (Nat.cast_nonneg _)) (iter_nonneg hA hu J i)

/-- If `(h Aᵢᵢ)^J ≥ J!`, the last term of the comparison already reaches `uᵢ`.  In particular
`u = rad + m` with `m ≥ 0` rules out the strict tube test at this order. -/
theorem le_bound_of_diag {A : Matrix ι ι ℝ} {R u : ι → ℝ} (hA : ∀ i k, 0 ≤ A i k)
    (hR : ∀ i, 0 ≤ R i) (hu : ∀ i, 0 ≤ u i) {J : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (i : ι) (hdiag : (J.factorial : ℝ) ≤ (h * A i i) ^ J) : u i ≤ bound A R u J h i := by
  have diag : ∀ j, A i i ^ j * u i ≤ iter A u j i := by
    intro j
    induction j with
    | zero => simp [iter_zero]
    | succ j ih =>
      rw [pow_succ', mul_assoc, iter_succ, mulVec_apply_eq_sum]
      exact (mul_le_mul_of_nonneg_left ih (hA i i)).trans
        (Finset.single_le_sum (f := fun k => A i k * iter A u j k)
          (fun k _ => mul_nonneg (hA i k) (iter_nonneg hA hu j k)) (Finset.mem_univ i))
  rw [bound_apply]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => mul_nonneg
    (div_nonneg (pow_nonneg hh _) (Nat.cast_nonneg _)) (iter_nonneg hA hR j i)) ?_
  calc
    _ ≤ (h * A i i) ^ J / J.factorial * u i :=
      le_mul_of_one_le_left (hu i) ((one_le_div (by positivity)).mpr hdiag)
    _ = h ^ J / J.factorial * (A i i ^ J * u i) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (diag J) (by positivity)

/-- The bound increases with `s ≥ 0`. -/
theorem bound_mono {A : Matrix ι ι ℝ} {R u : ι → ℝ} (hA : ∀ i k, 0 ≤ A i k)
    (hR : ∀ i, 0 ≤ R i) (hu : ∀ i, 0 ≤ u i) (J : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (i : ι) : bound A R u J s i ≤ bound A R u J t i := by
  rw [bound_apply, bound_apply]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst _) (Nat.cast_nonneg _))
      (iter_nonneg hA hR j i)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst _) (Nat.cast_nonneg _))
      (iter_nonneg hA hu J i)

theorem mulVec_bound (A : Matrix ι ι ℝ) (R u : ι → ℝ) (J : ℕ) (s : ℝ) :
    A *ᵥ bound A R u J s =
      (∑ j ∈ Finset.range J, (s ^ (j + 1) / ((j + 1).factorial : ℝ)) • iter A R (j + 1)) +
        (s ^ J / (J.factorial : ℝ)) • iter A u (J + 1) := by
  simp only [bound, mulVec_add, mulVec_sum, mulVec_smul, iter_succ]

theorem hasDerivAt_pow_div_factorial (j : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (j + 1) / ((j + 1).factorial : ℝ)) (s ^ j / (j.factorial : ℝ))
      s := by
  have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  refine ((hasDerivAt_pow (j + 1) s).div_const ((j + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- The derivative of the bound of order `J + 1` is `A` applied to the bound of order `J`, plus
`R`. -/
theorem hasDerivAt_bound (A : Matrix ι ι ℝ) (R u : ι → ℝ) (J : ℕ) (s : ℝ) (i : ι) :
    HasDerivAt (fun t => bound A R u (J + 1) t i) ((A *ᵥ bound A R u J s) i + R i) s := by
  have h : HasDerivAt (fun t => bound A R u (J + 1) t i)
      ((∑ j ∈ Finset.range (J + 1), s ^ j / (j.factorial : ℝ) * iter A R j i) +
        s ^ J / (J.factorial : ℝ) * iter A u (J + 1) i) s := by
    simp only [bound_apply]
    exact (HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow_div_factorial j s).mul_const _).fun_add
      ((hasDerivAt_pow_div_factorial J s).mul_const _)
  refine h.congr_deriv ?_
  rw [mulVec_bound, Finset.sum_range_succ']
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iter_zero]
  ring

end Library.Numerics.Flow
