module

public import Library.Numerics.Poisson.Rectangle.Checker.Spec
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
Bivariate polynomials as functions of two variables.  Each section of `poly2 c n` is a univariate
polynomial, `upoly` of the coefficients `Σⱼ c_{ij} yʲ` in `x` or `Σᵢ c_{ij} xⁱ` in `y`
(`poly2_eq_x`, `poly2_eq_y`), so `poly2 c n` is regular on every rectangle (`poly2_regular`) and its
Laplacian is the value of the sections' second derivatives.  The coefficient of `tᵏ` of a second
derivative is `(k + 2)(k + 1) c_{k+2}` (`upoly_deriv2_eval`), which gives the residual
`-Δv - a` as the double sum of its coefficients `rc2 a v n i j` (`residual2_eq`).
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open Set
open _root_.Polynomial
open CodeLib.IEEE64 (value)
open Library.Numerics.Poisson.Rectangle (Regular2 laplacian)

/-- The univariate polynomial `Σ_{i<N} c_i Xⁱ`. -/
noncomputable def upoly (c : ℕ → ℝ) (N : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range N, C (c i) * X ^ i

theorem upoly_eval (c : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    (upoly c N).eval s = ∑ i ∈ Finset.range N, c i * s ^ i := by
  simp [upoly, eval_finsetSum]

theorem upoly_coeff {c : ℕ → ℝ} {N : ℕ} (hc : ∀ i, N ≤ i → c i = 0) (k : ℕ) :
    (upoly c N).coeff k = c k := by
  unfold upoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h : k < N
  · simp [h]
  · simp only [Finset.mem_range, h, ite_false]
    exact (hc k (by omega)).symm

theorem upoly_natDegree (c : ℕ → ℝ) {N : ℕ} (hN : 0 < N) : (upoly c N).natDegree < N := by
  have : (upoly c N).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (by simp only [Finset.mem_range] at hi; omega)
  omega

/-- The value of the second derivative of `upoly c N`, as the sum of its coefficients
`(i + 2)(i + 1) c_{i+2}`. -/
theorem upoly_deriv2_eval {c : ℕ → ℝ} {N : ℕ} (hc : ∀ i, N ≤ i → c i = 0) (s : ℝ) :
    (upoly c N).derivative.derivative.eval s =
      ∑ i ∈ Finset.range N, ((i : ℝ) + 2) * ((i : ℝ) + 1) * c (i + 2) * s ^ i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [upoly]
  have h1 := natDegree_derivative_le (upoly c N)
  have h2 := natDegree_derivative_le (derivative (upoly c N))
  have h3 := upoly_natDegree c hN
  rw [eval_eq_sum_range' (n := N) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative, coeff_derivative, upoly_coeff hc]
  push_cast
  ring

/-- The coefficients in `x` of `poly2 c n` at `y`. -/
noncomputable def bx (c : Array Float) (n : ℕ) (y : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, cf2 c n i j * y ^ j

/-- The coefficients in `y` of `poly2 c n` at `x`. -/
noncomputable def byy (c : Array Float) (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, cf2 c n i j * x ^ i

theorem cf2_zero_left {c : Array Float} {n i j : ℕ} (h : n ≤ i) : cf2 c n i j = 0 := by
  unfold cf2; rw [ite_eq_right (by omega)]

theorem cf2_zero_right {c : Array Float} {n i j : ℕ} (h : n ≤ j) : cf2 c n i j = 0 := by
  unfold cf2; rw [ite_eq_right (by omega)]

theorem bx_zero (c : Array Float) (n : ℕ) (y : ℝ) : ∀ i, n ≤ i → bx c n y i = 0 :=
  fun i hi => Finset.sum_eq_zero fun j _ => by rw [cf2_zero_left hi]; ring

theorem byy_zero (c : Array Float) (n : ℕ) (x : ℝ) : ∀ j, n ≤ j → byy c n x j = 0 :=
  fun j hj => Finset.sum_eq_zero fun i _ => by rw [cf2_zero_right hj]; ring

theorem poly2_eq_x (c : Array Float) (n : ℕ) (y : ℝ) :
    (fun s => poly2 c n s y) = fun s => (upoly (bx c n y) n).eval s := by
  funext s
  rw [upoly_eval]
  unfold poly2 bx
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem poly2_eq_y (c : Array Float) (n : ℕ) (x : ℝ) :
    (fun t => poly2 c n x t) = fun t => (upoly (byy c n x) n).eval t := by
  funext t
  rw [upoly_eval]
  unfold poly2 byy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

theorem deriv_poly_eval (p : ℝ[X]) : deriv (fun s => p.eval s) = fun s => p.derivative.eval s :=
  funext fun _ => p.deriv

/-- A bivariate polynomial is regular on every rectangle. -/
theorem poly2_regular (c : Array Float) (n : ℕ) (Lx Ly : ℝ) : Regular2 Lx Ly (poly2 c n) := by
  refine ⟨?_, fun y _ => ?_, fun y _ => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · unfold poly2
    fun_prop
  · rw [poly2_eq_x]; exact (upoly (bx c n y) n).differentiable.differentiableOn
  · rw [poly2_eq_x, deriv_poly_eval]
    exact (upoly (bx c n y) n).derivative.differentiable.differentiableOn
  · rw [poly2_eq_y]; exact (upoly (byy c n x) n).differentiable.differentiableOn
  · rw [poly2_eq_y, deriv_poly_eval]
    exact (upoly (byy c n x) n).derivative.differentiable.differentiableOn

/-- The Laplacian of a bivariate polynomial. -/
theorem laplacian_poly2 (c : Array Float) (n : ℕ) (x y : ℝ) :
    laplacian (poly2 c n) x y =
      ∑ i ∈ Finset.range n, ((i : ℝ) + 2) * ((i : ℝ) + 1) * bx c n y (i + 2) * x ^ i +
        ∑ j ∈ Finset.range n, ((j : ℝ) + 2) * ((j : ℝ) + 1) * byy c n x (j + 2) * y ^ j := by
  unfold laplacian
  rw [poly2_eq_x, poly2_eq_y, deriv_poly_eval, deriv_poly_eval, deriv_poly_eval,
    deriv_poly_eval]
  beta_reduce
  rw [upoly_deriv2_eval (bx_zero c n y), upoly_deriv2_eval (byy_zero c n x)]

/-- The residual's coefficient of `xⁱ yʲ`:
`-((i + 2)(i + 1) v_{i+2,j} + (j + 2)(j + 1) v_{i,j+2} + a_{ij})`. -/
noncomputable def rc2 (a v : Array Float) (n i j : ℕ) : ℝ :=
  -(((i : ℝ) + 2) * ((i : ℝ) + 1) * cf2 v n (i + 2) j +
    ((j : ℝ) + 2) * ((j : ℝ) + 1) * cf2 v n i (j + 2) + cf2 a n i j)

/-- **The residual of a bivariate polynomial candidate** is the double sum of its coefficients. -/
theorem residual2_eq (a v : Array Float) (n : ℕ) (x y : ℝ) :
    -laplacian (poly2 v n) x y - poly2 a n x y =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, rc2 a v n i j * x ^ i * y ^ j := by
  rw [laplacian_poly2]
  have t1 : ∑ i ∈ Finset.range n, ((i : ℝ) + 2) * ((i : ℝ) + 1) * bx v n y (i + 2) * x ^ i =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((i : ℝ) + 2) * ((i : ℝ) + 1) * cf2 v n (i + 2) j * x ^ i * y ^ j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold bx
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have t2 : ∑ j ∈ Finset.range n, ((j : ℝ) + 2) * ((j : ℝ) + 1) * byy v n x (j + 2) * y ^ j =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((j : ℝ) + 2) * ((j : ℝ) + 1) * cf2 v n i (j + 2) * x ^ i * y ^ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold byy
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [t1, t2]
  unfold poly2 rc2
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The boundary difference `v - g` is the double sum of the differences of the coefficients. -/
theorem diff2_eq (v g : Array Float) (n : ℕ) (x y : ℝ) :
    poly2 v n x y - poly2 g n x y =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (cf2 v n i j - cf2 g n i j) * x ^ i * y ^ j := by
  unfold poly2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Library.Numerics.Poisson.Rectangle.Checker
