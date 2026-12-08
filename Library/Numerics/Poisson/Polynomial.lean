module

public import Library.Numerics.Poisson.Stability
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
Polynomial forcing and polynomial candidates.  For a real polynomial `A`, `antideriv2 A` is its
second antiderivative that vanishes with its derivative at 0, and `solution A L g₀ g₁` adds the
linear function that meets the boundary values, so that `solution_solves` gives a solution of
`-u'' = A` on `(0, L)` with `u 0 = g₀` and `u L = g₁` for every `L ≠ 0`.  `polynomial_certificate`
combines it with `poisson_stability` and `poisson_unique`: when a polynomial candidate `V` has
residual `|-V'' - A| ≤ ε` on `(0, L)` and boundary errors at most `δ`, the problem has a solution,
unique on `[0, L]`, and `V` lies within `δ + L² ε / 8` of it on `[0, L]`.
-/

namespace Library.Numerics.Poisson

open Set Polynomial

/-- A polynomial is regular on every `[0, L]`. -/
theorem regular_polynomial (L : ℝ) (p : ℝ[X]) : Regular L p.eval :=
  Regular.of_hasDerivAt (fun x => p.hasDerivAt x) (fun x => p.derivative.hasDerivAt x)

/-- The second derivative of a polynomial's function is the value of its second derivative. -/
theorem deriv_deriv_polynomial (p : ℝ[X]) (x : ℝ) :
    deriv (deriv p.eval) x = p.derivative.derivative.eval x :=
  deriv_deriv_of_hasDerivAt (fun x => p.hasDerivAt x) (fun x => p.derivative.hasDerivAt x) x

/-- The second antiderivative `Σᵢ Aᵢ / ((i + 1) (i + 2)) X^(i+2)` of `A`. -/
noncomputable def antideriv2 (A : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (A.natDegree + 1), C (A.coeff i / ((i + 1) * (i + 2))) * X ^ (i + 2)

theorem derivative_derivative_antideriv2 (A : ℝ[X]) :
    derivative (derivative (antideriv2 A)) = A := by
  unfold antideriv2
  conv_rhs => rw [A.as_sum_range_C_mul_X_pow]
  simp only [derivative_sum, derivative_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show i + 2 - 1 = i + 1 by omega, show i + 1 - 1 = i by omega]
  congr 2
  push_cast
  field_simp

theorem antideriv2_eval_zero (A : ℝ[X]) : (antideriv2 A).eval 0 = 0 := by
  simp [antideriv2, Polynomial.eval_finsetSum]

/-- The polynomial `g₀ + ((g₁ - g₀ + P(L)) / L) X - P` with `P = antideriv2 A`. -/
noncomputable def solution (A : ℝ[X]) (L g₀ g₁ : ℝ) : ℝ[X] :=
  C g₀ + C ((g₁ - g₀ + (antideriv2 A).eval L) / L) * X - antideriv2 A

/-- For every polynomial `A` and `L ≠ 0`, `solution A L g₀ g₁` solves `-u'' = A` on `(0, L)` with
`u 0 = g₀` and `u L = g₁`. -/
theorem solution_solves (A : ℝ[X]) {L : ℝ} (hL : L ≠ 0) (g₀ g₁ : ℝ) :
    Solves L A.eval g₀ g₁ (solution A L g₀ g₁).eval := by
  refine ⟨regular_polynomial L _, fun x _ => ?_, ?_, ?_⟩
  · rw [deriv_deriv_polynomial]
    simp [solution, derivative_derivative_antideriv2]
  · simp [solution, antideriv2_eval_zero]
  · simp only [solution, eval_sub, eval_add, eval_C, eval_mul, eval_X]
    field_simp
    ring

/-- The Dirichlet problem with a polynomial forcing has a solution for every `L ≠ 0`. -/
theorem poisson_exists (A : ℝ[X]) {L : ℝ} (hL : L ≠ 0) (g₀ g₁ : ℝ) :
    ∃ u, Solves L A.eval g₀ g₁ u :=
  ⟨_, solution_solves A hL g₀ g₁⟩

/-- A polynomial candidate `V` with residual `|-V''(t) - A(t)| ≤ ε` on `(0, L)` and boundary errors
`|V(0) - g₀| ≤ δ` and `|V(L) - g₁| ≤ δ` lies within `δ + L² ε / 8` on `[0, L]` of a solution of the
problem with forcing `A`, which exists and is unique on `[0, L]`. -/
theorem polynomial_certificate (A V : ℝ[X]) {L ε δ g₀ g₁ : ℝ} (hL : 0 < L)
    (hr : ∀ t ∈ Ioo 0 L, |-V.derivative.derivative.eval t - A.eval t| ≤ ε)
    (h₀ : |V.eval 0 - g₀| ≤ δ) (h₁ : |V.eval L - g₁| ≤ δ) :
    ∃ u, Solves L A.eval g₀ g₁ u ∧ (∀ w, Solves L A.eval g₀ g₁ w → EqOn w u (Icc 0 L)) ∧
      ∀ t ∈ Icc 0 L, |V.eval t - u t| ≤ δ + L ^ 2 / 8 * ε := by
  have hu := solution_solves A hL.ne' g₀ g₁
  refine ⟨_, hu, fun w hw => poisson_unique hu hw, ?_⟩
  exact poisson_stability hu (regular_polynomial L V)
    (fun t ht => by rw [deriv_deriv_polynomial]; exact hr t ht) h₀ h₁

end Library.Numerics.Poisson
