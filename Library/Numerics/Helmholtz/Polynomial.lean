module

public import Library.Numerics.Helmholtz.Stability
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
Existence for polynomial forcing.  For a polynomial `p` and `κ ≠ 0`, the polynomial
`P = -Σ_{j ≤ deg p} (-1)ʲ p^{(2j)} / κ^{2j+2}` solves `-P'' - κ² P = p` (`particular_solves`): the
sum telescopes, and `p^{(2j)}` vanishes past the degree.  `P` need not be periodic.  The function
`jumpFix κ L d₀ d₁`, a combination of `cos(κ (x - L/2))` and `sin(κ (x - L/2))` with
`-h'' - κ² h = 0`, has the jumps `h(0) - h(L) = d₀` and `h'(0) - h'(L) = d₁` when
`sin(κ L / 2) ≠ 0`, so `P - jumpFix` with the jumps of `P` solves the periodic problem
(`helmholtz_exists`).  With `helmholtz_unique` and `helmholtz_stability'`, a polynomial candidate
is within the stability bound of the problem's unique solution (`polynomial_certificate`).
-/

namespace Library.Numerics.Helmholtz

open Set Real
open _root_.Polynomial

/-- The polynomial particular solution `-Σ_{j ≤ deg p} (-1)ʲ p^{(2j)} / κ^{2j+2}`. -/
noncomputable def particular (κ : ℝ) (p : ℝ[X]) : ℝ[X] :=
  -∑ j ∈ Finset.range (p.natDegree + 1), C ((-1) ^ j / κ ^ (2 * j + 2)) * derivative^[2 * j] p

theorem particular_solves {κ : ℝ} (hκ : κ ≠ 0) (p : ℝ[X]) :
    -derivative (derivative (particular κ p)) - C (κ ^ 2) * particular κ p = p := by
  have hD : ∀ j, derivative (derivative (derivative^[2 * j] p)) = derivative^[2 * (j + 1)] p := by
    intro j
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  let f : ℕ → ℝ[X] := fun j => C ((-1) ^ j / κ ^ (2 * j)) * derivative^[2 * j] p
  have hterm : ∀ j, C ((-1) ^ j / κ ^ (2 * j + 2)) * derivative^[2 * (j + 1)] p +
      C (κ ^ 2) * (C ((-1) ^ j / κ ^ (2 * j + 2)) * derivative^[2 * j] p) = f j - f (j + 1) := by
    intro j
    have e1 : (-1 : ℝ) ^ (j + 1) / κ ^ (2 * (j + 1)) = -((-1) ^ j / κ ^ (2 * j + 2)) := by
      rw [pow_succ, show 2 * (j + 1) = 2 * j + 2 by ring]; ring
    have e2 : (-1 : ℝ) ^ j / κ ^ (2 * j) = κ ^ 2 * ((-1) ^ j / κ ^ (2 * j + 2)) := by
      rw [pow_add]; field_simp
    simp only [f, e1, e2, C_mul, C_neg, ← mul_assoc]
    ring
  unfold particular
  simp only [derivative_neg, map_sum, derivative_mul, derivative_C, zero_mul, zero_add, hD]
  rw [neg_neg, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_range_sub']
  have hz : derivative^[2 * (p.natDegree + 1)] p = 0 := iterate_derivative_eq_zero (by omega)
  simp only [f, pow_zero, mul_zero, div_one, C_1, one_mul, Function.iterate_zero, id, hz,
    sub_zero]

/-- The correction `((d₁/κ) cos(κ (x - L/2)) - d₀ sin(κ (x - L/2))) / (2 sin(κ L / 2))`. -/
noncomputable def jumpFix (κ L d₀ d₁ x : ℝ) : ℝ :=
  (d₁ / κ * cos (κ * (x - L / 2)) - d₀ * sin (κ * (x - L / 2))) / (2 * sin (κ * L / 2))

/-- The derivative of `jumpFix`. -/
noncomputable def jumpFixD (κ L d₀ d₁ x : ℝ) : ℝ :=
  (-d₁ * sin (κ * (x - L / 2)) - κ * d₀ * cos (κ * (x - L / 2))) / (2 * sin (κ * L / 2))

theorem hasDerivAt_jumpFix {κ : ℝ} (hκ : κ ≠ 0) (L d₀ d₁ x : ℝ) :
    HasDerivAt (jumpFix κ L d₀ d₁) (jumpFixD κ L d₀ d₁ x) x := by
  have hc := (Real.hasDerivAt_cos (κ * (x - L / 2))).comp x (hasDerivAt_inner κ L x)
  have hs := (Real.hasDerivAt_sin (κ * (x - L / 2))).comp x (hasDerivAt_inner κ L x)
  have h := ((hc.const_mul (d₁ / κ)).sub (hs.const_mul d₀)).div_const (2 * sin (κ * L / 2))
  refine h.congr_deriv ?_
  unfold jumpFixD
  field_simp

theorem hasDerivAt_jumpFixD {κ : ℝ} (hκ : κ ≠ 0) (L d₀ d₁ x : ℝ) :
    HasDerivAt (jumpFixD κ L d₀ d₁) (-κ ^ 2 * jumpFix κ L d₀ d₁ x) x := by
  have hc := (Real.hasDerivAt_cos (κ * (x - L / 2))).comp x (hasDerivAt_inner κ L x)
  have hs := (Real.hasDerivAt_sin (κ * (x - L / 2))).comp x (hasDerivAt_inner κ L x)
  have h := ((hs.const_mul (-d₁)).sub (hc.const_mul (κ * d₀))).div_const (2 * sin (κ * L / 2))
  refine h.congr_deriv ?_
  unfold jumpFix
  field_simp
  ring

/-- **Existence for polynomial forcing.**  For `κ > 0` with `sin(κ L / 2) ≠ 0`, the periodic
problem with the forcing of a polynomial `p` has a solution. -/
theorem helmholtz_exists {κ L : ℝ} (hκ : 0 < κ) (hs : sin (κ * L / 2) ≠ 0) (p : ℝ[X]) :
    ∃ u, Solves κ L (fun x => p.eval x) u := by
  set P := particular κ p with hPdef
  set d₀ := P.eval 0 - P.eval L
  set d₁ := (derivative P).eval 0 - (derivative P).eval L
  refine ⟨fun x => P.eval x - jumpFix κ L d₀ d₁ x, ?_⟩
  have hu : ∀ x, HasDerivAt (fun x => P.eval x - jumpFix κ L d₀ d₁ x)
      ((derivative P).eval x - jumpFixD κ L d₀ d₁ x) x := fun x =>
    (P.hasDerivAt x).sub (hasDerivAt_jumpFix hκ.ne' L d₀ d₁ x)
  have hdu : deriv (fun x => P.eval x - jumpFix κ L d₀ d₁ x) =
      fun x => (derivative P).eval x - jumpFixD κ L d₀ d₁ x := funext fun x => (hu x).deriv
  have hu2 : ∀ x, HasDerivAt (fun x => (derivative P).eval x - jumpFixD κ L d₀ d₁ x)
      ((derivative (derivative P)).eval x - -κ ^ 2 * jumpFix κ L d₀ d₁ x) x := fun x =>
    ((derivative P).hasDerivAt x).sub (hasDerivAt_jumpFixD hκ.ne' L d₀ d₁ x)
  have hsol := particular_solves hκ.ne' p
  rw [← hPdef] at hsol
  refine ⟨⟨fun x _ => (hu x).differentiableAt, ?_, fun x _ => ?_⟩, fun x _ => ?_, ?_, ?_⟩
  · rw [hdu]
    exact ((_root_.Polynomial.continuous (derivative P)).sub
      (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_jumpFixD hκ.ne' L d₀ d₁ x).continuousAt)).continuousOn
  · rw [hdu]; exact (hu2 x).differentiableAt
  · rw [hdu, (hu2 x).deriv]
    beta_reduce
    have h := congrArg (fun q : ℝ[X] => q.eval x) hsol
    simp only [eval_sub, eval_neg, eval_mul, eval_C] at h
    rw [← h]
    ring
  · show P.eval 0 - jumpFix κ L d₀ d₁ 0 = P.eval L - jumpFix κ L d₀ d₁ L
    have : jumpFix κ L d₀ d₁ 0 - jumpFix κ L d₀ d₁ L = d₀ := by
      unfold jumpFix
      rw [show κ * (0 - L / 2) = -(κ * L / 2) by ring, show κ * (L - L / 2) = κ * L / 2 by ring,
        Real.cos_neg, Real.sin_neg]
      field_simp
      ring
    linarith
  · rw [hdu]
    show (derivative P).eval 0 - jumpFixD κ L d₀ d₁ 0 = (derivative P).eval L - jumpFixD κ L d₀ d₁ L
    have : jumpFixD κ L d₀ d₁ 0 - jumpFixD κ L d₀ d₁ L = d₁ := by
      unfold jumpFixD
      rw [show κ * (0 - L / 2) = -(κ * L / 2) by ring, show κ * (L - L / 2) = κ * L / 2 by ring,
        Real.cos_neg, Real.sin_neg]
      field_simp
      ring
    linarith

/-- A polynomial is regular on every interval. -/
theorem regular_polynomial (q : ℝ[X]) (L : ℝ) : Regular L fun x => q.eval x := by
  have hd : deriv (fun x => q.eval x) = fun x => (derivative q).eval x :=
    funext fun x => q.deriv
  refine ⟨fun x _ => q.differentiableAt, ?_, fun x _ => ?_⟩
  · rw [hd]; exact (_root_.Polynomial.continuous (derivative q)).continuousOn
  · rw [hd]; exact (derivative q).differentiableAt

/-- **The certificate for polynomial data.**  For `κ > 0` with `sin(κ L / 2) ≠ 0`, a polynomial
forcing `a`, and a polynomial candidate `v` with `|-v'' - κ² v - a| ≤ ε` in `(0, L)`,
`|v(0) - v(L)| ≤ δ₀`, and `|v'(0) - v'(L)| ≤ δ₁`, the problem has a solution, unique on `[0, L]`,
from which `v` differs by at most
`(L ε + δ₁) / (2 κ |sin(κ L / 2)|) + δ₀ / (2 |sin(κ L / 2)|)` at every point of `[0, L]`. -/
theorem polynomial_certificate {κ L ε δ₀ δ₁ : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hs : sin (κ * L / 2) ≠ 0) (a v : ℝ[X])
    (hr : ∀ x ∈ Ioo 0 L,
      |-(derivative (derivative v)).eval x - κ ^ 2 * v.eval x - a.eval x| ≤ ε)
    (h₀ : |v.eval 0 - v.eval L| ≤ δ₀)
    (h₁ : |(derivative v).eval 0 - (derivative v).eval L| ≤ δ₁) :
    ∃ u, Solves κ L (fun x => a.eval x) u ∧
      (∀ w, Solves κ L (fun x => a.eval x) w → EqOn w u (Icc 0 L)) ∧
      ∀ x ∈ Icc 0 L, |v.eval x - u x| ≤
        (L * ε + δ₁) / (2 * κ * |sin (κ * L / 2)|) + δ₀ / (2 * |sin (κ * L / 2)|) := by
  obtain ⟨u, hu⟩ := helmholtz_exists hκ hs a
  have hd : deriv (fun x => v.eval x) = fun x => (derivative v).eval x :=
    funext fun x => v.deriv
  have hdd : deriv (deriv fun x => v.eval x) = fun x => (derivative (derivative v)).eval x := by
    rw [hd]; exact funext fun x => (derivative v).deriv
  refine ⟨u, hu, fun w hw => helmholtz_unique hκ hL hs hu hw, ?_⟩
  exact helmholtz_stability' hκ hL hε hs hu (regular_polynomial v L)
    (fun x hx => by rw [hdd]; exact hr x hx) h₀ (by rw [hd]; exact h₁)

end Library.Numerics.Helmholtz
