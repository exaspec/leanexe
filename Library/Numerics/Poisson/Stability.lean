module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
The stability bound of the one-dimensional Poisson equation, after Appendix G.1, equation (53), of
Hsiang, George, and Anandkumar, "Function-Space Certification for Neural Operators",
arXiv:2611.09038v1.  `Solves L a g₀ g₁ u` states that `u` solves the Dirichlet problem `-u'' = a`
on `(0, L)` with `u 0 = g₀` and `u L = g₁`, and `Regular L v` states the regularity of a candidate
`v`: continuity on `[0, L]` and two derivatives on `(0, L)`.  When the residual `-v'' - a` stays
within `ε` on `(0, L)` and `v` differs from each boundary value by at most `δ`, `poisson_barrier`
bounds `|v x - u x|` by `δ + ε x (L - x) / 2` and `poisson_stability` by `δ + L² ε / 8` at every
`x` of `[0, L]`.  The proof applies the minimum principle of a concave function on an interval,
`nonneg_of_deriv2_nonpos`, to `δ + ε φ ± (v - u)` with the barrier `φ x = x (L - x) / 2`, whose
second derivative is `-1`.  `poisson_unique` follows with `ε = δ = 0`.
-/

namespace Library.Numerics.Poisson

open Set

/-- `u` is continuous on `[0, L]` and twice differentiable on `(0, L)`.  Mathlib's `deriv` is 0
where a function has no derivative, so the second derivative `deriv (deriv u)` is the classical one
on `(0, L)` only together with the two differentiability clauses. -/
structure Regular (L : ℝ) (u : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn u (Icc 0 L)
  differentiableOn : DifferentiableOn ℝ u (Ioo 0 L)
  differentiableOn_deriv : DifferentiableOn ℝ (deriv u) (Ioo 0 L)

/-- `u` solves the Dirichlet problem `-u'' = a` on `(0, L)` with `u 0 = g₀` and `u L = g₁`. -/
structure Solves (L : ℝ) (a : ℝ → ℝ) (g₀ g₁ : ℝ) (u : ℝ → ℝ) : Prop where
  regular : Regular L u
  equation : ∀ x ∈ Ioo 0 L, -deriv (deriv u) x = a x
  left : u 0 = g₀
  right : u L = g₁

theorem Regular.hasDerivAt {L : ℝ} {u : ℝ → ℝ} (h : Regular L u) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt u (deriv u x) x :=
  (h.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

theorem Regular.hasDerivAt_deriv {L : ℝ} {u : ℝ → ℝ} (h : Regular L u) {x : ℝ}
    (hx : x ∈ Ioo 0 L) : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
  (h.differentiableOn_deriv.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

/-- A function with a first derivative `f'` at every real point, which has a derivative `f''` at
every real point, is regular on every `[0, L]`. -/
theorem Regular.of_hasDerivAt {L : ℝ} {f f' f'' : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt f (f' x) x)
    (h₂ : ∀ x, HasDerivAt f' (f'' x) x) : Regular L f := by
  have hd : deriv f = f' := funext fun x => (h₁ x).deriv
  exact ⟨(continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt).continuousOn,
    fun x _ => (h₁ x).differentiableAt.differentiableWithinAt,
    fun x _ => by rw [hd]; exact (h₂ x).differentiableAt.differentiableWithinAt⟩

/-- The second derivative of a function with derivatives `f'` and `f''` at every real point. -/
theorem deriv_deriv_of_hasDerivAt {f f' f'' : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt f (f' x) x)
    (h₂ : ∀ x, HasDerivAt f' (f'' x) x) (x : ℝ) : deriv (deriv f) x = f'' x := by
  rw [funext fun y => (h₁ y).deriv]
  exact (h₂ x).deriv

/-- The minimum principle on `[0, L]`: a function continuous on `[0, L]` whose second derivative
is at most 0 on `(0, L)` and which is nonnegative at both ends is nonnegative on `[0, L]`. -/
theorem nonneg_of_deriv2_nonpos {L : ℝ} {w w' w'' : ℝ → ℝ} (hc : ContinuousOn w (Icc 0 L))
    (h₁ : ∀ x ∈ Ioo 0 L, HasDerivAt w (w' x) x) (h₂ : ∀ x ∈ Ioo 0 L, HasDerivAt w' (w'' x) x)
    (hn : ∀ x ∈ Ioo 0 L, w'' x ≤ 0) (h₀ : 0 ≤ w 0) (hL : 0 ≤ w L) :
    ∀ x ∈ Icc 0 L, 0 ≤ w x := by
  intro x hx
  have hI : interior (Icc (0 : ℝ) L) = Ioo 0 L := interior_Icc
  have hconc : ConcaveOn ℝ (Icc 0 L) w :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 L) hc
      (fun y hy => by rw [hI] at hy ⊢; exact (h₁ y hy).hasDerivWithinAt)
      (fun y hy => by rw [hI] at hy ⊢; exact (h₂ y hy).hasDerivWithinAt)
      (fun y hy => by rw [hI] at hy; exact hn y hy)
  have hL0 : 0 ≤ L := hx.1.trans hx.2
  exact (le_min h₀ hL).trans
    (hconc.min_le_of_mem_Icc (left_mem_Icc.2 hL0) (right_mem_Icc.2 hL0) hx)

theorem hasDerivAt_barrier (L ε y : ℝ) :
    HasDerivAt (fun x => ε * (x * (L - x) / 2)) (ε * ((L - 2 * y) / 2)) y := by
  have h := (((hasDerivAt_id' y).mul ((hasDerivAt_const y L).sub (hasDerivAt_id' y))).div_const
    2).const_mul ε
  convert h using 1
  simp only [Pi.sub_apply]
  ring

theorem hasDerivAt_barrier_deriv (L ε y : ℝ) :
    HasDerivAt (fun x => ε * ((L - 2 * x) / 2)) (-ε) y := by
  have h := (((hasDerivAt_const y L).sub ((hasDerivAt_id' y).const_mul 2)).div_const 2).const_mul ε
  convert h using 1
  ring

/-- The pointwise bound of the barrier `φ x = x (L - x) / 2`: when `u` solves `-u'' = a` on
`(0, L)` with `u 0 = g₀` and `u L = g₁`, and `v` is continuous on `[0, L]` and twice differentiable
on `(0, L)` with residual `|-v'' - a| ≤ ε` on `(0, L)` and boundary errors `|v 0 - g₀| ≤ δ` and
`|v L - g₁| ≤ δ`, then `|v x - u x| ≤ δ + ε x (L - x) / 2` at every `x` of `[0, L]`.  The bound
is `δ` at the ends and largest, `δ + L² ε / 8`, at `L / 2`. -/
theorem poisson_barrier {L ε δ g₀ g₁ : ℝ} {a u v : ℝ → ℝ}
    (hu : Solves L a g₀ g₁ u) (hv : Regular L v)
    (hr : ∀ x ∈ Ioo 0 L, |-deriv (deriv v) x - a x| ≤ ε)
    (h₀ : |v 0 - g₀| ≤ δ) (h₁ : |v L - g₁| ≤ δ) :
    ∀ x ∈ Icc 0 L, |v x - u x| ≤ δ + ε * (x * (L - x) / 2) := by
  have side : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ x ∈ Icc 0 L, 0 ≤ δ + ε * (x * (L - x) / 2) + s * (v x - u x) := by
    intro s hs
    have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    refine nonneg_of_deriv2_nonpos
      (w' := fun y => ε * ((L - 2 * y) / 2) + s * (deriv v y - deriv u y))
      (w'' := fun y => -ε + s * (deriv (deriv v) y - deriv (deriv u) y)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact (continuousOn_const.add (by fun_prop)).add
        (continuousOn_const.mul (hv.continuousOn.sub hu.regular.continuousOn))
    · intro y hy
      have h := ((hasDerivAt_const y δ).add (hasDerivAt_barrier L ε y)).add
        (((hv.hasDerivAt hy).sub (hu.regular.hasDerivAt hy)).const_mul s)
      convert h using 1
      ring
    · intro y hy
      have h := (hasDerivAt_barrier_deriv L ε y).add
        (((hv.hasDerivAt_deriv hy).sub (hu.regular.hasDerivAt_deriv hy)).const_mul s)
      exact h
    · intro y hy
      have hue := hu.equation y hy
      have hry := hr y hy
      have hm : s * (deriv (deriv v) y - deriv (deriv u) y) ≤ |s| * |-deriv (deriv v) y - a y| := by
        rw [← abs_mul]
        refine (le_abs_self _).trans (le_of_eq ?_)
        rw [show -deriv (deriv v) y - a y = -(deriv (deriv v) y - deriv (deriv u) y) by
          linarith]
        rw [mul_neg, abs_neg]
      rw [hs', one_mul] at hm
      show -ε + s * (deriv (deriv v) y - deriv (deriv u) y) ≤ 0
      linarith
    · have h := neg_abs_le (s * (v 0 - g₀))
      rw [abs_mul, hs', one_mul] at h
      simp only [hu.left, zero_mul, zero_div, mul_zero, add_zero]
      linarith
    · have h := neg_abs_le (s * (v L - g₁))
      rw [abs_mul, hs', one_mul] at h
      simp only [hu.right, sub_self, mul_zero, zero_div, add_zero]
      linarith
  intro x hx
  have hp := side 1 (Or.inl rfl) x hx
  have hm := side (-1) (Or.inr rfl) x hx
  rw [abs_le]
  constructor <;> linarith

/-- Equation (53) of Appendix G.1: when `u` solves `-u'' = a` on `(0, L)` with `u 0 = g₀` and
`u L = g₁`, and `v` is continuous on `[0, L]` and twice differentiable on `(0, L)` with residual
`|-v'' - a| ≤ ε` on `(0, L)` and boundary errors `|v 0 - g₀| ≤ δ` and `|v L - g₁| ≤ δ`, then
`|v x - u x| ≤ δ + L² ε / 8` at every `x` of `[0, L]`. -/
theorem poisson_stability {L ε δ g₀ g₁ : ℝ} {a u v : ℝ → ℝ}
    (hu : Solves L a g₀ g₁ u) (hv : Regular L v)
    (hr : ∀ x ∈ Ioo 0 L, |-deriv (deriv v) x - a x| ≤ ε)
    (h₀ : |v 0 - g₀| ≤ δ) (h₁ : |v L - g₁| ≤ δ) :
    ∀ x ∈ Icc 0 L, |v x - u x| ≤ δ + L ^ 2 / 8 * ε := by
  intro x hx
  refine (poisson_barrier hu hv hr h₀ h₁ x hx).trans ?_
  rcases lt_or_ge 0 L with hL | hL
  · have hε : 0 ≤ ε := (abs_nonneg _).trans (hr (L / 2) ⟨by linarith, by linarith⟩)
    have hφ : x * (L - x) / 2 ≤ L ^ 2 / 8 := by nlinarith [sq_nonneg (L - 2 * x)]
    nlinarith
  · have h0 : x = 0 := le_antisymm (hx.2.trans hL) hx.1
    have hL0 : L = 0 := le_antisymm hL (hx.1.trans hx.2)
    subst h0 hL0
    simp

/-- At most one function solves the Dirichlet problem on `[0, L]`. -/
theorem poisson_unique {L g₀ g₁ : ℝ} {a u w : ℝ → ℝ} (hu : Solves L a g₀ g₁ u)
    (hw : Solves L a g₀ g₁ w) : EqOn w u (Icc 0 L) := by
  intro x hx
  have h := poisson_stability (ε := 0) (δ := 0) hu hw.regular
    (fun y hy => by rw [← hw.equation y hy]; simp)
    (by simp [hw.left]) (by simp [hw.right]) x hx
  simpa [sub_eq_zero] using h

end Library.Numerics.Poisson
