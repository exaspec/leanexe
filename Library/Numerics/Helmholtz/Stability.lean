module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
A stability bound for the periodic Helmholtz problem `-u'' - κ² u = a` on `(0, L)` with
`u(0) = u(L)` and `u'(0) = u'(L)`, for `κ > 0` away from the resonances, where `sin(κ L / 2) ≠ 0`.
`green κ L` is the periodic Green's function of `-d²/dx² - κ²` on one period, and `greenD κ L` its
derivative.  Green's identity on `[0, x]` and on `[x, L]` (`green_identity`) represents every
regular function `z` at `x` by the integral of the Green's function against `f = -z'' - κ² z` and
two terms in the jumps `z(0) - z(L)` and `z'(0) - z'(L)` (`represent`).  For the error `z = v - u`
of a candidate `v`, `f` is the residual of `v`, and the bound
`|v - u| ≤ C ε + δ₀ / (2 |sin(κ L / 2)|) + δ₁ / (2 κ |sin(κ L / 2)|)` follows, with `C` the integral
of `|green κ L|` over the period (`helmholtz_stability`).
-/

namespace Library.Numerics.Helmholtz

open Set Real MeasureTheory intervalIntegral

/-- `u` is differentiable at every point of `[0, L]` with a derivative continuous on `[0, L]`, and
the derivative is differentiable at every point of `(0, L)`.  The periodic extension of a solution
with continuous second derivative on `[0, L]` has this regularity, since its values and slopes
agree at the two ends. -/
def Regular (L : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 L, DifferentiableAt ℝ u x) ∧ ContinuousOn (deriv u) (Icc 0 L) ∧
    ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv u) x

/-- `u` solves `-u'' - κ² u = a` in `(0, L)` with `u(0) = u(L)` and `u'(0) = u'(L)`. -/
def Solves (κ L : ℝ) (a u : ℝ → ℝ) : Prop :=
  Regular L u ∧ (∀ x ∈ Ioo 0 L, -deriv (deriv u) x - κ ^ 2 * u x = a x) ∧ u 0 = u L ∧
    deriv u 0 = deriv u L

/-- The periodic Green's function on one period, `-cos(κ (t - L/2)) / (2 κ sin(κ L / 2))`. -/
noncomputable def green (κ L t : ℝ) : ℝ := -cos (κ * (t - L / 2)) / (2 * κ * sin (κ * L / 2))

/-- The derivative of `green κ L`, `sin(κ (t - L/2)) / (2 sin(κ L / 2))`. -/
noncomputable def greenD (κ L t : ℝ) : ℝ := sin (κ * (t - L / 2)) / (2 * sin (κ * L / 2))

/-- The constant of the residual term: the integral of `|green κ L|` over the period. -/
noncomputable def gainR (κ L : ℝ) : ℝ := ∫ t in (0 : ℝ)..L, |green κ L t|

theorem hasDerivAt_inner (κ L t : ℝ) : HasDerivAt (fun t => κ * (t - L / 2)) κ t := by
  simpa using ((hasDerivAt_id t).sub_const (L / 2)).const_mul κ

theorem hasDerivAt_green {κ : ℝ} (hκ : κ ≠ 0) (L t : ℝ) :
    HasDerivAt (green κ L) (greenD κ L t) t := by
  have h := ((Real.hasDerivAt_cos (κ * (t - L / 2))).comp t (hasDerivAt_inner κ L t)).neg.div_const
    (2 * κ * sin (κ * L / 2))
  refine h.congr_deriv ?_
  unfold greenD
  by_cases hs : sin (κ * L / 2) = 0
  · simp [hs]
  · field_simp

theorem hasDerivAt_greenD {κ : ℝ} (hκ : κ ≠ 0) (L t : ℝ) :
    HasDerivAt (greenD κ L) (-κ ^ 2 * green κ L t) t := by
  have h := ((Real.hasDerivAt_sin (κ * (t - L / 2))).comp t (hasDerivAt_inner κ L t)).div_const
    (2 * sin (κ * L / 2))
  refine h.congr_deriv ?_
  unfold green
  by_cases hs : sin (κ * L / 2) = 0
  · simp [hs]
  · field_simp

theorem greenD_zero {κ L : ℝ} (hs : sin (κ * L / 2) ≠ 0) : greenD κ L 0 = -1 / 2 := by
  unfold greenD
  rw [show κ * (0 - L / 2) = -(κ * L / 2) by ring, Real.sin_neg]
  field_simp

theorem greenD_L {κ L : ℝ} (hs : sin (κ * L / 2) ≠ 0) : greenD κ L L = 1 / 2 := by
  unfold greenD
  rw [show κ * (L - L / 2) = κ * L / 2 by ring]
  field_simp

theorem green_L (κ L : ℝ) : green κ L L = green κ L 0 := by
  unfold green
  rw [show κ * (L - L / 2) = κ * L / 2 by ring, show κ * (0 - L / 2) = -(κ * L / 2) by ring,
    Real.cos_neg]

theorem abs_green_le {κ L : ℝ} (hκ : 0 < κ) (t : ℝ) :
    |green κ L t| ≤ 1 / (2 * κ * |sin (κ * L / 2)|) := by
  unfold green
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hκ, abs_two]
  rcases eq_or_ne (sin (κ * L / 2)) 0 with hs | hs
  · simp [hs]
  · exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

theorem abs_greenD_le (κ L t : ℝ) : |greenD κ L t| ≤ 1 / (2 * |sin (κ * L / 2)|) := by
  unfold greenD
  rw [abs_div, abs_mul, abs_two]
  rcases eq_or_ne (sin (κ * L / 2)) 0 with hs | hs
  · simp [hs]
  · exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

theorem continuous_green {κ : ℝ} (hκ : κ ≠ 0) (L : ℝ) : Continuous (green κ L) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_green hκ L t).continuousAt

/-! ### Green's identity and the representation -/

/-- **Green's identity.**  For `k` with `k'' = -κ² k` and `z` regular on `[a, b]`,
`∫ₐᵇ k (-z'' - κ² z) = [k' z - k z']ₐᵇ`. -/
theorem green_identity {κ a b : ℝ} (hab : a ≤ b) {z k k' : ℝ → ℝ}
    (hk : ∀ y, HasDerivAt k (k' y) y) (hk' : ∀ y, HasDerivAt k' (-κ ^ 2 * k y) y)
    (hz : ∀ y ∈ Icc a b, DifferentiableAt ℝ z y) (hzc : ContinuousOn (deriv z) (Icc a b))
    (hz2 : ∀ y ∈ Ioo a b, DifferentiableAt ℝ (deriv z) y)
    (hf : IntervalIntegrable (fun y => k y * (-deriv (deriv z) y - κ ^ 2 * z y)) volume a b) :
    ∫ y in a..b, k y * (-deriv (deriv z) y - κ ^ 2 * z y) =
      (k' b * z b - k b * deriv z b) - (k' a * z a - k a * deriv z a) := by
  have kc : Continuous k := continuous_iff_continuousAt.mpr fun y => (hk y).continuousAt
  have k'c : Continuous k' := continuous_iff_continuousAt.mpr fun y => (hk' y).continuousAt
  have zc : ContinuousOn z (Icc a b) := fun y hy => (hz y hy).continuousAt.continuousWithinAt
  refine integral_eq_sub_of_hasDerivAt_of_le hab ((k'c.continuousOn.mul zc).sub
    (kc.continuousOn.mul hzc)) (fun y hy => ?_) hf
  have h1 := (hk' y).mul (hz y (Ioo_subset_Icc_self hy)).hasDerivAt
  have h2 := (hk y).mul (hz2 y hy).hasDerivAt
  convert h1.sub h2 using 1
  ring

/-- The source term `f = -z'' - κ² z` of a function `z`. -/
noncomputable def source (κ : ℝ) (z : ℝ → ℝ) (y : ℝ) : ℝ := -deriv (deriv z) y - κ ^ 2 * z y

/-- **The representation by the periodic Green's function.**  A regular `z` whose source is
integrable on `[0, L]` satisfies, at every `x` of `[0, L]`,
`z(x) = ∫₀ˣ G(x - y) f(y) dy + ∫ₓᴸ G(x - y + L) f(y) dy - G'(x) (z(0) - z(L))
- G(x) (z'(0) - z'(L))`. -/
theorem represent {κ L : ℝ} (hκ : κ ≠ 0) (hs : sin (κ * L / 2) ≠ 0) {z : ℝ → ℝ}
    (hz : Regular L z) (hf : IntervalIntegrable (source κ z) volume 0 L) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    z x = (∫ y in (0 : ℝ)..x, green κ L (x - y) * source κ z y) +
      (∫ y in x..L, green κ L (x - y + L) * source κ z y) -
      greenD κ L x * (z 0 - z L) - green κ L x * (deriv z 0 - deriv z L) := by
  obtain ⟨hzd, hzc, hz2⟩ := hz
  have gc := continuous_green hκ L
  -- The two kernels and their derivatives in `y`.
  have k1 : ∀ y, HasDerivAt (fun y => green κ L (x - y)) (-greenD κ L (x - y)) y := fun y =>
    ((hasDerivAt_green hκ L (x - y)).comp y ((hasDerivAt_id y).const_sub x)).congr_deriv
      (by simp)
  have k1' : ∀ y, HasDerivAt (fun y => -greenD κ L (x - y)) (-κ ^ 2 * green κ L (x - y)) y :=
    fun y => ((hasDerivAt_greenD hκ L (x - y)).comp y
      ((hasDerivAt_id y).const_sub x)).neg.congr_deriv (by simp)
  have hi : ∀ y, HasDerivAt (fun y => x - y + L) (-1) y := fun y => by
    simpa using ((hasDerivAt_id y).const_sub x).add_const L
  have k2 : ∀ y, HasDerivAt (fun y => green κ L (x - y + L)) (-greenD κ L (x - y + L)) y :=
    fun y => by
      have h := (hasDerivAt_green hκ L (x - y + L)).comp y (hi y)
      exact h.congr_deriv (by ring)
  have k2' : ∀ y, HasDerivAt (fun y => -greenD κ L (x - y + L))
      (-κ ^ 2 * green κ L (x - y + L)) y := fun y => by
    have h := ((hasDerivAt_greenD hκ L (x - y + L)).comp y (hi y)).neg
    exact h.congr_deriv (by ring)
  have s1 : uIcc 0 x ⊆ uIcc 0 L := by
    rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc le_rfl hx.2
  have s2 : uIcc x L ⊆ uIcc 0 L := by
    rw [uIcc_of_le hx.2, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc hx.1 le_rfl
  have i1 : IntervalIntegrable (fun y => green κ L (x - y) * source κ z y) volume 0 x :=
    (hf.mono_set s1).continuousOn_mul (gc.comp (continuous_const.sub continuous_id)).continuousOn
  have i2 : IntervalIntegrable (fun y => green κ L (x - y + L) * source κ z y) volume x L :=
    (hf.mono_set s2).continuousOn_mul
      (gc.comp ((continuous_const.sub continuous_id).add continuous_const)).continuousOn
  have e1 := green_identity hx.1 k1 k1' (fun y hy => hzd y ⟨hy.1, hy.2.trans hx.2⟩)
    (hzc.mono (Icc_subset_Icc le_rfl hx.2)) (fun y hy => hz2 y ⟨hy.1, hy.2.trans_le hx.2⟩) i1
  have e2 := green_identity hx.2 k2 k2' (fun y hy => hzd y ⟨hx.1.trans hy.1, hy.2⟩)
    (hzc.mono (Icc_subset_Icc hx.1 le_rfl)) (fun y hy => hz2 y ⟨hx.1.trans_lt hy.1, hy.2⟩) i2
  unfold source at e1 e2 ⊢
  rw [e1, e2]
  simp only [sub_self, sub_zero, zero_add, show x - L + L = x by ring]
  rw [greenD_zero hs, greenD_L hs, green_L]
  ring

/-- The two integrals of `|G|` in the representation at `x` sum to `gainR κ L`. -/
theorem gainR_split {κ L : ℝ} (hκ : κ ≠ 0) {x : ℝ} :
    (∫ y in (0 : ℝ)..x, |green κ L (x - y)|) + (∫ y in x..L, |green κ L (x - y + L)|) =
      gainR κ L := by
  have gc : Continuous fun t => |green κ L t| := (continuous_green hκ L).abs
  have h1 : (∫ y in (0 : ℝ)..x, |green κ L (x - y)|) = ∫ t in (0 : ℝ)..x, |green κ L t| := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => |green κ L t|) x]
    simp
  have h2 : (∫ y in x..L, |green κ L (x - y + L)|) = ∫ t in x..L, |green κ L t| := by
    have e : (fun y => |green κ L (x - y + L)|) = fun y => (fun t => |green κ L t|) (x + L - y) :=
      funext fun y => by ring_nf
    rw [e, intervalIntegral.integral_comp_sub_left (fun t => |green κ L t|) (x + L)]
    simp
  rw [h1, h2, integral_add_adjacent_intervals (gc.intervalIntegrable _ _)
    (gc.intervalIntegrable _ _)]
  rfl

/-- **The representation bounded.**  When the source is at most `ε` in `(0, L)`,
`|z(x)| ≤ gainR κ L ε + |G'(x)| |z(0) - z(L)| + |G(x)| |z'(0) - z'(L)|`. -/
theorem represent_bound {κ L ε : ℝ} (hκ : κ ≠ 0) (hs : sin (κ * L / 2) ≠ 0) {z : ℝ → ℝ}
    (hz : Regular L z) (hf : IntervalIntegrable (source κ z) volume 0 L)
    (hb : ∀ y ∈ Ioo 0 L, |source κ z y| ≤ ε) {x : ℝ} (hx : x ∈ Icc 0 L) :
    |z x| ≤ gainR κ L * ε + |greenD κ L x| * |z 0 - z L| +
      |green κ L x| * |deriv z 0 - deriv z L| := by
  have gc := continuous_green hκ L
  have rep := represent hκ hs hz hf hx
  have g1 : Continuous fun y => |green κ L (x - y)| * ε :=
    (gc.comp (continuous_const.sub continuous_id)).abs.mul continuous_const
  have g2 : Continuous fun y => |green κ L (x - y + L)| * ε :=
    (gc.comp ((continuous_const.sub continuous_id).add continuous_const)).abs.mul continuous_const
  have b1 : ‖∫ y in (0 : ℝ)..x, green κ L (x - y) * source κ z y‖ ≤
      ∫ y in (0 : ℝ)..x, |green κ L (x - y)| * ε := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 ?_ (g1.intervalIntegrable _ _)
    filter_upwards [Measure.ae_ne volume L] with t htL ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t ⟨ht.1, lt_of_le_of_ne (ht.2.trans hx.2) htL⟩)
      (abs_nonneg _)
  have b2 : ‖∫ y in x..L, green κ L (x - y + L) * source κ z y‖ ≤
      ∫ y in x..L, |green κ L (x - y + L)| * ε := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.2 ?_ (g2.intervalIntegrable _ _)
    filter_upwards [Measure.ae_ne volume L] with t htL ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t ⟨hx.1.trans_lt ht.1, lt_of_le_of_ne ht.2 htL⟩)
      (abs_nonneg _)
  rw [Real.norm_eq_abs] at b1 b2
  have hsum : (∫ y in (0 : ℝ)..x, |green κ L (x - y)| * ε) +
      (∫ y in x..L, |green κ L (x - y + L)| * ε) = gainR κ L * ε := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← add_mul,
      gainR_split hκ]
  rw [rep]
  have e2 := abs_mul (greenD κ L x) (z 0 - z L)
  have e3 := abs_mul (green κ L x) (deriv z 0 - deriv z L)
  rw [abs_le] at b1 b2 ⊢
  have c2 := abs_le.mp (le_of_eq e2)
  have c3 := abs_le.mp (le_of_eq e3)
  constructor <;> linarith [neg_abs_le (greenD κ L x * (z 0 - z L)),
    le_abs_self (greenD κ L x * (z 0 - z L)), neg_abs_le (green κ L x * (deriv z 0 - deriv z L)),
    le_abs_self (green κ L x * (deriv z 0 - deriv z L))]

/-! ### The stability bound -/

/-- A regular function whose source is bounded in `(0, L)` has an integrable source on
`[0, L]`. -/
theorem source_integrable {κ L ε : ℝ} (hL : 0 ≤ L) {z : ℝ → ℝ} (hz : Regular L z)
    (hb : ∀ y ∈ Ioo 0 L, |source κ z y| ≤ ε) : IntervalIntegrable (source κ z) volume 0 L := by
  have zc : ContinuousOn z (Ioo 0 L) := fun y hy =>
    (hz.1 y (Ioo_subset_Icc_self hy)).continuousAt.continuousWithinAt
  have hm : AEStronglyMeasurable (source κ z) (volume.restrict (Ioo 0 L)) :=
    ((measurable_deriv (deriv z)).aestronglyMeasurable.neg).sub
      ((zc.const_smul (κ ^ 2)).aestronglyMeasurable measurableSet_Ioo)
  have hI : IntegrableOn (source κ z) (Ioo 0 L) volume :=
    ⟨hm, HasFiniteIntegral.restrict_of_bounded (C := ε) measure_Ioo_lt_top
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]; exact hb y hy))⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo (f := source κ z)).mpr hI)

/-- The difference of two regular functions is regular, with the difference of their
derivatives on `[0, L]` and of their second derivatives in `(0, L)`. -/
theorem Regular.sub {L : ℝ} {u v : ℝ → ℝ} (hv : Regular L v) (hu : Regular L u) :
    Regular L (fun y => v y - u y) ∧
      (∀ y ∈ Icc 0 L, deriv (fun y => v y - u y) y = deriv v y - deriv u y) ∧
      ∀ y ∈ Ioo 0 L,
        deriv (deriv fun y => v y - u y) y = deriv (deriv v) y - deriv (deriv u) y := by
  obtain ⟨vd, vc, v2⟩ := hv
  obtain ⟨ud, uc, u2⟩ := hu
  have hd : ∀ y ∈ Icc 0 L, deriv (fun y => v y - u y) y = deriv v y - deriv u y :=
    fun y hy => deriv_sub (vd y hy) (ud y hy)
  have he : ∀ y ∈ Ioo 0 L, deriv (fun y => v y - u y) =ᶠ[nhds y] fun y => deriv v y - deriv u y :=
    fun y hy => Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun w hw =>
      hd w (Ioo_subset_Icc_self hw)
  refine ⟨⟨fun y hy => (vd y hy).sub (ud y hy), (vc.sub uc).congr hd, fun y hy => ?_⟩, hd,
    fun y hy => ?_⟩
  · exact ((v2 y hy).sub (u2 y hy)).congr_of_eventuallyEq (he y hy)
  · rw [(he y hy).deriv_eq]
    exact deriv_sub (v2 y hy) (u2 y hy)

/-- **The stability bound** (Hsiang, George, and Anandkumar, arXiv:2611.09038v1, Appendix G.2,
equation (57)).  If `u` solves the periodic problem, `v` is regular, `|-v'' - κ² v - a| ≤ ε` in
`(0, L)`, `|v(0) - v(L)| ≤ δ₀`, and `|v'(0) - v'(L)| ≤ δ₁`, then
`|v - u| ≤ gainR κ L ε + δ₀ / (2 |sin(κ L / 2)|) + δ₁ / (2 κ |sin(κ L / 2)|)` at every point of
`[0, L]`. -/
theorem helmholtz_stability {κ L ε δ₀ δ₁ : ℝ} {a u v : ℝ → ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hs : sin (κ * L / 2) ≠ 0) (hu : Solves κ L a u) (hv : Regular L v)
    (hr : ∀ x ∈ Ioo 0 L, |-deriv (deriv v) x - κ ^ 2 * v x - a x| ≤ ε)
    (h₀ : |v 0 - v L| ≤ δ₀) (h₁ : |deriv v 0 - deriv v L| ≤ δ₁) :
    ∀ x ∈ Icc 0 L, |v x - u x| ≤
      gainR κ L * ε + δ₀ / (2 * |sin (κ * L / 2)|) + δ₁ / (2 * κ * |sin (κ * L / 2)|) := by
  intro x hx
  obtain ⟨hur, hue, hu0, hu1⟩ := hu
  obtain ⟨hz, hzd, hz2⟩ := hv.sub hur
  have hsrc : ∀ y ∈ Ioo 0 L, source κ (fun y => v y - u y) y =
      -deriv (deriv v) y - κ ^ 2 * v y - a y := fun y hy => by
    unfold source
    rw [hz2 y hy, ← hue y hy]
    ring
  have hb : ∀ y ∈ Ioo 0 L, |source κ (fun y => v y - u y) y| ≤ ε := fun y hy => by
    rw [hsrc y hy]; exact hr y hy
  have hrb := represent_bound hκ.ne' hs hz (source_integrable hL hz hb) hb hx
  rw [hzd 0 ⟨le_rfl, hL⟩, hzd L ⟨hL, le_rfl⟩, hu1,
    show v 0 - u 0 - (v L - u L) = v 0 - v L by rw [hu0]; ring,
    show deriv v 0 - deriv u L - (deriv v L - deriv u L) = deriv v 0 - deriv v L by ring] at hrb
  have hsp : 0 < |sin (κ * L / 2)| := abs_pos.mpr hs
  have c1 : |greenD κ L x| * |v 0 - v L| ≤ δ₀ / (2 * |sin (κ * L / 2)|) := by
    rw [div_eq_mul_one_div, mul_comm δ₀]
    exact mul_le_mul (abs_greenD_le κ L x) h₀ (abs_nonneg _) (by positivity)
  have c2 : |green κ L x| * |deriv v 0 - deriv v L| ≤ δ₁ / (2 * κ * |sin (κ * L / 2)|) := by
    rw [div_eq_mul_one_div, mul_comm δ₁]
    exact mul_le_mul (abs_green_le hκ x) h₁ (abs_nonneg _) (by positivity)
  linarith

/-- The residual's constant is at most `L / (2 κ |sin(κ L / 2)|)`, the bound that the checker
evaluates. -/
theorem gainR_le {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    gainR κ L ≤ L / (2 * κ * |sin (κ * L / 2)|) := by
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := L)
    (C := 1 / (2 * κ * |sin (κ * L / 2)|))
    (f := fun t => |green κ L t|) fun t _ => by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_green_le hκ t
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..L, |green κ L t| :=
    intervalIntegral.integral_nonneg hL fun t _ => abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0, sub_zero, abs_of_nonneg hL] at h
  unfold gainR
  calc _ ≤ 1 / (2 * κ * |sin (κ * L / 2)|) * L := h
    _ = L / (2 * κ * |sin (κ * L / 2)|) := by ring

/-- The residual's constant in the closed form of equation (57) (Hsiang, George, and Anandkumar,
arXiv:2611.09038v1, Appendix G.2): `gainR κ L = (∫₀^α |cos s| ds) / (κ² |sin α|)` with
`α = κ L / 2`. -/
theorem gainR_eq {κ L : ℝ} (hκ : 0 < κ) :
    gainR κ L = (∫ s in (0 : ℝ)..κ * L / 2, |cos s|) / (κ ^ 2 * |sin (κ * L / 2)|) := by
  have hc : Continuous fun s => |cos s| := continuous_cos.abs
  have e1 : (fun t => |green κ L t|) =
      fun t => |cos (κ * t - κ * L / 2)| / (2 * κ * |sin (κ * L / 2)|) := by
    funext t
    unfold green
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hκ, abs_two, show κ * (t - L / 2) =
      κ * t - κ * L / 2 by ring]
  have e2 : (∫ t in (0 : ℝ)..L, |cos (κ * t - κ * L / 2)|) =
      κ⁻¹ * ∫ s in -(κ * L / 2)..κ * L / 2, |cos s| := by
    rw [intervalIntegral.integral_comp_mul_sub (fun s => |cos s|) hκ.ne', smul_eq_mul]
    congr 2 <;> ring
  have e3 : (∫ s in -(κ * L / 2)..κ * L / 2, |cos s|) = 2 * ∫ s in (0 : ℝ)..κ * L / 2, |cos s| := by
    rw [← integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have : (∫ s in -(κ * L / 2)..0, |cos s|) = ∫ s in (0 : ℝ)..κ * L / 2, |cos s| := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := κ * L / 2) (fun s => |cos s|)
      simp only [Real.cos_neg, neg_zero] at h
      exact h.symm
    rw [this]
    ring
  unfold gainR
  rw [e1, intervalIntegral.integral_div, e2, e3]
  rcases eq_or_ne (sin (κ * L / 2)) 0 with hs | hs
  · simp [hs]
  · field_simp

/-- **The stability bound with the checker's constant.**  Under the hypotheses of
`helmholtz_stability` and `0 ≤ ε`,
`|v - u| ≤ (L ε + δ₁) / (2 κ |sin(κ L / 2)|) + δ₀ / (2 |sin(κ L / 2)|)` on `[0, L]`. -/
theorem helmholtz_stability' {κ L ε δ₀ δ₁ : ℝ} {a u v : ℝ → ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hs : sin (κ * L / 2) ≠ 0) (hu : Solves κ L a u) (hv : Regular L v)
    (hr : ∀ x ∈ Ioo 0 L, |-deriv (deriv v) x - κ ^ 2 * v x - a x| ≤ ε)
    (h₀ : |v 0 - v L| ≤ δ₀) (h₁ : |deriv v 0 - deriv v L| ≤ δ₁) :
    ∀ x ∈ Icc 0 L, |v x - u x| ≤
      (L * ε + δ₁) / (2 * κ * |sin (κ * L / 2)|) + δ₀ / (2 * |sin (κ * L / 2)|) := by
  intro x hx
  have h := helmholtz_stability hκ hL hs hu hv hr h₀ h₁ x hx
  have hg := mul_le_mul_of_nonneg_right (gainR_le hκ hL) hε
  have e : (L * ε + δ₁) / (2 * κ * |sin (κ * L / 2)|) =
      L / (2 * κ * |sin (κ * L / 2)|) * ε + δ₁ / (2 * κ * |sin (κ * L / 2)|) := by ring
  rw [e]
  linarith

/-- Two solutions of the same periodic problem agree on `[0, L]` away from the resonances. -/
theorem helmholtz_unique {κ L : ℝ} {a u w : ℝ → ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hs : sin (κ * L / 2) ≠ 0) (hu : Solves κ L a u) (hw : Solves κ L a w) :
    EqOn w u (Icc 0 L) := by
  intro x hx
  have h := helmholtz_stability (ε := 0) (δ₀ := 0) (δ₁ := 0) hκ hL hs hu hw.1
    (fun y hy => by rw [← hw.2.1 y hy]; simp) (by rw [hw.2.2.1]; simp)
    (by rw [hw.2.2.2]; simp) x hx
  simp only [mul_zero, zero_div, add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end Library.Numerics.Helmholtz
