module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
A linear functional applied to one continuous Fourier layer, over the reals.  For a real function
`z` on `[0, 1]` the layer is
`F(t) = b + w z(t) + ∫₀¹ (r + a cos 2π(t - s) + c sin 2π(t - s)) z(s) ds`, and the functional with
coefficients `k = (D, p, q₀, q₁, q₂)` is
`G(g, x) = D + p g(x) + ∫₀¹ (q₀ + q₁ cos 2π(t - x) + q₂ sin 2π(t - x)) g(t) dt`.

`functional_layer` states that the functional applied to the layer equals the functional with the
coefficients `compose k b w r a c` applied to `z`, for every `z` integrable on `[0, 1]` and every
real `x`.  The proof expands both kernels by the subtraction formulas into the three moments
`∫ z`, `∫ cos(2πs) z(s) ds`, and `∫ sin(2πs) z(s) ds`, with the integrals over `[0, 1]` of
`cos 2πt`, `sin 2πt`, their squares, and their product.

`functional_bound` states that for `ℓ ≤ z ≤ h` on `[0, 1]` and `x ∈ [0, 1]` the functional lies
within `radius ℓ h k = (h - ℓ)/2 (|p| + |q₀| + |q₁| + |q₂|)` of
`center ℓ h k = D + (p + q₀)(ℓ + h)/2`: the point value and the mean of `z` lie within `(h - ℓ)/2`
of the midpoint, and each sinusoidal moment of `z` is the moment of `z - (ℓ + h)/2`, whose
magnitude is at most `(h - ℓ)/2` (`moment_le`).  `functional_layer_bound` and its continuous form
`functional_layer_bound_continuous` combine the two.
-/

namespace Library.Numerics.Fourier.Functional

open MeasureTheory Real Set

/-- The kernel `r + a cos(2πu) + c sin(2πu)`. -/
noncomputable def kernel (r a c u : ℝ) : ℝ := r + a * cos (2 * π * u) + c * sin (2 * π * u)

/-- The layer `F(t) = b + w z(t) + ∫₀¹ kernel r a c (t - s) z(s) ds`. -/
noncomputable def layer (b w r a c : ℝ) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  b + w * z t + ∫ s in (0 : ℝ)..1, kernel r a c (t - s) * z s

/-- The coefficients `(D, p, q₀, q₁, q₂)` of a functional. -/
structure Coeffs where
  D : ℝ
  p : ℝ
  q₀ : ℝ
  q₁ : ℝ
  q₂ : ℝ

/-- The functional `D + p g(x) + ∫₀¹ kernel q₀ q₁ q₂ (t - x) g(t) dt`. -/
noncomputable def functional (k : Coeffs) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  k.D + k.p * g x + ∫ t in (0 : ℝ)..1, kernel k.q₀ k.q₁ k.q₂ (t - x) * g t

/-- The coefficients of the functional after substitution of the layer. -/
noncomputable def compose (k : Coeffs) (b w r a c : ℝ) : Coeffs where
  D := k.D + b * (k.p + k.q₀)
  p := k.p * w
  q₀ := k.p * r + (w + r) * k.q₀
  q₁ := k.p * a + w * k.q₁ + (a * k.q₁ + c * k.q₂) / 2
  q₂ := -(k.p * c) + w * k.q₂ + (a * k.q₂ - c * k.q₁) / 2

/-- The center of the enclosure of the functional over functions between `ℓ` and `h`. -/
noncomputable def center (ℓ h : ℝ) (k : Coeffs) : ℝ := k.D + (k.p + k.q₀) * ((ℓ + h) / 2)

/-- The radius of the enclosure: each moment of `z - (ℓ + h)/2` is at most `(h - ℓ)/2`. -/
noncomputable def radius (ℓ h : ℝ) (k : Coeffs) : ℝ :=
  (h - ℓ) / 2 * (|k.p| + |k.q₀| + |k.q₁| + |k.q₂|)

theorem center_compose (ℓ h : ℝ) (k : Coeffs) (b w r a c : ℝ) :
    center ℓ h (compose k b w r a c) = k.D + (k.p + k.q₀) * (b + (w + r) * ((ℓ + h) / 2)) := by
  simp only [center, compose]
  ring

/-! ### Integrals of the sinusoids over a period -/

theorem two_pi_ne_zero : (2 * π : ℝ) ≠ 0 := by positivity

theorem integral_cos_period : ∫ t in (0 : ℝ)..1, cos (2 * π * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) two_pi_ne_zero, integral_cos]
  simp

theorem integral_sin_period : ∫ t in (0 : ℝ)..1, sin (2 * π * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) two_pi_ne_zero, integral_sin]
  simp

theorem integral_cos_sq_period : ∫ t in (0 : ℝ)..1, cos (2 * π * t) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) two_pi_ne_zero, integral_cos_sq]
  simp only [mul_zero, mul_one, cos_zero, sin_zero, cos_two_pi, sin_two_pi, smul_eq_mul]
  field_simp
  ring

theorem integral_sin_sq_period : ∫ t in (0 : ℝ)..1, sin (2 * π * t) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) two_pi_ne_zero, integral_sin_sq]
  simp only [mul_zero, mul_one, cos_zero, sin_zero, cos_two_pi, sin_two_pi, smul_eq_mul]
  field_simp
  ring

theorem integral_sin_mul_cos_period :
    ∫ t in (0 : ℝ)..1, sin (2 * π * t) * cos (2 * π * t) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x * cos x) two_pi_ne_zero,
    integral_sin_mul_cos₁]
  simp

/-! ### Expansions of the kernel and the layer -/

theorem kernel_sub (r a c t x : ℝ) :
    kernel r a c (t - x) = r + (a * cos (2 * π * x) - c * sin (2 * π * x)) * cos (2 * π * t) +
      (a * sin (2 * π * x) + c * cos (2 * π * x)) * sin (2 * π * t) := by
  unfold kernel
  rw [mul_sub, cos_sub, sin_sub]
  ring

theorem cont_cos : Continuous fun t : ℝ => cos (2 * π * t) := by fun_prop

theorem cont_sin : Continuous fun t : ℝ => sin (2 * π * t) := by fun_prop

/-- The integral of a trigonometric polynomial of degree 2 over a period. -/
theorem integral_trig_poly (e α₁ α₂ α₃ α₄ α₅ : ℝ) :
    ∫ t in (0 : ℝ)..1, (e + α₁ * cos (2 * π * t) + α₂ * sin (2 * π * t) +
        α₃ * cos (2 * π * t) ^ 2 + α₄ * sin (2 * π * t) ^ 2 +
        α₅ * (sin (2 * π * t) * cos (2 * π * t))) = e + α₃ / 2 + α₄ / 2 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_period, integral_sin_period, integral_cos_sq_period, integral_sin_sq_period,
      integral_sin_mul_cos_period, smul_eq_mul]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The moments of `z` that the expansions produce. -/
theorem integral_moments {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1) (k₀ k₁ k₂ : ℝ) :
    ∫ t in (0 : ℝ)..1, (k₀ * z t + k₁ * (cos (2 * π * t) * z t) + k₂ * (sin (2 * π * t) * z t)) =
      k₀ * (∫ t in (0 : ℝ)..1, z t) + k₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * t) * z t) +
        k₂ * ∫ t in (0 : ℝ)..1, sin (2 * π * t) * z t := by
  have hc : IntervalIntegrable (fun t => cos (2 * π * t) * z t) volume 0 1 :=
    hz.continuousOn_mul cont_cos.continuousOn
  have hs : IntervalIntegrable (fun t => sin (2 * π * t) * z t) volume 0 1 :=
    hz.continuousOn_mul cont_sin.continuousOn
  rw [intervalIntegral.integral_add ((hz.const_mul _).add (hc.const_mul _)) (hs.const_mul _),
    intervalIntegral.integral_add (hz.const_mul _) (hc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- The integral of a trigonometric polynomial of degree 1 times a function of the same form plus
a multiple of `z`. -/
theorem integral_trig {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1)
    (k₀ k₁ k₂ e₀ w e₁ e₂ : ℝ) :
    ∫ t in (0 : ℝ)..1, (k₀ + k₁ * cos (2 * π * t) + k₂ * sin (2 * π * t)) *
        (e₀ + w * z t + e₁ * cos (2 * π * t) + e₂ * sin (2 * π * t)) =
      k₀ * e₀ + w * (k₀ * (∫ t in (0 : ℝ)..1, z t) +
        k₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * t) * z t) +
          k₂ * ∫ t in (0 : ℝ)..1, sin (2 * π * t) * z t) + (k₁ * e₁ + k₂ * e₂) / 2 := by
  have hc : IntervalIntegrable (fun t => cos (2 * π * t) * z t) volume 0 1 :=
    hz.continuousOn_mul cont_cos.continuousOn
  have hs : IntervalIntegrable (fun t => sin (2 * π * t) * z t) volume 0 1 :=
    hz.continuousOn_mul cont_sin.continuousOn
  have e : ∀ t, (k₀ + k₁ * cos (2 * π * t) + k₂ * sin (2 * π * t)) *
      (e₀ + w * z t + e₁ * cos (2 * π * t) + e₂ * sin (2 * π * t)) =
      (k₀ * e₀ + (k₀ * e₁ + k₁ * e₀) * cos (2 * π * t) + (k₀ * e₂ + k₂ * e₀) * sin (2 * π * t) +
        k₁ * e₁ * cos (2 * π * t) ^ 2 + k₂ * e₂ * sin (2 * π * t) ^ 2 +
        (k₁ * e₂ + k₂ * e₁) * (sin (2 * π * t) * cos (2 * π * t))) +
      w * (k₀ * z t + k₁ * (cos (2 * π * t) * z t) + k₂ * (sin (2 * π * t) * z t)) := by
    intro t; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((((hz.const_mul _).add (hc.const_mul _)).add (hs.const_mul _)).const_mul _),
    intervalIntegral.integral_const_mul, integral_trig_poly, integral_moments hz]
  ring

/-- The layer in terms of the three moments of `z`. -/
theorem layer_eq {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1) (b w r a c t : ℝ) :
    layer b w r a c z t = b + w * z t + r * (∫ s in (0 : ℝ)..1, z s) +
      (a * (∫ s in (0 : ℝ)..1, cos (2 * π * s) * z s) -
        c * ∫ s in (0 : ℝ)..1, sin (2 * π * s) * z s) * cos (2 * π * t) +
      (a * (∫ s in (0 : ℝ)..1, sin (2 * π * s) * z s) +
        c * ∫ s in (0 : ℝ)..1, cos (2 * π * s) * z s) * sin (2 * π * t) := by
  unfold layer
  have e : ∀ s, kernel r a c (t - s) * z s =
      r * z s + (a * cos (2 * π * t) + c * sin (2 * π * t)) * (cos (2 * π * s) * z s) +
        (a * sin (2 * π * t) - c * cos (2 * π * t)) * (sin (2 * π * s) * z s) := by
    intro s
    unfold kernel
    rw [mul_sub, cos_sub, sin_sub]
    ring
  simp_rw [e]
  rw [integral_moments hz]
  ring

/-! ### The identity -/

/-- **The substitution identity.**  For every `z` integrable on `[0, 1]` and every real `x`, the
functional with coefficients `k` applied to the layer equals the functional with the coefficients
`compose k b w r a c` applied to `z`. -/
theorem functional_layer {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1) (k : Coeffs)
    (b w r a c x : ℝ) :
    functional k (layer b w r a c z) x = functional (compose k b w r a c) z x := by
  unfold functional
  have hL : ∀ t, layer b w r a c z t =
      (b + r * (∫ s in (0 : ℝ)..1, z s)) + w * z t +
        (a * (∫ s in (0 : ℝ)..1, cos (2 * π * s) * z s) -
          c * ∫ s in (0 : ℝ)..1, sin (2 * π * s) * z s) * cos (2 * π * t) +
        (a * (∫ s in (0 : ℝ)..1, sin (2 * π * s) * z s) +
          c * ∫ s in (0 : ℝ)..1, cos (2 * π * s) * z s) * sin (2 * π * t) := by
    intro t
    rw [layer_eq hz]
    ring
  have hZ : ∀ (k₀ k₁ k₂ : ℝ), ∫ t in (0 : ℝ)..1,
      (k₀ + k₁ * cos (2 * π * t) + k₂ * sin (2 * π * t)) * z t =
      k₀ * (∫ t in (0 : ℝ)..1, z t) + k₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * t) * z t) +
        k₂ * ∫ t in (0 : ℝ)..1, sin (2 * π * t) * z t := by
    intro k₀ k₁ k₂
    have e : ∀ t, (k₀ + k₁ * cos (2 * π * t) + k₂ * sin (2 * π * t)) * z t =
        k₀ * z t + k₁ * (cos (2 * π * t) * z t) + k₂ * (sin (2 * π * t) * z t) := by
      intro t; ring
    simp_rw [e]
    exact integral_moments hz k₀ k₁ k₂
  simp only [hL, kernel_sub]
  rw [integral_trig hz, hZ]
  simp only [compose]
  ring

/-! ### Linearity and the moment bounds -/

/-- The functional as a sum of the point term, the mean, and the two sinusoidal moments. -/
theorem functional_expand {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) (k : Coeffs)
    (x : ℝ) :
    functional k g x = k.D + k.p * g x + k.q₀ * (∫ t in (0 : ℝ)..1, g t) +
      k.q₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * (t - x)) * g t) +
        k.q₂ * ∫ t in (0 : ℝ)..1, sin (2 * π * (t - x)) * g t := by
  unfold functional kernel
  have hc : IntervalIntegrable (fun t => cos (2 * π * (t - x)) * g t) volume 0 1 :=
    hg.continuousOn_mul (by fun_prop : Continuous fun t : ℝ => cos (2 * π * (t - x))).continuousOn
  have hs : IntervalIntegrable (fun t => sin (2 * π * (t - x)) * g t) volume 0 1 :=
    hg.continuousOn_mul (by fun_prop : Continuous fun t : ℝ => sin (2 * π * (t - x))).continuousOn
  have e : ∀ t, (k.q₀ + k.q₁ * cos (2 * π * (t - x)) + k.q₂ * sin (2 * π * (t - x))) * g t =
      k.q₀ * g t + k.q₁ * (cos (2 * π * (t - x)) * g t) + k.q₂ * (sin (2 * π * (t - x)) * g t) := by
    intro t; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((hg.const_mul _).add (hc.const_mul _)) (hs.const_mul _),
    intervalIntegral.integral_add (hg.const_mul _) (hc.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem integral_cos_shift (y : ℝ) : ∫ t in (0 : ℝ)..1, cos (2 * π * (t - y)) = 0 := by
  have e : ∀ t, cos (2 * π * (t - y)) =
      cos (2 * π * y) * cos (2 * π * t) + sin (2 * π * y) * sin (2 * π * t) := by
    intro t; rw [mul_sub, cos_sub]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((cont_cos.intervalIntegrable _ _).const_mul _)
      ((cont_sin.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_period,
    integral_sin_period]
  ring

theorem integral_sin_shift (y : ℝ) : ∫ t in (0 : ℝ)..1, sin (2 * π * (t - y)) = 0 := by
  have e : ∀ t, sin (2 * π * (t - y)) =
      cos (2 * π * y) * sin (2 * π * t) - sin (2 * π * y) * cos (2 * π * t) := by
    intro t; rw [mul_sub, sin_sub]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((cont_sin.intervalIntegrable _ _).const_mul _)
      ((cont_cos.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_period,
    integral_sin_period]
  ring

/-- The mean over `[0, 1]` of a function between `α` and `β` lies between them. -/
theorem integral_between {g : ℝ → ℝ} {α β : ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, α ≤ g t ∧ g t ≤ β) :
    α ≤ (∫ t in (0 : ℝ)..1, g t) ∧ (∫ t in (0 : ℝ)..1, g t) ≤ β := by
  constructor
  · have := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hg
      (fun t ht => (hb t ht).1)
    simpa using this
  · have := intervalIntegral.integral_mono_on zero_le_one hg intervalIntegrable_const
      (fun t ht => (hb t ht).2)
    simpa using this

/-- A moment against a function of magnitude at most 1 and integral 0 of a function between `α`
and `β` is at most `(β - α)/2` in magnitude: it is the moment of `g - (α + β)/2`. -/
theorem moment_le {φ g : ℝ → ℝ} {α β : ℝ} (hφ : Continuous φ) (hφ1 : ∀ t, |φ t| ≤ 1)
    (hφ0 : ∫ t in (0 : ℝ)..1, φ t = 0) (hg : IntervalIntegrable g volume 0 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, α ≤ g t ∧ g t ≤ β) :
    |∫ t in (0 : ℝ)..1, φ t * g t| ≤ (β - α) / 2 := by
  set m := (α + β) / 2 with hm
  have hgm : IntervalIntegrable (fun t => φ t * (g t - m)) volume 0 1 :=
    (hg.sub intervalIntegrable_const).continuousOn_mul hφ.continuousOn
  have e : ∀ t, φ t * g t = φ t * (g t - m) + m * φ t := by intro t; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add hgm ((hφ.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, hφ0, mul_zero, add_zero]
  have hb0 := hb 0 ⟨le_refl _, zero_le_one⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := (β - α) / 2) (f := fun t => φ t * (g t - m)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      obtain ⟨h1, h2⟩ := hb t ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hd : |g t - m| ≤ (β - α) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |φ t| * |g t - m| ≤ 1 * ((β - α) / 2) :=
            mul_le_mul (hφ1 t) hd (abs_nonneg _) zero_le_one
        _ = (β - α) / 2 := one_mul _)
  rw [Real.norm_eq_abs] at h
  simpa using h

/-! ### The enclosure -/

/-- **The enclosure of a functional.**  For `z` integrable on `[0, 1]` with `ℓ ≤ z ≤ h` there and
`x ∈ [0, 1]`, the functional lies within `radius ℓ h k` of `center ℓ h k`. -/
theorem functional_bound {z : ℝ → ℝ} {ℓ h x : ℝ} (hz : IntervalIntegrable z volume 0 1)
    (hzb : ∀ s ∈ Icc (0 : ℝ) 1, ℓ ≤ z s ∧ z s ≤ h) (hx : x ∈ Icc (0 : ℝ) 1) (k : Coeffs) :
    |functional k z x - center ℓ h k| ≤ radius ℓ h k := by
  rw [functional_expand hz]
  obtain ⟨hx1, hx2⟩ := hzb x hx
  have b1 : |z x - (ℓ + h) / 2| ≤ (h - ℓ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨i1, i2⟩ := integral_between hz hzb
  have b2 : |(∫ t in (0 : ℝ)..1, z t) - (ℓ + h) / 2| ≤ (h - ℓ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have b3 := moment_le (φ := fun t => cos (2 * π * (t - x))) (by fun_prop)
    (fun t => abs_cos_le_one _) (integral_cos_shift x) hz hzb
  have b4 := moment_le (φ := fun t => sin (2 * π * (t - x))) (by fun_prop)
    (fun t => abs_sin_le_one _) (integral_sin_shift x) hz hzb
  have e : k.D + k.p * z x + k.q₀ * (∫ t in (0 : ℝ)..1, z t) +
      k.q₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * (t - x)) * z t) +
      k.q₂ * (∫ t in (0 : ℝ)..1, sin (2 * π * (t - x)) * z t) - center ℓ h k =
      k.p * (z x - (ℓ + h) / 2) + k.q₀ * ((∫ t in (0 : ℝ)..1, z t) - (ℓ + h) / 2) +
        k.q₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * (t - x)) * z t) +
        k.q₂ * (∫ t in (0 : ℝ)..1, sin (2 * π * (t - x)) * z t) := by
    simp only [center]; ring
  rw [e]
  have m1 : |k.p * (z x - (ℓ + h) / 2)| ≤ |k.p| * ((h - ℓ) / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
  have m2 : |k.q₀ * ((∫ t in (0 : ℝ)..1, z t) - (ℓ + h) / 2)| ≤ |k.q₀| * ((h - ℓ) / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
  have m3 : |k.q₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * (t - x)) * z t)| ≤ |k.q₁| * ((h - ℓ) / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b3 (abs_nonneg _)
  have m4 : |k.q₂ * (∫ t in (0 : ℝ)..1, sin (2 * π * (t - x)) * z t)| ≤ |k.q₂| * ((h - ℓ) / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b4 (abs_nonneg _)
  have t1 := abs_add_le (k.p * (z x - (ℓ + h) / 2) + k.q₀ * ((∫ t in (0 : ℝ)..1, z t) - (ℓ + h) / 2) +
    k.q₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * (t - x)) * z t))
    (k.q₂ * (∫ t in (0 : ℝ)..1, sin (2 * π * (t - x)) * z t))
  have t2 := abs_add_le (k.p * (z x - (ℓ + h) / 2) + k.q₀ * ((∫ t in (0 : ℝ)..1, z t) - (ℓ + h) / 2))
    (k.q₁ * (∫ t in (0 : ℝ)..1, cos (2 * π * (t - x)) * z t))
  have t3 := abs_add_le (k.p * (z x - (ℓ + h) / 2)) (k.q₀ * ((∫ t in (0 : ℝ)..1, z t) - (ℓ + h) / 2))
  unfold radius
  linarith

/-- **The enclosure of the functional of the layer.**  For `z` integrable on `[0, 1]` with
`ℓ ≤ z ≤ h` there and `x ∈ [0, 1]`, the functional `k` of the layer lies within
`radius ℓ h (compose k b w r a c)` of `center ℓ h (compose k b w r a c)`. -/
theorem functional_layer_bound {z : ℝ → ℝ} {ℓ h x : ℝ} (hz : IntervalIntegrable z volume 0 1)
    (hzb : ∀ s ∈ Icc (0 : ℝ) 1, ℓ ≤ z s ∧ z s ≤ h) (hx : x ∈ Icc (0 : ℝ) 1) (k : Coeffs)
    (b w r a c : ℝ) :
    |functional k (layer b w r a c z) x - center ℓ h (compose k b w r a c)| ≤
      radius ℓ h (compose k b w r a c) := by
  rw [functional_layer hz]
  exact functional_bound hz hzb hx _

/-- **The composed radius is at most the direct one.**  For `ℓ ≤ h`, the radius at the composed
coefficients is at most `(h - ℓ)/2 (|w| + |r| + |a| + |c|)(|p| + |q₀| + |q₁| + |q₂|)`, the radius
of the ordinary interval evaluation that encloses the layer's range first: each term of the composed
coefficients occurs in the expansion of the product with a coefficient at least as large. -/
theorem radius_compose_le {ℓ h : ℝ} (hle : ℓ ≤ h) (k : Coeffs) (b w r a c : ℝ) :
    radius ℓ h (compose k b w r a c) ≤
      (h - ℓ) / 2 * ((|w| + |r| + |a| + |c|) * (|k.p| + |k.q₀| + |k.q₁| + |k.q₂|)) := by
  unfold radius
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  simp only [compose]
  have e1 : |k.p * w| = |k.p| * |w| := abs_mul _ _
  have e2 : |k.p * r + (w + r) * k.q₀| ≤ |k.p| * |r| + (|w| + |r|) * |k.q₀| := by
    have := abs_add_le (k.p * r) ((w + r) * k.q₀)
    rw [abs_mul, abs_mul] at this
    have := mul_le_mul_of_nonneg_right (abs_add_le w r) (abs_nonneg k.q₀)
    linarith
  have e3 : |k.p * a + w * k.q₁ + (a * k.q₁ + c * k.q₂) / 2| ≤
      |k.p| * |a| + |w| * |k.q₁| + (|a| * |k.q₁| + |c| * |k.q₂|) / 2 := by
    have t1 := abs_add_le (k.p * a + w * k.q₁) ((a * k.q₁ + c * k.q₂) / 2)
    have t2 := abs_add_le (k.p * a) (w * k.q₁)
    have t3 := abs_add_le (a * k.q₁) (c * k.q₂)
    have t4 : |(a * k.q₁ + c * k.q₂) / 2| = |a * k.q₁ + c * k.q₂| / 2 := by
      rw [abs_div]; norm_num
    rw [abs_mul, abs_mul] at t2 t3
    linarith
  have e4 : |-(k.p * c) + w * k.q₂ + (a * k.q₂ - c * k.q₁) / 2| ≤
      |k.p| * |c| + |w| * |k.q₂| + (|a| * |k.q₂| + |c| * |k.q₁|) / 2 := by
    have t1 := abs_add_le (-(k.p * c) + w * k.q₂) ((a * k.q₂ - c * k.q₁) / 2)
    have t2 := abs_add_le (-(k.p * c)) (w * k.q₂)
    have t3 := abs_sub (a * k.q₂) (c * k.q₁)
    have t4 : |(a * k.q₂ - c * k.q₁) / 2| = |a * k.q₂ - c * k.q₁| / 2 := by
      rw [abs_div]; norm_num
    rw [abs_neg, abs_mul, abs_mul] at t2
    rw [abs_mul, abs_mul] at t3
    linarith
  have := mul_nonneg (abs_nonneg a) (abs_nonneg k.q₁)
  have := mul_nonneg (abs_nonneg c) (abs_nonneg k.q₂)
  have := mul_nonneg (abs_nonneg a) (abs_nonneg k.q₂)
  have := mul_nonneg (abs_nonneg c) (abs_nonneg k.q₁)
  have := mul_nonneg (abs_nonneg a) (abs_nonneg k.q₀)
  have := mul_nonneg (abs_nonneg c) (abs_nonneg k.q₀)
  have := mul_nonneg (abs_nonneg r) (abs_nonneg k.q₁)
  have := mul_nonneg (abs_nonneg r) (abs_nonneg k.q₂)
  nlinarith

theorem intervalIntegrable_of_continuousOn {z : ℝ → ℝ} (hz : ContinuousOn z (Icc 0 1)) :
    IntervalIntegrable z volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

/-- `functional_layer_bound` for the functions continuous on `[0, 1]`. -/
theorem functional_layer_bound_continuous {z : ℝ → ℝ} {ℓ h x : ℝ}
    (hz : ContinuousOn z (Icc 0 1)) (hzb : ∀ s ∈ Icc (0 : ℝ) 1, ℓ ≤ z s ∧ z s ≤ h)
    (hx : x ∈ Icc (0 : ℝ) 1) (k : Coeffs) (b w r a c : ℝ) :
    |functional k (layer b w r a c z) x - center ℓ h (compose k b w r a c)| ≤
      radius ℓ h (compose k b w r a c) :=
  functional_layer_bound (intervalIntegrable_of_continuousOn hz) hzb hx k b w r a c

end Library.Numerics.Fourier.Functional
