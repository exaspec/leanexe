module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
The Fourier coefficient of a real function on `[0, L]` with the normalization
`ẑₖ = (1/L) ∫₀ᴸ z(s) exp(-2πiks/L) ds`.  For `z` integrable on `[0, L]` the coefficient has the real
part `(1/L) ∫ z(s) cos(ωs) ds` and the imaginary part `-(1/L) ∫ z(s) sin(ωs) ds`, for
`ω = 2πk/L` (`coeff_re`, `coeff_im`); for `L > 0` it is Mathlib's `fourierCoeffOn` of the complex
function `s ↦ z(s)` on `[0, L]`, the coefficient of the function on the circle `ℝ / Lℤ`
(`coeff_eq_fourierCoeffOn`).  The coefficients of a real function satisfy `ẑ₋ₖ = conj ẑₖ`
(`coeff_neg`), and a constant `c` has `ẑ₀ = c` and `ẑₖ = 0` for `k ≠ 0` (`coeff_const`).
-/

namespace Library.Numerics.Integration.Fourier

open MeasureTheory

/-- The coefficient of mode `k` of `z` on `[0, L]`, `ẑₖ = (1/L) ∫₀ᴸ z(s) exp(-2πiks/L) ds`. -/
noncomputable def coeff (z : ℝ → ℝ) (L : ℝ) (k : ℤ) : ℂ :=
  1 / L * ∫ s in (0 : ℝ)..L, (z s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * s / L)

theorem phase_eq (L : ℝ) (k : ℤ) (s : ℝ) :
    -2 * (Real.pi : ℂ) * Complex.I * k * s / L =
      ((-(2 * Real.pi * k / L * s) : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

theorem integrand_integrable {z : ℝ → ℝ} {L : ℝ} (hz : IntervalIntegrable z volume 0 L) (k : ℤ) :
    IntervalIntegrable
      (fun s : ℝ => (z s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * s / L)) volume 0 L := by
  have hc : IntervalIntegrable (fun s : ℝ => (z s : ℂ)) volume 0 L := ⟨hz.1.ofReal, hz.2.ofReal⟩
  exact hc.mul_continuousOn (Continuous.continuousOn (by fun_prop))

theorem inv_eq (L : ℝ) : (1 / (L : ℂ)) = ((1 / L : ℝ) : ℂ) := by push_cast; ring

/-- The real part of `ẑₖ` is `(1/L) ∫₀ᴸ z(s) cos(ωs) ds` for `ω = 2πk/L`. -/
theorem coeff_re {z : ℝ → ℝ} {L : ℝ} (hz : IntervalIntegrable z volume 0 L) (k : ℤ) :
    (coeff z L k).re = (∫ s in (0 : ℝ)..L, z s * Real.cos (2 * Real.pi * k / L * s)) / L := by
  have hre : ∀ s : ℝ, RCLike.re ((z s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * s / L)) =
      z s * Real.cos (2 * Real.pi * k / L * s) := fun s => by
    rw [RCLike.re_to_complex, phase_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]
  unfold coeff
  rw [inv_eq, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re (integrand_integrable hz k)]
  simp only [hre]
  ring

/-- The imaginary part of `ẑₖ` is `-(1/L) ∫₀ᴸ z(s) sin(ωs) ds` for `ω = 2πk/L`. -/
theorem coeff_im {z : ℝ → ℝ} {L : ℝ} (hz : IntervalIntegrable z volume 0 L) (k : ℤ) :
    (coeff z L k).im = -((∫ s in (0 : ℝ)..L, z s * Real.sin (2 * Real.pi * k / L * s)) / L) := by
  have him : ∀ s : ℝ, RCLike.im ((z s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * s / L)) =
      -(z s * Real.sin (2 * Real.pi * k / L * s)) := fun s => by
    rw [RCLike.im_to_complex, phase_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, mul_neg]
  unfold coeff
  rw [inv_eq, Complex.im_ofReal_mul, ← RCLike.im_to_complex,
    ← intervalIntegral.intervalIntegral_im (integrand_integrable hz k)]
  simp only [him, intervalIntegral.integral_neg]
  ring

/-- For `L > 0`, `ẑₖ` is Mathlib's `fourierCoeffOn` on `[0, L]` of the complex function `s ↦ z(s)`:
the coefficient `(1/L) ∫₀ᴸ e₋ₖ(s) z(s) ds` with the character `eₙ(s) = exp(2πins/L)` of the circle
`ℝ / Lℤ`. -/
theorem coeff_eq_fourierCoeffOn {L : ℝ} (hL : 0 < L) (z : ℝ → ℝ) (k : ℤ) :
    coeff z L k = fourierCoeffOn hL (fun s => (z s : ℂ)) k := by
  rw [fourierCoeffOn_eq_integral (fun s => (z s : ℂ)) k hL, coeff]
  simp only [fourier_coe_apply, sub_zero, Complex.real_smul]
  rw [← inv_eq]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- The coefficients of a real function satisfy `ẑ₋ₖ = conj ẑₖ`. -/
theorem coeff_neg {z : ℝ → ℝ} {L : ℝ} (hz : IntervalIntegrable z volume 0 L) (k : ℤ) :
    coeff z L (-k) = (starRingEnd ℂ) (coeff z L k) := by
  have hc : ∀ s : ℝ, z s * Real.cos (2 * Real.pi * ((-k : ℤ) : ℝ) / L * s) =
      z s * Real.cos (2 * Real.pi * k / L * s) := fun s => by
    rw [show 2 * Real.pi * ((-k : ℤ) : ℝ) / L * s = -(2 * Real.pi * k / L * s) by push_cast; ring,
      Real.cos_neg]
  have hs : ∀ s : ℝ, z s * Real.sin (2 * Real.pi * ((-k : ℤ) : ℝ) / L * s) =
      -(z s * Real.sin (2 * Real.pi * k / L * s)) := fun s => by
    rw [show 2 * Real.pi * ((-k : ℤ) : ℝ) / L * s = -(2 * Real.pi * k / L * s) by push_cast; ring,
      Real.sin_neg, mul_neg]
  apply Complex.ext
  · rw [coeff_re hz, Complex.conj_re, coeff_re hz]
    simp only [hc]
  · rw [coeff_im hz, Complex.conj_im, coeff_im hz]
    simp only [hs, intervalIntegral.integral_neg]
    ring

/-- A constant `c` on `[0, L]` has `ẑ₀ = c` and `ẑₖ = 0` for `k ≠ 0`. -/
theorem coeff_const {L : ℝ} (hL : 0 < L) (c : ℝ) (k : ℤ) :
    coeff (fun _ => c) L k = if k = 0 then (c : ℂ) else 0 := by
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  unfold coeff
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    field_simp
  · have hc : (-2 * Real.pi * Complex.I * k / L : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
        this) hL'
    have e : ∀ s : ℝ, (c : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * s / L) =
        c * Complex.exp (-2 * Real.pi * Complex.I * k / L * s) := fun s => by
      ring_nf
    have hp : Complex.exp (-2 * Real.pi * Complex.I * k / L * L) = 1 := by
      rw [show (-2 * Real.pi * Complex.I * k / L * L : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        by field_simp; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    simp only [e, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, hp,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

end Library.Numerics.Integration.Fourier
