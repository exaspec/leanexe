module

public import Library.Numerics.Integration.Fourier.Spec
public import Library.Numerics.Fourier.Spectral.Spec

@[expose] public section

/-!
Linearity of the integration library's Fourier coefficient `coeff`, which the network's Fourier layer
uses, Bessel's inequality on `[0, L]`, and the bound of a spectral sum by an `ℓ²` norm of its
multipliers.

`coeff φ L k = (1/L) ∫₀ᴸ φ(s) e^(-2πiks/L) ds` is linear on functions integrable on `[0, L]`
(`coeff_add`, `coeff_sub`, `coeff_sum`) and homogeneous without integrability (`coeff_const_mul`).
For `L > 0` it is Mathlib's `fourierCoeffOn` (`coeff_eq_fourierCoeffOn`), so Parseval's identity
`hasSum_sq_fourierCoeffOn` for a function square integrable on `(0, L]` gives Bessel's inequality
`Σ_{k ∈ s} ‖ẑ_k‖² ≤ (1/L) ∫₀ᴸ φ²` for every finite set `s` of modes (`sum_norm_coeff_sq_le`).  The
identity concerns the restriction of `φ` to `(0, L]` and needs no periodicity, derivative, or equality
of the values at the ends.  A function integrable on `[0, L]` and bounded by `D` there has
`Σ_{k ∈ s} ‖ẑ_k‖² ≤ D²` (`sum_norm_coeff_sq_le_sq`).

`spectral_re_le` bounds the real part of the spectral sum
`Σ_{|k| ≤ K} β_(k + K) ẑ_k e^(2πikx/L)` at every real `x` by `H D` when `Σ_{m < 2K + 1} ‖β_m‖² ≤ H²`,
by the triangle inequality, `|e^(2πikx/L)| = 1`, the Cauchy–Schwarz inequality over the modes, and
Bessel's inequality.
-/

namespace LearnedPerturbation

open MeasureTheory Set
open Library.Numerics.Integration.Fourier (coeff integrand_integrable coeff_eq_fourierCoeffOn)
open Library.Numerics.Fourier.Spectral (spectralSum)

/-! ### Linearity of the coefficient -/

theorem coeff_add {f g : ℝ → ℝ} {L : ℝ} (hf : IntervalIntegrable f volume 0 L)
    (hg : IntervalIntegrable g volume 0 L) (k : ℤ) :
    coeff (fun s => f s + g s) L k = coeff f L k + coeff g L k := by
  unfold coeff
  rw [← mul_add, ← intervalIntegral.integral_add (integrand_integrable hf k)
    (integrand_integrable hg k)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  push_cast
  ring

theorem coeff_sub {f g : ℝ → ℝ} {L : ℝ} (hf : IntervalIntegrable f volume 0 L)
    (hg : IntervalIntegrable g volume 0 L) (k : ℤ) :
    coeff (fun s => f s - g s) L k = coeff f L k - coeff g L k := by
  unfold coeff
  rw [← mul_sub, ← intervalIntegral.integral_sub (integrand_integrable hf k)
    (integrand_integrable hg k)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  push_cast
  ring

theorem coeff_const_mul (c : ℝ) (f : ℝ → ℝ) (L : ℝ) (k : ℤ) :
    coeff (fun s => c * f s) L k = c * coeff f L k := by
  unfold coeff
  have h : ∀ s : ℝ, ((c * f s : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * s / L) =
      (c : ℂ) * ((f s : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * s / L)) := fun s => by
    push_cast
    ring
  simp only [h, intervalIntegral.integral_const_mul]
  ring

theorem coeff_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {L : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 L) (k : ℤ) :
    coeff (fun t => ∑ i ∈ s, f i t) L k = ∑ i ∈ s, coeff (f i) L k := by
  unfold coeff
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum
    fun i hi => integrand_integrable (hf i hi) k]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast
  rw [Finset.sum_mul]

/-! ### Bessel's inequality -/

/-- Bessel's inequality on `[0, L]`: for a real function square integrable on `(0, L]`, the
squared magnitudes of finitely many coefficients sum to at most `(1/L) ∫₀ᴸ φ²`. -/
theorem sum_norm_coeff_sq_le {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hφ : MemLp φ 2 (volume.restrict (Ioc 0 L))) (s : Finset ℤ) :
    ∑ k ∈ s, ‖coeff φ L k‖ ^ 2 ≤ (∫ t in (0 : ℝ)..L, φ t ^ 2) / L := by
  have h := sum_le_hasSum s (fun i _ => sq_nonneg _)
    (hasSum_sq_fourierCoeffOn hL (hφ.ofReal (K := ℂ)))
  calc ∑ k ∈ s, ‖coeff φ L k‖ ^ 2
      = ∑ k ∈ s, ‖fourierCoeffOn hL (fun t => ((φ t : ℝ) : ℂ)) k‖ ^ 2 := by
        simp only [coeff_eq_fourierCoeffOn hL]
    _ ≤ _ := h
    _ = (∫ t in (0 : ℝ)..L, φ t ^ 2) / L := by
        rw [sub_zero, smul_eq_mul, div_eq_inv_mul]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [RCLike.norm_ofReal, sq_abs]

/-- Bessel's inequality for a function integrable on `[0, L]` and bounded there by `D`. -/
theorem sum_norm_coeff_sq_le_sq {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hφ : IntervalIntegrable φ volume 0 L) {D : ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) L, |φ t| ≤ D)
    (s : Finset ℤ) :
    ∑ k ∈ s, ‖coeff φ L k‖ ^ 2 ≤ D ^ 2 := by
  have hm : AEStronglyMeasurable φ (volume.restrict (Ioc 0 L)) := hφ.1.aestronglyMeasurable
  have hb : ∀ᵐ t ∂(volume.restrict (Ioc 0 L)), ‖φ t‖ ≤ D :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      rw [Real.norm_eq_abs]
      exact hD t (Ioc_subset_Icc_self ht)
  have hL2 : MemLp φ 2 (volume.restrict (Ioc 0 L)) := MemLp.of_bound hm D hb
  have hsq : IntervalIntegrable (fun t => φ t ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr hL2.integrable_sq
  refine (sum_norm_coeff_sq_le hL hL2 s).trans ?_
  rw [div_le_iff₀ hL]
  calc ∫ t in (0 : ℝ)..L, φ t ^ 2 ≤ ∫ _ in (0 : ℝ)..L, D ^ 2 :=
        intervalIntegral.integral_mono_on hL.le hsq intervalIntegrable_const fun t ht => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD t ht) 2
    _ = D ^ 2 * L := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-! ### The spectral sum -/

theorem norm_exp_phase (L : ℝ) (k : ℤ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * k * x / L)‖ = 1 := by
  have e : (2 * Real.pi * Complex.I * k * x / L : ℂ) = ((2 * Real.pi * k * x / L : ℝ) : ℂ) *
      Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- The modes `|k| ≤ K` enumerate the indices `m < 2K + 1` by `m = k + K`. -/
theorem sum_Icc_eq_sum_range (K : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, g (k + K).toNat = ∑ m ∈ Finset.range (2 * K + 1), g m := by
  refine Finset.sum_nbij' (fun k => (k + K).toNat) (fun m => (m : ℤ) - K) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_Icc, Finset.mem_range]
  · intro k hk
    omega
  · intro m hm
    omega
  · intro k hk
    omega
  · intro m _
    omega
  · intro k _
    trivial

/-- The real part of a spectral sum of the coefficients of a function bounded by `D` on `[0, L]` is
at most `H D` at every real `x` when the multipliers have `ℓ²` norm at most `H`. -/
theorem spectral_re_le {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hφ : IntervalIntegrable φ volume 0 L)
    {D : ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) L, |φ t| ≤ D) (K : ℕ) (β : ℕ → ℂ) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∑ m ∈ Finset.range (2 * K + 1), ‖β m‖ ^ 2 ≤ H ^ 2) (x : ℝ) :
    |(spectralSum L K (fun k => β (k + K).toNat) (coeff φ L) 0 x).re| ≤ H * D := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 ⟨le_rfl, hL.le⟩)
  set S := Finset.Icc (-(K : ℤ)) K
  have h1 : ‖spectralSum L K (fun k => β (k + K).toNat) (coeff φ L) 0 x‖ ≤
      ∑ k ∈ S, ‖β (k + K).toNat‖ * ‖coeff φ L k‖ := by
    unfold spectralSum
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [pow_zero, mul_one, norm_mul, norm_mul, norm_exp_phase, mul_one]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt S (fun k => ‖β (k + K).toNat‖) (fun k => ‖coeff φ L k‖)
  have hβ : √(∑ k ∈ S, ‖β (k + K).toNat‖ ^ 2) ≤ H := by
    rw [sum_Icc_eq_sum_range K (fun m => ‖β m‖ ^ 2)]
    exact Real.sqrt_le_iff.mpr ⟨hH0, hH⟩
  have hc : √(∑ k ∈ S, ‖coeff φ L k‖ ^ 2) ≤ D :=
    Real.sqrt_le_iff.mpr ⟨hD0, sum_norm_coeff_sq_le_sq hL hφ hD S⟩
  calc |(spectralSum L K (fun k => β (k + K).toNat) (coeff φ L) 0 x).re|
      ≤ ‖spectralSum L K (fun k => β (k + K).toNat) (coeff φ L) 0 x‖ := Complex.abs_re_le_norm _
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ H * D := mul_le_mul hβ hc (Real.sqrt_nonneg _) hH0

end LearnedPerturbation
