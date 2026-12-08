module

public import Library.Numerics.Fourier.Bridge.Tight

@[expose] public section

/-!
A known function.  `wave s = cos 2πs` belongs to `Admissible 1 40`: it is periodic on `[0, 1]` with
its derivative, and `|wave''| = 4π² |cos 2πs| ≤ 4π² < 40`.  Its samples at the four nodes `j/4`
are 1, 0, -1, and 0, which the floats of `samples4` hold exactly, so `SamplesNear` holds with
`η = 0`.  The input is of moderate magnitude, so `fftCoeffs_accepts` gives status 0, and
`fftCoeffs_sound` gives the containment of `ẑ_(-1)`, `ẑ_0`, and `ẑ_1` in the three entries.
-/

namespace Library.Numerics.Fourier.Bridge.Example

open Library.Numerics.Fourier.Bridge
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval (Contains)
open Complex (I)

set_option exponentiation.threshold 4096

/-- The function `cos 2πs`, with complex values. -/
noncomputable def wave (s : ℝ) : ℂ := (Real.cos (2 * Real.pi * s) : ℂ)

theorem wave_admissible : Admissible 1 40 wave := by
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).cos
  have d2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -Real.sin (2 * Real.pi * s) * (2 * Real.pi))
      (-(Real.cos (2 * Real.pi * s) * (2 * Real.pi)) * (2 * Real.pi)) s := fun s => by
    have := (((hasDerivAt_id s).const_mul (2 * Real.pi)).sin.neg).mul_const (2 * Real.pi)
    simpa using this
  refine ⟨fun s => ((-Real.sin (2 * Real.pi * s) * (2 * Real.pi) : ℝ) : ℂ),
    fun s => ((-(Real.cos (2 * Real.pi * s) * (2 * Real.pi)) * (2 * Real.pi) : ℝ) : ℂ),
    fun s => (d1 s).ofReal_comp, fun s => (d2 s).ofReal_comp, ?_, ?_, ?_, ?_⟩
  · exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
  · simp [wave]
  · simp
  · intro s _
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hc := Real.abs_cos_le_one (2 * Real.pi * s)
    have hp := Real.pi_lt_d2
    have hp0 := Real.pi_pos
    have e : |-(Real.cos (2 * Real.pi * s) * (2 * Real.pi)) * (2 * Real.pi)| =
        |Real.cos (2 * Real.pi * s)| * (4 * Real.pi ^ 2) := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      ring
    rw [e]
    have : 4 * Real.pi ^ 2 ≤ 40 := by nlinarith
    nlinarith [abs_nonneg (Real.cos (2 * Real.pi * s))]

/-- The samples of `wave` at the nodes `j/4`. -/
def samples4 : Array Float := #[1.0, 0.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0]

theorem one_value : Finite (1.0 : Float).toBits ∧ value (1.0 : Float).toBits = 1 := by
  have hb : (1.0 : Float).toBits = 0x3FF0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FF0000000000000 = 2 ^ 1074 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hb, hs]
  push_cast
  norm_num

theorem negOne_value : Finite (-1.0 : Float).toBits ∧ value (-1.0 : Float).toBits = -1 := by
  have hb : (-1.0 : Float).toBits = 0xBFF0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0xBFF0000000000000 = -2 ^ 1074 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hb, hs]
  push_cast
  norm_num

theorem forty_value : Finite (40.0 : Float).toBits ∧ value (40.0 : Float).toBits = 40 := by
  have hb : (40.0 : Float).toBits = 0x4044000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4044000000000000 = 40 * 2 ^ 1074 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hb, hs]
  push_cast
  norm_num

theorem samples4_values : value samples4[0]!.toBits = 1 ∧ value samples4[1]!.toBits = 0 ∧
    value samples4[2]!.toBits = 0 ∧ value samples4[3]!.toBits = 0 ∧
    value samples4[4]!.toBits = -1 ∧ value samples4[5]!.toBits = 0 ∧
    value samples4[6]!.toBits = 0 ∧ value samples4[7]!.toBits = 0 := by
  have z := Library.Numerics.Interval.zero_lit_value.2
  have h0 : samples4[0]! = 1.0 := rfl
  have h1 : samples4[1]! = 0.0 := rfl
  have h2 : samples4[2]! = 0.0 := rfl
  have h3 : samples4[3]! = 0.0 := rfl
  have h4 : samples4[4]! = -1.0 := rfl
  have h5 : samples4[5]! = 0.0 := rfl
  have h6 : samples4[6]! = 0.0 := rfl
  have h7 : samples4[7]! = 0.0 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, one_value.2, negOne_value.2, z]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem samples4_near : SamplesNear samples4 1.0 0.0 wave := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := samples4_values
  have hsz : samples4.size / 2 = 4 := rfl
  intro j hj
  rw [hsz] at hj ⊢
  rw [one_value.2, Library.Numerics.Interval.zero_lit_value.2, norm_le_zero_iff, sub_eq_zero]
  interval_cases j
  · simp [sample, wave, v0, v1, Complex.ext_iff]
  · have : 2 * Real.pi * ((1 : ℕ) * 1 / ((4 : ℕ) : ℝ)) = Real.pi / 2 := by push_cast; ring
    simp only [sample, wave, this, Real.cos_pi_div_two, Complex.ofReal_zero]
    simp [v2, v3, Complex.ext_iff]
  · have : 2 * Real.pi * ((2 : ℕ) * 1 / ((4 : ℕ) : ℝ)) = Real.pi := by push_cast; ring
    simp only [sample, wave, this, Real.cos_pi]
    simp [v4, v5, Complex.ext_iff]
  · have : 2 * Real.pi * ((3 : ℕ) * 1 / ((4 : ℕ) : ℝ)) = Real.pi / 2 + Real.pi := by
      push_cast; ring
    simp only [sample, wave, this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero,
      Complex.ofReal_zero]
    simp [v6, v7, Complex.ext_iff]

theorem samples4_moderate : ModerateBridge samples4 1.0 1 40.0 0.0 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := samples4_values
  have hsz : samples4.size = 8 := rfl
  have hf : ∀ v ∈ samples4, Finite v.toBits := by
    unfold CodeLib.IEEE64.Finite; decide +kernel
  have hmass : ∑ i ∈ Finset.range samples4.size, |value samples4[i]!.toBits| = 2 := by
    rw [hsz]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
    norm_num
  refine ⟨⟨⟨2, rfl⟩, hf, one_value.1, by rw [one_value.2]; norm_num, forty_value.1,
    by rw [forty_value.2]; norm_num, Library.Numerics.Interval.zero_lit_value.1,
    by rw [Library.Numerics.Interval.zero_lit_value.2], by decide⟩, by rw [hmass]; norm_num,
    by rw [one_value.2]; norm_num, by rw [forty_value.2]; norm_num,
    by rw [Library.Numerics.Interval.zero_lit_value.2]; norm_num⟩

/-- The bridge accepts the samples of `wave`, and its three entries contain the real and imaginary
parts of `ẑ_(-1)`, `ẑ_0`, and `ẑ_1`. -/
theorem wave_coeffs :
    (fftCoeffs samples4 1.0 1 40.0 0.0).status = 0 ∧ ∀ j < 3,
      Contains ⟨0, (fftCoeffs samples4 1.0 1 40.0 0.0).relo[j]!,
        (fftCoeffs samples4 1.0 1 40.0 0.0).rehi[j]!⟩ (coeffC 1 wave ((j : ℤ) - 1)).re ∧
      Contains ⟨0, (fftCoeffs samples4 1.0 1 40.0 0.0).imlo[j]!,
        (fftCoeffs samples4 1.0 1 40.0 0.0).imhi[j]!⟩ (coeffC 1 wave ((j : ℤ) - 1)).im := by
  obtain ⟨hsound, hacc⟩ := fftCoeffs_spec samples4 1.0 1 40.0 0.0 (by decide)
  have h0 := (hacc samples4_moderate).1
  refine ⟨h0, fun j hj => ?_⟩
  have hadm : Admissible (value (1.0 : Float).toBits) (value (40.0 : Float).toBits) wave := by
    rw [one_value.2, forty_value.2]; exact wave_admissible
  have := (hsound.2.2.2 h0).2.2.2.2.2.2 wave hadm samples4_near j hj
  rwa [one_value.2] at this

end Library.Numerics.Fourier.Bridge.Example
