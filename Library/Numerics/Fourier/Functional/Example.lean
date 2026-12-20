module

public import Library.Numerics.Fourier.Functional.Master
public import Library.Numerics.Fourier.Functional.Direct

@[expose] public section

/-!
Two cases that the kernel evaluates, in which the composed coefficients vanish and the quantity is
the same for every function, while the ordinary interval evaluation of the composition is wide.

`modeInput` has `[zlo, zhi] = [-1000, 1000]`, the layer `F = z - 2 ∫ cos 2π(t - s) z(s) ds`, which
removes the first Fourier mode, and the functional `0.75 ∫ cos 2π(t - x) F + 0.5 ∫ sin 2π(t - x) F`,
a projection with zero average and a nonzero sine term.  `mode_exact` states that the quantity is 0
for every integrable `z` and every `x`.  The export returns an interval within `±2^-31`
(`mode_check`, `mode_narrow`, `mode_enclosure`), the direct evaluation one at least 7,400 wide
(`mode_direct_check`, `mode_direct_wide`), and `mode_independent_wide` states that every enclosure
that first encloses the range of the layer and then bounds the functional over all continuous
functions in that range is at least 650 wide.

`mixInput` has nonzero `b = 3`, `r = 1/2`, `a = c = 1`, `D = 1/4`, `p = 1`, `q₀ = -1`, and
`q₁ = -2`, with `w = q₂ = 0`, so the terms in `p w`, `w q₀`, and `c q₂` and the center's offset
still vanish; the universal theorems and the exact check's inputs cover them.  The quantity is `1/4`
for every function (`mix_exact`); the export's interval lies within `1/4 ± 2^-31` (`mix_narrow`),
and the direct evaluation's is at least 18,000 wide (`mix_direct_wide`).

`generic_check` gives the export's words on an input whose every coefficient is nonzero and whose
ideal radius is positive, and `overflow_status`, `nan_status`, and `reversed_status` evaluate the
statuses 1 and 3.
-/

namespace Library.Numerics.Fourier.Functional.Example

open Library.Numerics.Fourier.Functional Library.Numerics.Interval
open CodeLib.IEEE64 (value Finite)
open MeasureTheory Set Real

set_option exponentiation.threshold 4096

/-- `zlo zhi b w r a c d p q0 q1 q2`. -/
def modeInput : Input := ⟨-1000.0, 1000.0, 0.0, 1.0, 0.0, -2.0, 0.0, 0.0, 0.0, 0.0, 0.75, 0.5⟩

/-- `zlo zhi b w r a c d p q0 q1 q2`. -/
def mixInput : Input := ⟨-1000.0, 1000.0, 3.0, 0.0, 0.5, 1.0, 1.0, 0.25, 1.0, -1.0, -2.0, 0.0⟩

theorem val_of_bits {f : Float} {w : UInt64} (h : f.toBits = w) :
    val f = (Wasm.IEEE64.scaledValue w : ℝ) / 2 ^ 1074 := by
  simp only [val, value, h]

theorem val_eq {f : Float} {n : ℤ} {y : ℝ} (hs : Wasm.IEEE64.scaledValue f.toBits = n)
    (hy : y = (n : ℝ) / 2 ^ 1074) : val f = y := by
  rw [val, value, hs, hy]

theorem lower_of_bits {f : Float} {w : UInt64} {n : ℤ} {y : ℝ} (h : f.toBits = w)
    (hs : n ≤ Wasm.IEEE64.scaledValue w) (hy : y = (n : ℝ) / 2 ^ 1074) : y ≤ val f := by
  rw [val_of_bits h, hy]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)

theorem upper_of_bits {f : Float} {w : UInt64} {n : ℤ} {y : ℝ} (h : f.toBits = w)
    (hs : Wasm.IEEE64.scaledValue w ≤ n) (hy : y = (n : ℝ) / 2 ^ 1074) : val f ≤ y := by
  rw [val_of_bits h, hy]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by positivity)

/-! ### The first case -/

theorem mode_check : (layerFunctional modeInput).status = 0 ∧
    (layerFunctional modeInput).lo.toBits = 13650854673257594886 ∧
    (layerFunctional modeInput).hi.toBits = 4427482636402819078 := by
  decide +kernel

theorem mode_direct_check : (directBound modeInput).status = 0 ∧
    (directBound modeInput).lo.toBits = 13883836789136818186 ∧
    (directBound modeInput).hi.toBits = 4660464752282042378 := by
  decide +kernel

theorem mode_narrow : -(1 / 2 ^ 31 : ℝ) ≤ val (layerFunctional modeInput).lo ∧
    val (layerFunctional modeInput).hi ≤ 1 / 2 ^ 31 := by
  obtain ⟨-, hl, hh⟩ := mode_check
  exact ⟨lower_of_bits hl (n := -(2 ^ 1043)) (by decide +kernel) (by norm_num),
    upper_of_bits hh (n := 2 ^ 1043) (by decide +kernel) (by norm_num)⟩

theorem mode_direct_wide : 7400 ≤ val (directBound modeInput).hi - val (directBound modeInput).lo := by
  obtain ⟨-, hl, hh⟩ := mode_direct_check
  have l := upper_of_bits hl (n := -(3700 * 2 ^ 1074)) (y := -3700) (by decide +kernel)
    (by norm_num)
  have u := lower_of_bits hh (n := 3700 * 2 ^ 1074) (y := 3700) (by decide +kernel) (by norm_num)
  linarith

/-- The direct result is a valid enclosure. -/
theorem mode_direct_valid : EnclosesAll modeInput (directBound modeInput) :=
  (directBound_sound mode_direct_check.1).2

theorem modeInput_vals : val modeInput.zlo = -1000 ∧ val modeInput.zhi = 1000 ∧
    val modeInput.b = 0 ∧ val modeInput.w = 1 ∧ val modeInput.r = 0 ∧ val modeInput.a = -2 ∧
    val modeInput.c = 0 ∧ val modeInput.d = 0 ∧ val modeInput.p = 0 ∧ val modeInput.q0 = 0 ∧
    val modeInput.q1 = 3 / 4 ∧ val modeInput.q2 = 1 / 2 := by
  exact ⟨val_eq (n := -1000 * 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 1000 * 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num),
    val_eq (n := 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num),
    val_eq (n := -2 * 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num),
    val_eq (n := 3 * 2 ^ 1072) (by decide +kernel) (by norm_num),
    val_eq (n := 2 ^ 1073) (by decide +kernel) (by norm_num)⟩

/-- The quantity of the first case, over the reals. -/
theorem mode_G (z : ℝ → ℝ) (t : ℝ) :
    modeInput.G z t = functional ⟨0, 0, 0, 3 / 4, 1 / 2⟩ (layer 0 1 0 (-2) 0 z) t := by
  obtain ⟨-, -, hb, hw, hr, ha, hc, hd, hp, hq0, hq1, hq2⟩ := modeInput_vals
  simp only [Input.G, Input.coeffs, Input.layerOf, hb, hw, hr, ha, hc, hd, hp, hq0, hq1, hq2]

/-- **The quantity is 0** for every integrable `z` and every `x`. -/
theorem mode_exact {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1) (t : ℝ) :
    modeInput.G z t = 0 := by
  rw [mode_G, functional_layer hz]
  unfold functional kernel
  simp only [compose]
  norm_num

/-- **The proposed result.**  For every admissible `z` and every point of `[0, 1]`, the export's
interval, which lies within `±2^-31`, contains the quantity. -/
theorem mode_enclosure : ∀ z, modeInput.Admissible z → ∀ t ∈ Icc (0 : ℝ) 1,
    -(1 / 2 ^ 31 : ℝ) ≤ val (layerFunctional modeInput).lo ∧
      val (layerFunctional modeInput).lo ≤ modeInput.G z t ∧
      modeInput.G z t ≤ val (layerFunctional modeInput).hi ∧
      val (layerFunctional modeInput).hi ≤ 1 / 2 ^ 31 := by
  intro z hz t ht
  obtain ⟨-, -, -, -, h5⟩ := layerFunctional_sound modeInput
  obtain ⟨-, -, -, -, -, hall⟩ := h5 mode_check.1
  obtain ⟨l, u⟩ := hall z hz t ht
  exact ⟨mode_narrow.1, l, u, mode_narrow.2⟩

/-- **Every independent enclosure is wide.**  For the layer and functional of the first case, every
interval `[Lo, Hi]` that bounds the functional of every continuous function with values in an
interval `[Flo, Fhi]`, itself containing every value of the layer of every continuous `z` between
-1000 and 1000, is at least 650 wide. -/
theorem mode_independent_wide (Flo Fhi Lo Hi : ℝ)
    (hF : ∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, -1000 ≤ z s ∧ z s ≤ 1000) →
      ∀ t ∈ Icc (0 : ℝ) 1, Flo ≤ layer 0 1 0 (-2) 0 z t ∧ layer 0 1 0 (-2) 0 z t ≤ Fhi)
    (hG : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Flo ≤ g t ∧ g t ≤ Fhi) →
      ∀ x ∈ Icc (0 : ℝ) 1, Lo ≤ functional ⟨0, 0, 0, 3 / 4, 1 / 2⟩ g x ∧
        functional ⟨0, 0, 0, 3 / 4, 1 / 2⟩ g x ≤ Hi) :
    650 ≤ Hi - Lo := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have const : ∀ k : ℝ, layer 0 1 0 (-2) 0 (fun _ => k) 0 = k := by
    intro k
    rw [layer_eq intervalIntegrable_const]
    have h1 : ∫ s in (0 : ℝ)..1, cos (2 * π * s) * k = 0 := by
      rw [intervalIntegral.integral_mul_const, integral_cos_period, zero_mul]
    have h2 : ∫ s in (0 : ℝ)..1, sin (2 * π * s) * k = 0 := by
      rw [intervalIntegral.integral_mul_const, integral_sin_period, zero_mul]
    rw [h1, h2]
    ring
  have lo := (hF (fun _ => -1000) continuousOn_const (fun _ _ => by norm_num) 0 h01).1
  have hi := (hF (fun _ => 1000) continuousOn_const (fun _ _ => by norm_num) 0 h01).2
  rw [const] at lo hi
  have value : ∀ σ : ℝ, functional ⟨0, 0, 0, 3 / 4, 1 / 2⟩
      (fun t => σ * (600 * cos (2 * π * t) + 400 * sin (2 * π * t))) 0 = 325 * σ := by
    intro σ
    unfold functional
    have e : ∀ t, kernel 0 (3 / 4) (1 / 2) (t - 0) *
        (σ * (600 * cos (2 * π * t) + 400 * sin (2 * π * t))) =
        (0 + 3 / 4 * cos (2 * π * t) + 1 / 2 * sin (2 * π * t)) *
          (0 + 0 * (fun _ => (0 : ℝ)) t + σ * 600 * cos (2 * π * t) +
            σ * 400 * sin (2 * π * t)) := by
      intro t; unfold kernel; simp only [sub_zero]; ring
    simp_rw [e]
    rw [integral_trig intervalIntegrable_const]
    ring
  have bound : ∀ σ : ℝ, |σ| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      Flo ≤ σ * (600 * cos (2 * π * t) + 400 * sin (2 * π * t)) ∧
        σ * (600 * cos (2 * π * t) + 400 * sin (2 * π * t)) ≤ Fhi := by
    intro σ hσ t _
    have c1 := abs_cos_le_one (2 * π * t)
    have s1 := abs_sin_le_one (2 * π * t)
    have m : |σ * (600 * cos (2 * π * t) + 400 * sin (2 * π * t))| ≤ 1000 := by
      rw [abs_mul]
      have : |600 * cos (2 * π * t) + 400 * sin (2 * π * t)| ≤ 1000 := by
        have := abs_add_le (600 * cos (2 * π * t)) (400 * sin (2 * π * t))
        rw [abs_mul, abs_mul] at this
        norm_num at this
        linarith
      nlinarith [abs_nonneg σ, abs_nonneg (600 * cos (2 * π * t) + 400 * sin (2 * π * t))]
    have := abs_le.mp m
    constructor <;> linarith
  have cont : ∀ σ : ℝ, ContinuousOn
      (fun t : ℝ => σ * (600 * cos (2 * π * t) + 400 * sin (2 * π * t))) (Icc 0 1) :=
    fun σ => (by fun_prop : Continuous _).continuousOn
  have up := (hG _ (cont 1) (bound 1 (by norm_num)) 0 h01).2
  have dn := (hG _ (cont (-1)) (bound (-1) (by norm_num)) 0 h01).1
  rw [value] at up dn
  linarith

/-- The first case for the compiled export. -/
theorem layerFunctional_mode : Verified.Master compiled.module compiled.tables "layerFunctional"
    (fun _ => 0) (· = modeInput)
    (fun _ (R : Interval) => R.status = 0 ∧ R.lo.toBits = 13650854673257594886 ∧
      R.hi.toBits = 4427482636402819078) :=
  .of_trapFree (.ofA compiled.layerFunctional.trapFree) nofun layerFunctional_export
    (fun _ _ _ _ _ => trivial) (fun x _ _ _ _ h => by rwa [layerFunctional_bound] at h)
    fun _ _ _ x _ hx => by subst hx; exact mode_check

/-! ### The second case -/

theorem mix_check : (layerFunctional mixInput).status = 0 ∧
    (layerFunctional mixInput).lo.toBits = 4598175219545202414 ∧
    (layerFunctional mixInput).hi.toBits = 4598175219545313418 := by
  decide +kernel

theorem mix_direct_check : (directBound mixInput).status = 0 ∧
    (directBound mixInput).lo.toBits = 13890095071883165703 ∧
    (directBound mixInput).hi.toBits = 4666723309906296839 := by
  decide +kernel

theorem mix_narrow : 1 / 4 - 1 / 2 ^ 31 ≤ val (layerFunctional mixInput).lo ∧
    val (layerFunctional mixInput).hi ≤ 1 / 4 + 1 / 2 ^ 31 := by
  obtain ⟨-, hl, hh⟩ := mix_check
  exact ⟨lower_of_bits hl (n := 2 ^ 1072 - 2 ^ 1043) (by decide +kernel) (by norm_num),
    upper_of_bits hh (n := 2 ^ 1072 + 2 ^ 1043) (by decide +kernel) (by norm_num)⟩

theorem mix_direct_wide : 18000 ≤ val (directBound mixInput).hi - val (directBound mixInput).lo := by
  obtain ⟨-, hl, hh⟩ := mix_direct_check
  have l := upper_of_bits hl (n := -(9000 * 2 ^ 1074)) (y := -9000) (by decide +kernel)
    (by norm_num)
  have u := lower_of_bits hh (n := 9000 * 2 ^ 1074) (y := 9000) (by decide +kernel) (by norm_num)
  linarith

theorem mix_direct_valid : EnclosesAll mixInput (directBound mixInput) :=
  (directBound_sound mix_direct_check.1).2

theorem mixInput_vals : val mixInput.zlo = -1000 ∧ val mixInput.zhi = 1000 ∧
    val mixInput.b = 3 ∧ val mixInput.w = 0 ∧ val mixInput.r = 1 / 2 ∧ val mixInput.a = 1 ∧
    val mixInput.c = 1 ∧ val mixInput.d = 1 / 4 ∧ val mixInput.p = 1 ∧ val mixInput.q0 = -1 ∧
    val mixInput.q1 = -2 ∧ val mixInput.q2 = 0 := by
  exact ⟨val_eq (n := -1000 * 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 1000 * 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 3 * 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num),
    val_eq (n := 2 ^ 1073) (by decide +kernel) (by norm_num),
    val_eq (n := 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 2 ^ 1072) (by decide +kernel) (by norm_num),
    val_eq (n := 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := -(2 ^ 1074)) (by decide +kernel) (by norm_num),
    val_eq (n := -2 * 2 ^ 1074) (by decide +kernel) (by norm_num),
    val_eq (n := 0) (by decide +kernel) (by norm_num)⟩

/-- **The quantity is 1/4** for every integrable `z` and every `x`. -/
theorem mix_exact {z : ℝ → ℝ} (hz : IntervalIntegrable z volume 0 1) (t : ℝ) :
    mixInput.G z t = 1 / 4 := by
  obtain ⟨-, -, hb, hw, hr, ha, hc, hd, hp, hq0, hq1, hq2⟩ := mixInput_vals
  simp only [Input.G, Input.coeffs, Input.layerOf, hb, hw, hr, ha, hc, hd, hp, hq0, hq1, hq2]
  rw [functional_layer hz]
  unfold functional kernel
  simp only [compose]
  norm_num

/-! ### Statuses and a positive radius -/

/-- An input with every word nonzero. -/
def genericInput : Input := ⟨-1.5, 2.25, 0.5, 1.25, -0.75, 0.3, -0.6, 0.1, 0.7, 0.2, -0.4, 0.9⟩

theorem generic_check : (layerFunctional genericInput).status = 0 ∧
    (layerFunctional genericInput).lo.toBits = 13841595311616268708 ∧
    (layerFunctional genericInput).hi.toBits = 4619841755877579172 := by
  decide +kernel

/-- Products past the largest finite value: a valid input with status 1. -/
theorem overflow_status : (layerFunctional ⟨-1e300, 1e300, 1e300, 1e300, 1e300, 1e300, 1e300,
    1e300, 1e300, 1e300, 1e300, 1e300⟩).status = 1 := by
  decide +kernel

/-- A NaN word: status 3. -/
theorem nan_status : (layerFunctional { genericInput with q1 := 0.0 / 0.0 }).status = 3 := by
  decide +kernel

/-- Reversed ends: status 3. -/
theorem reversed_status : (layerFunctional { genericInput with zlo := 2.25, zhi := -1.5 }).status =
    3 := by
  decide +kernel

#print axioms mode_check
#print axioms mode_direct_check
#print axioms mode_narrow
#print axioms mode_direct_wide
#print axioms mode_exact
#print axioms mode_enclosure
#print axioms mode_independent_wide
#print axioms layerFunctional_mode
#print axioms mix_check
#print axioms mix_narrow
#print axioms mix_direct_wide
#print axioms mix_exact
#print axioms generic_check
#print axioms overflow_status
#print axioms nan_status
#print axioms reversed_status

end Library.Numerics.Fourier.Functional.Example
