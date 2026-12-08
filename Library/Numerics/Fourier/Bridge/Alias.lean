module

public import Library.Numerics.Fourier.Bridge.Coeff
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace Library.Numerics.Fourier.Bridge

open Complex (I)
open Set

theorem coeffC_eq (L : ℝ) (hL : 0 < L) (z : ℝ → ℂ) (k : ℤ) :
    coeffC L z k = fourierCoeffOn hL z k :=
  (Library.Numerics.Fourier.Spectral.zhat_eq L hL z k).symm

/-- A coefficient on `[0, L]` of a function bounded by `M` on `[0, L]` is bounded by `M`. -/
theorem fourierCoeffOn_norm_le {L : ℝ} (hL : 0 < L) {g : ℝ → ℂ} {M : ℝ}
    (hg : ∀ s ∈ Icc 0 L, ‖g s‖ ≤ M) (n : ℤ) : ‖fourierCoeffOn hL g n‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral g n hL, norm_smul]
  set J := ∫ x in (0 : ℝ)..L, fourier (-n) (x : AddCircle (L - 0)) • g x with hJ
  have h : ‖J‖ ≤ M * |L - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hL.le] at hx
    have h1 : ‖(fourier (-n) (x : AddCircle (L - 0)) : ℂ)‖ = 1 := by
      simp only [fourier_coe_apply, Complex.norm_exp]
      have : (2 * (Real.pi : ℂ) * I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((L - 0 : ℝ) : ℂ)).re = 0 := by
        simp [Complex.div_re]
      rw [this, Real.exp_zero]
    rw [norm_smul, h1, one_mul]
    exact hg x ⟨hx.1.le, hx.2⟩
  rw [sub_zero, abs_of_pos hL] at h
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / L * ‖J‖ ≤ 1 / L * (M * L) := by gcongr
    _ = M := by field_simp

/-- **Coefficient decay.**  For an admissible function and `n ≠ 0`, two integrations by parts give
`ẑ_n = -(L/(2πn))² ẑ''_n`, so `‖ẑ_n‖ ≤ L² M₂ / (4 π² n²)`. -/
theorem coeff_decay {L M₂ : ℝ} (hL : 0 < L) {z : ℝ → ℂ} (hz : Admissible L M₂ z) {n : ℤ}
    (hn : n ≠ 0) : ‖fourierCoeffOn hL z n‖ ≤ L ^ 2 * M₂ / (4 * Real.pi ^ 2 * n ^ 2) := by
  obtain ⟨z', z'', h1, h2, hi, p0, p1, hM⟩ := hz
  have c' : Continuous z' := continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  have e1 := fourierCoeffOn_of_hasDerivAt hL hn (fun x _ => h1 x) (c'.intervalIntegrable 0 L)
  have e2 := fourierCoeffOn_of_hasDerivAt hL hn (fun x _ => h2 x) hi
  rw [p0, sub_self, mul_zero, zero_sub] at e1
  rw [p1, sub_self, mul_zero, zero_sub] at e2
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have key : fourierCoeffOn hL z n =
      ((-(L ^ 2 / (4 * Real.pi ^ 2 * n ^ 2)) : ℝ) : ℂ) * fourierCoeffOn hL z'' n := by
    rw [e1, e2]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hM'' := fourierCoeffOn_norm_le hL hM n
  rw [key, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity)]
  have hq : 0 ≤ L ^ 2 / (4 * Real.pi ^ 2 * n ^ 2) := by positivity
  calc L ^ 2 / (4 * Real.pi ^ 2 * n ^ 2) * ‖fourierCoeffOn hL z'' n‖
      ≤ L ^ 2 / (4 * Real.pi ^ 2 * n ^ 2) * M₂ := by gcongr
    _ = L ^ 2 * M₂ / (4 * Real.pi ^ 2 * n ^ 2) := by ring

theorem coeffOn_congr {a b b' : ℝ} (e : b = b') (h : a < b) (h' : a < b') (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn h f n = fourierCoeffOn h' f n := by
  subst e; rfl

theorem Admissible.continuous {L M₂ : ℝ} {z : ℝ → ℂ} (hz : Admissible L M₂ z) : Continuous z := by
  obtain ⟨z', -, h1, -⟩ := hz
  exact continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt

theorem Admissible.nonneg {L M₂ : ℝ} (hL : 0 ≤ L) {z : ℝ → ℂ} (hz : Admissible L M₂ z) :
    0 ≤ M₂ := by
  obtain ⟨-, z'', -, -, -, -, -, hM⟩ := hz
  exact (norm_nonneg _).trans (hM 0 ⟨le_rfl, hL⟩)

/-- The sum of the `N`-th roots of unity `e^(2πi d j/N)`, `j < N`, divided by `N`: 1 when `N`
divides `d`, and 0 otherwise. -/
theorem rootSum (N : ℕ) (hN : 0 < N) (d : ℤ) :
    (1 / N : ℂ) * ∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * I * d * j / N) =
      if (N : ℤ) ∣ d then 1 else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ω := Complex.exp (2 * Real.pi * I * d / N) with hω
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * I * d * j / N) = ω ^ j := by
    intro j
    rw [hω, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hpow]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have h1 : ω = 1 := by
      rw [hω, Complex.exp_eq_one_iff]
      exact ⟨q, by rw [hq]; push_cast; field_simp⟩
    simp [h1, hN']
  · have h1 : ω ≠ 1 := by
      intro h
      rw [hω, Complex.exp_eq_one_iff] at h
      obtain ⟨q, hq⟩ := h
      apply hd
      refine ⟨q, ?_⟩
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (d : ℂ) = N * q := by
        have := hq
        field_simp at this
        linear_combination this
      exact_mod_cast this
    have hN1 : ω ^ N = 1 := by
      rw [hω, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨d, by field_simp⟩
    rw [geom_sum_eq h1, hN1, sub_self, zero_div, mul_zero]

/-- The lift of a continuous `z` with `z(0) = z(L)` to the circle of length `L`. -/
noncomputable def lift (L : ℝ) [Fact (0 < L)] (z : ℝ → ℂ) (hc : Continuous z) (hp : z 0 = z L) :
    C(AddCircle L, ℂ) :=
  ⟨AddCircle.liftIco L 0 z, AddCircle.liftIco_zero_continuous hp hc.continuousOn⟩

theorem lift_coeff (L : ℝ) (hL : 0 < L) [Fact (0 < L)] (z : ℝ → ℂ) (hc : Continuous z)
    (hp : z 0 = z L) (n : ℤ) : fourierCoeff (lift L z hc hp) n = fourierCoeffOn hL z n := by
  have := fourierCoeff_liftIco_eq (T := L) (a := 0) z n
  rw [coeffOn_congr (zero_add L) _ hL] at this
  exact this

/-- **Aliasing.**  For an admissible `z` and `N ≥ 1`, the transform of the samples `z(jL/N)` divided
by `N` is the sum of the coefficients `ẑ_(k + N m)` over all integers `m`. -/
theorem sampledCoeff_hasSum {L M₂ : ℝ} (hL : 0 < L) {z : ℝ → ℂ} (hz : Admissible L M₂ z) {N : ℕ}
    (hN : 0 < N) (k : ℤ) :
    HasSum (fun m : ℤ => fourierCoeffOn hL z (k + N * m)) (sampledCoeff L N z k) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hc := hz.continuous
  have hp : z 0 = z L := hz.choose_spec.choose_spec.2.2.2.1
  set F := lift L z hc hp
  have hcoef : ∀ n, fourierCoeff F n = fourierCoeffOn hL z n := lift_coeff L hL z hc hp
  have hM0 := hz.nonneg hL.le
  -- Summability from the decay of the coefficients.
  have hsum : Summable (fourierCoeff F) := by
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left
        (L ^ 2 * M₂ / (4 * Real.pi ^ 2))) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    rw [hcoef]
    refine (coeff_decay hL hz hn).trans (le_of_eq ?_)
    field_simp
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  -- The series at each sample node.
  have hj : ∀ j ∈ Finset.range N, HasSum (fun n : ℤ => fourierCoeffOn hL z n *
      Complex.exp (2 * Real.pi * I * (n - k) * j / N) / N)
      (z (j * L / N) * Complex.exp (-(2 * Real.pi * I * j * k / N)) / N) := by
    intro j hjN
    have hjN' : j < N := Finset.mem_range.mp hjN
    have hmem : (j * L / N : ℝ) ∈ Ico 0 (0 + L) := by
      rw [zero_add]
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hjr : (j : ℝ) < N := by exact_mod_cast hjN'
      constructor
      · positivity
      · rw [div_lt_iff₀ hN0]; nlinarith
    have hs := has_pointwise_sum_fourier_series_of_summable hsum ((j * L / N : ℝ) : AddCircle L)
    have hval : F ((j * L / N : ℝ) : AddCircle L) = z (j * L / N) :=
      AddCircle.liftIco_coe_apply hmem
    rw [hval] at hs
    have hs' := (hs.mul_right (Complex.exp (-(2 * Real.pi * I * j * k / N)))).div_const (N : ℂ)
    refine hs'.congr_fun fun n => ?_
    rw [hcoef, smul_eq_mul, fourier_coe_apply, mul_assoc (fourierCoeffOn hL z n),
      ← Complex.exp_add]
    congr 3
    push_cast
    field_simp
    ring
  have htot := (hasSum_sum hj)
  -- The sum of the roots of unity.
  have hG : ∀ n : ℤ, ∑ j ∈ Finset.range N, fourierCoeffOn hL z n *
      Complex.exp (2 * Real.pi * I * (n - k) * j / N) / N =
      fourierCoeffOn hL z n * (if (N : ℤ) ∣ (n - k) then 1 else 0) := by
    intro n
    rw [← rootSum N hN (n - k), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have hf : HasSum (fun n : ℤ => fourierCoeffOn hL z n * (if (N : ℤ) ∣ (n - k) then 1 else 0))
      (sampledCoeff L N z k) := by
    have e : sampledCoeff L N z k =
        ∑ j ∈ Finset.range N, z (j * L / N) * Complex.exp (-(2 * Real.pi * I * j * k / N)) / N := by
      unfold sampledCoeff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [e]
    exact htot.congr_fun fun n => (hG n).symm
  -- Reindex the modes `k + N m`.
  have hinj : Function.Injective (fun m : ℤ => k + N * m) := by
    intro a b hab
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    exact mul_left_cancel₀ hN0 (add_left_cancel hab)
  have hr := (hinj.hasSum_iff (f := fun n : ℤ =>
      fourierCoeffOn hL z n * (if (N : ℤ) ∣ (n - k) then 1 else 0)) fun n hn => by
    have hd : ¬(N : ℤ) ∣ (n - k) := by
      rintro ⟨q, hq⟩
      exact hn ⟨q, by simp only; omega⟩
    simp [hd]).mpr hf
  refine hr.congr_fun fun m => ?_
  simp

/-- `Σ_{m ∈ ℤ} 1/m² = π²/3`, with Lean's `1/0 = 0` at `m = 0`, from `ζ(2) = π²/6`. -/
theorem hasSum_int_inv_sq : HasSum (fun m : ℤ => (1 : ℝ) / (m : ℝ) ^ 2) (Real.pi ^ 2 / 3) := by
  have h1 := hasSum_zeta_two
  have h2 : HasSum (fun n : ℕ => (1 : ℝ) / (((-(n + 1 : ℤ)) : ℤ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr h1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    refine h.congr_fun fun n => ?_
    push_cast
    ring
  have h := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => (1 : ℝ) / (m : ℝ) ^ 2)
    (by simpa using h1) h2
  convert h using 1
  ring

/-- **The aliasing error.**  For an admissible `z`, `N ≥ 1`, and `2 |k| ≤ N`, the transform of the
samples `z(jL/N)` divided by `N` lies within `L² M₂ / (3 N²)` of the coefficient `ẑ_k`. -/
theorem aliasing_error {L M₂ : ℝ} (hL : 0 < L) {z : ℝ → ℂ} (hz : Admissible L M₂ z) {N : ℕ}
    (hN : 0 < N) {k : ℤ} (hk : 2 * |k| ≤ N) :
    ‖sampledCoeff L N z k - coeffC L z k‖ ≤ L ^ 2 * M₂ / (3 * N ^ 2) := by
  have hs := sampledCoeff_hasSum hL hz hN k
  have hM0 := hz.nonneg hL.le
  have hd := hs.sub (hasSum_ite_eq (0 : ℤ) (fourierCoeffOn hL z k))
  rw [← coeffC_eq L hL z k] at hd
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set C := L ^ 2 * M₂ / (Real.pi ^ 2 * N ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hg := hasSum_int_inv_sq.mul_left C
  refine (hd.norm_le_of_bounded hg fun m => ?_).trans (le_of_eq ?_)
  · by_cases hm : m = 0
    · subst hm
      simp [coeffC_eq L hL z k]
    · simp only [hm, ↓reduceIte, sub_zero]
      have hkr : (2 : ℝ) * |(k : ℝ)| ≤ N := by exact_mod_cast hk
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
      -- |k + N m| ≥ |N m| / 2.
      have hlow : (N : ℝ) * |(m : ℝ)| ≤ 2 * |(k : ℝ) + N * m| := by
        have t := abs_add_le (((k : ℝ) + N * m)) (-(k : ℝ))
        rw [show (k : ℝ) + N * m + -k = N * m by ring, abs_mul, abs_of_pos hN0, abs_neg] at t
        nlinarith
      have hn : (k : ℤ) + N * m ≠ 0 := by
        intro h0
        have : ((k : ℝ) + N * m) = 0 := by exact_mod_cast h0
        rw [this, abs_zero] at hlow
        nlinarith
      have dec := coeff_decay hL hz hn
      push_cast at dec
      refine dec.trans ?_
      have hq : ((N : ℝ) * m) ^ 2 ≤ 4 * ((k : ℝ) + N * m) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hlow 2
        rw [mul_pow, sq_abs, mul_pow, sq_abs] at h1
        nlinarith
      have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hk2 : (0 : ℝ) < ((k : ℝ) + N * m) ^ 2 := by
        have : ((k : ℝ) + N * m) ≠ 0 := by exact_mod_cast hn
        positivity
      rw [hC, div_le_iff₀ (by positivity)]
      rw [show L ^ 2 * M₂ / (Real.pi ^ 2 * N ^ 2) * (1 / (m : ℝ) ^ 2) *
          (4 * Real.pi ^ 2 * ((k : ℝ) + N * m) ^ 2) =
          L ^ 2 * M₂ * (4 * ((k : ℝ) + N * m) ^ 2) / ((N : ℝ) * m) ^ 2 by
        field_simp]
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ L ^ 2 * M₂)
      nlinarith
  · rw [hC]
    field_simp

end Library.Numerics.Fourier.Bridge
