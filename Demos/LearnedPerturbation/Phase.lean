module

public import Demos.LearnedPerturbation.Example
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

/-!
A test of the imaginary part and the sign of the frequency of the Fourier layer's multipliers.  The
input `harm t = artanh (cos(2πt)/2)` is continuous, and the first tanh turns it into the harmonic
`cos(2πt)/2` (`tanh_harm`), whose coefficients on `[0, 1]` are 1/4 at the frequencies 1 and -1 and 0
elsewhere (`coeff_half_cos`).  On an array with the weights 1 at the positions 0, 16, 1128, and 1168,
0 elsewhere below 72 and from 1128 on, and any multipliers, the operator keeps one path from lifted
channel 0 through the multipliers of input and output channel 0, and `V_path` gives
`V P harm x = tanh (((p(89) + p(87)) cos 2πx - (p(617) - p(615)) sin 2πx)/4)`.  Here `p(89)` and
`p(617)` are the real and imaginary parts of the multiplier of mode index 17, frequency 1, and
`p(87)` and `p(615)` those of mode index 15, frequency -1.  `V_harm_B` writes the same with the
coefficients `B P 0 0 17` and `B P 0 0 15` of the perturbation theorem, so an exchange of the real
and imaginary parts or of the frequencies in `b` would make it false.

`phaseP` has the imaginary multiplier -1 at frequency 1, and `V phaseP harm x = tanh (sin(2πx)/4)`,
which is `tanh (1/4) > 0` at `x = 1/4`.  The arrays with the same word at frequency -1
(`mirrorP`), in the real part (`swapP`), or with the opposite sign (`flipP`) give `-tanh (1/4)`, 0,
and `-tanh (1/4)` there, and `B_altered` states their coefficients.  The coefficients of a real input
satisfy `ζ_(-k) = conj ζ_k`, so the operator depends on the multipliers at the frequencies 1 and -1
only through `R_1 + conj R_(-1)`, as `V_path` shows: for every real input, a reversal of the
frequencies and a conjugation of the multiplier have the same effect, and `mirrorP` and `flipP`
agree.  The input is even, so these tests do not check the sign of the exponent in `coeff`, which
the library's tests of the coefficient fix.
-/

namespace LearnedPerturbation

set_option exponentiation.threshold 4096

open Set
open Library.Numerics.Fourier.Fno (par)
open Library.Numerics.Fourier.Spectral (spectralSum)
open Library.Numerics.Integration.Fourier (coeff)
open CodeLib.IEEE64 (value)

/-! ### The input and its harmonic -/

/-- The input `artanh (cos(2πt)/2)`. -/
noncomputable def harm (t : ℝ) : ℝ := Real.artanh (Real.cos (2 * Real.pi * t) / 2)

theorem half_cos_mem (t : ℝ) : Real.cos (2 * Real.pi * t) / 2 ∈ Ioo (-1 : ℝ) 1 := by
  constructor <;>
    nlinarith [Real.neg_one_le_cos (2 * Real.pi * t), Real.cos_le_one (2 * Real.pi * t)]

theorem tanh_harm (t : ℝ) : Real.tanh (harm t) = Real.cos (2 * Real.pi * t) / 2 :=
  Real.tanh_artanh (half_cos_mem t)

theorem continuous_harm : Continuous harm := by
  have hc : Continuous fun t : ℝ => Real.cos (2 * Real.pi * t) / 2 := by fun_prop
  have hpos : ∀ t, 0 < (1 + Real.cos (2 * Real.pi * t) / 2) / (1 - Real.cos (2 * Real.pi * t) / 2) :=
    fun t => div_pos (by linarith [(half_cos_mem t).1]) (by linarith [(half_cos_mem t).2])
  unfold harm Real.artanh
  exact ((continuous_const.add hc).div (continuous_const.sub hc)
    fun t => (sub_pos.mpr (half_cos_mem t).2).ne').sqrt.log
    fun t => (Real.sqrt_pos.mpr (hpos t)).ne'

/-- `∫₀¹ e^(2πims) ds` is 1 for `m = 0` and 0 for every other integer `m`. -/
theorem integral_mode (m : ℤ) :
    ∫ s in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * s) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hc : (2 * Real.pi * Complex.I * m : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) this
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    rw [show (2 * Real.pi * Complex.I * m : ℂ) * ((1 : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I] at h
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div] at h
    exact h

/-- The coefficients of `cos(2πt)/2` on `[0, 1]`: 1/4 at the frequencies 1 and -1, 0 elsewhere. -/
theorem coeff_half_cos (k : ℤ) :
    coeff (fun t => Real.cos (2 * Real.pi * t) / 2) 1 k = if k = 1 ∨ k = -1 then 1 / 4 else 0 := by
  have h : ∀ s : ℝ, ((Real.cos (2 * Real.pi * s) / 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * k * s / ((1 : ℝ) : ℂ)) =
      1 / 4 * (Complex.exp (2 * Real.pi * Complex.I * ((1 - k : ℤ) : ℂ) * s) +
        Complex.exp (2 * Real.pi * Complex.I * ((-1 - k : ℤ) : ℂ) * s)) := by
    intro s
    rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.cos]
    have e1 : Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-2 * Real.pi * Complex.I * k * s / ((1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((1 - k : ℤ) : ℂ) * s) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (-(((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-2 * Real.pi * Complex.I * k * s / ((1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((-1 - k : ℤ) : ℂ) * s) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← e1, ← e2]
    push_cast
    ring_nf
  unfold coeff
  rw [intervalIntegral.integral_congr fun s _ => h s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_mode, integral_mode]
  by_cases h1 : k = 1
  · subst h1
    norm_num
  · by_cases h2 : k = -1
    · subst h2
      norm_num
    · rw [ite_eq_right (show ¬(1 - k = 0) by omega), ite_eq_right (show ¬(-1 - k = 0) by omega),
        ite_eq_right (show ¬(k = 1 ∨ k = -1) by omega)]
      simp

/-- With the multipliers `R`, the spectral sum of the coefficients of `cos(2πt)/2` keeps the
frequencies 1 and -1. -/
theorem spectralSum_half_cos (R : ℤ → ℂ) (x : ℝ) :
    spectralSum 1 16 R (coeff (fun t => Real.cos (2 * Real.pi * t) / 2) 1) 0 x =
      R 1 / 4 * Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) +
        R (-1) / 4 * Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
  unfold spectralSum
  rw [Finset.sum_eq_add_of_mem (1 : ℤ) (-1) (by simp) (by simp) (by norm_num)]
  · simp only [coeff_half_cos, pow_zero, mul_one]
    norm_num
    ring_nf
  · intro c _ hc
    simp [coeff_half_cos, hc.1, hc.2]

/-- The real part of the pair of terms at the frequencies 1 and -1. -/
theorem re_pair (a b : ℂ) (θ : ℝ) :
    (a / 4 * Complex.exp ((θ : ℂ) * Complex.I) + b / 4 * Complex.exp (-((θ : ℂ) * Complex.I))).re =
      ((a.re + b.re) * Real.cos θ - (a.im - b.im) * Real.sin θ) / 4 := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp only [Complex.add_re, Complex.mul_re, Complex.div_re, Complex.div_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  norm_num
  ring

/-! ### One path through the multipliers of channel 0 -/

section Path

variable {P : Array Float}

/-- On an array with the weights 1 at 0, 16, 1128, and 1168 and 0 elsewhere below 72 and from 1128
on, the operator on `harm` is the tanh of the real part of the path's multipliers at the
frequencies 1 and -1, at the point `x`. -/
theorem V_path (hlow : ∀ n < 72, par P n = if n = 0 ∨ n = 16 then 1 else 0)
    (hhigh : ∀ n, 1128 ≤ n → n < 1177 → par P n = if n = 1128 ∨ n = 1168 then 1 else 0) (x : ℝ) :
    V P harm x = Real.tanh (((par P 89 + par P 87) * Real.cos (2 * Real.pi * x) -
      (par P 617 - par P 615) * Real.sin (2 * Real.pi * x)) / 4) := by
  have hl : ∀ i < 8, lifted P harm i = fun t => if i = 0 then Real.cos (2 * Real.pi * t) / 2 else 0 :=
    fun i hi => by
      funext t
      unfold lifted
      rw [hlow i (by omega), hlow (8 + i) (by omega)]
      interval_cases i <;> simp [tanh_harm]
  have hin : ∀ d < 4, inner P harm d = fun t => if d = 0 then Real.cos (2 * Real.pi * t) / 2 else 0 :=
    fun d hd => by
      funext t
      unfold inner
      interval_cases d <;> simp [Finset.sum_range_succ, hl, hlow]
  have hf : fourier P harm 0 x =
      (spectralSum 1 16 (fun k => mult P 0 0 (k + 16).toNat)
        (coeff (fun t => Real.cos (2 * Real.pi * t) / 2) 1) 0 x).re := by
    unfold fourier
    simp [Finset.sum_range_succ, hin, hlow, spectralSum_const]
  have hp : pre P harm 0 x = fourier P harm 0 x := by
    unfold pre
    simp [Finset.sum_range_succ, hhigh]
  have hv : ∀ j ∈ Finset.range 8, par P (1168 + j) * Real.tanh (pre P harm j x) =
      if j = 0 then Real.tanh (pre P harm 0 x) else 0 := fun j hj => by
    rw [hhigh (1168 + j) (by omega) (by simp at hj; omega)]
    by_cases h : j = 0
    · subst h
      simp
    · rw [ite_eq_right (by omega), ite_eq_right h, zero_mul]
  rw [V_eq, Finset.sum_congr rfl hv, hhigh 1176 (by norm_num) (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [hp, hf, spectralSum_half_cos, re_pair]
  simp [mult]

/-- `term P 0 0 o 33` on such an array is the word at `o`. -/
theorem term_path (hlow : ∀ n < 72, par P n = if n = 0 ∨ n = 16 then 1 else 0)
    (hhigh : ∀ n, 1128 ≤ n → n < 1177 → par P n = if n = 1128 ∨ n = 1168 then 1 else 0) (o : ℕ) :
    term P 0 0 o 33 = par P o := by
  have hr : ∀ c < 4, row P 0 c = if c = 0 then 1 else 0 := fun c hc => by
    unfold row
    rw [select_of_ne (by norm_num)]
    interval_cases c <;> simp [hhigh]
  have hc : ∀ d < 4, col P 0 d = if d = 0 then 1 else 0 := fun d hd => by
    unfold col
    rw [select_of_ne (by norm_num)]
    interval_cases d <;> simp [hlow]
  unfold term
  simp [Finset.sum_range_succ, hr, hc]

/-- The coefficients of the perturbation theorem on such an array: `B P 0 0 m` has the real part
`p(72 + m)` and the imaginary part `p(600 + m)`. -/
theorem B_path (hlow : ∀ n < 72, par P n = if n = 0 ∨ n = 16 then 1 else 0)
    (hhigh : ∀ n, 1128 ≤ n → n < 1177 → par P n = if n = 1128 ∨ n = 1168 then 1 else 0) (m : ℕ) :
    (B P 0 0 m).re = par P (72 + m) ∧ (B P 0 0 m).im = par P (600 + m) := by
  rw [B_re, B_im, term_path hlow hhigh, term_path hlow hhigh]
  exact ⟨rfl, rfl⟩

/-- `V_path` with the coefficients `B P 0 0 17` (frequency 1) and `B P 0 0 15` (frequency -1). -/
theorem V_harm_B (hlow : ∀ n < 72, par P n = if n = 0 ∨ n = 16 then 1 else 0)
    (hhigh : ∀ n, 1128 ≤ n → n < 1177 → par P n = if n = 1128 ∨ n = 1168 then 1 else 0) (x : ℝ) :
    V P harm x = Real.tanh ((((B P 0 0 17).re + (B P 0 0 15).re) * Real.cos (2 * Real.pi * x) -
      ((B P 0 0 17).im - (B P 0 0 15).im) * Real.sin (2 * Real.pi * x)) / 4) := by
  rw [V_path hlow hhigh, (B_path hlow hhigh 17).1, (B_path hlow hhigh 17).2,
    (B_path hlow hhigh 15).1, (B_path hlow hhigh 15).2]

end Path

/-! ### Arrays with one multiplier word -/

/-- The words 1 at 0, 16, 1128, and 1168, the word `w` at `q`, and 0 elsewhere. -/
def pathW (q : ℕ) (w : UInt64) (n : ℕ) : UInt64 :=
  if n = 0 ∨ n = 16 ∨ n = 1128 ∨ n = 1168 then 0x3FF0000000000000 else if n = q then w else 0

theorem par_pathW {q : ℕ} (hq : 72 ≤ q ∧ q < 1128) {w : UInt64}
    (hw : Wasm.IEEE64.isNaN w = false) (n : ℕ) :
    par (ofWords (pathW q w)) n =
      if n = 0 ∨ n = 16 ∨ n = 1128 ∨ n = 1168 then 1 else if n = q then value w else 0 := by
  rw [par_ofWords fun n => by unfold pathW; split_ifs <;> first | decide | exact hw]
  unfold pathW
  by_cases hn : n < 1177
  · rw [ite_eq_left hn]
    split_ifs
    · exact value_one
    · rfl
    · exact value_zero
  · rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem low_pathW {q : ℕ} (hq : 72 ≤ q ∧ q < 1128) {w : UInt64}
    (hw : Wasm.IEEE64.isNaN w = false) :
    ∀ n < 72, par (ofWords (pathW q w)) n = if n = 0 ∨ n = 16 then 1 else 0 := fun n hn => by
  rw [par_pathW hq hw]
  by_cases h : n = 0 ∨ n = 16
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right (by omega)]

theorem high_pathW {q : ℕ} (hq : 72 ≤ q ∧ q < 1128) {w : UInt64}
    (hw : Wasm.IEEE64.isNaN w = false) :
    ∀ n, 1128 ≤ n → n < 1177 → par (ofWords (pathW q w)) n =
      if n = 1128 ∨ n = 1168 then 1 else 0 := fun n h1 _ => by
  rw [par_pathW hq hw]
  by_cases h : n = 1128 ∨ n = 1168
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right (by omega)]

/-- The imaginary multiplier -1 at mode index 17, frequency 1. -/
def phaseP : Array Float := ofWords (pathW 617 0xBFF0000000000000)

/-- The same word at mode index 15, frequency -1. -/
def mirrorP : Array Float := ofWords (pathW 615 0xBFF0000000000000)

/-- The same word in the real part at mode index 17. -/
def swapP : Array Float := ofWords (pathW 89 0xBFF0000000000000)

/-- The opposite word at mode index 17. -/
def flipP : Array Float := ofWords (pathW 617 0x3FF0000000000000)

theorem nan_neg_one : Wasm.IEEE64.isNaN 0xBFF0000000000000 = false := by decide

theorem nan_one : Wasm.IEEE64.isNaN 0x3FF0000000000000 = false := by decide

/-- `B` of `phaseP` at the frequencies 1 and -1. -/
theorem B_phase : B phaseP 0 0 17 = -Complex.I ∧ B phaseP 0 0 15 = 0 := by
  have hl := low_pathW (q := 617) (by norm_num) nan_neg_one
  have hh := high_pathW (q := 617) (by norm_num) nan_neg_one
  obtain ⟨r17, i17⟩ := B_path hl hh 17
  obtain ⟨r15, i15⟩ := B_path hl hh 15
  simp only [phaseP] at *
  rw [par_pathW (by norm_num) nan_neg_one] at r17 i17 r15 i15
  norm_num [value_neg_one] at r17 i17 r15 i15
  exact ⟨Complex.ext (by simp [r17]) (by simp [i17]), Complex.ext (by simp [r15]) (by simp [i15])⟩

/-- The interface's terms of `phaseP`: the imaginary term of mode index 17 is -1. -/
theorem term_phase : term phaseP 0 0 (600 + 17) 33 = -1 ∧ term phaseP 0 0 (72 + 17) 33 = 0 ∧
    term phaseP 0 0 (600 + 15) 33 = 0 ∧ term phaseP 0 0 (72 + 15) 33 = 0 := by
  have hl := low_pathW (q := 617) (by norm_num) nan_neg_one
  have hh := high_pathW (q := 617) (by norm_num) nan_neg_one
  simp only [phaseP, term_path hl hh, par_pathW (show 72 ≤ 617 ∧ 617 < 1128 by norm_num) nan_neg_one]
  norm_num [value_neg_one]

/-- The coefficients of an array with one multiplier word `w` at `q`, at mode index `m < 33`: the
real part is `w` exactly when `q = 72 + m`, and the imaginary part exactly when `q = 600 + m`. -/
theorem B_pathW {q : ℕ} (hq : 72 ≤ q ∧ q < 1128) {w : UInt64} (hw : Wasm.IEEE64.isNaN w = false)
    {m : ℕ} (hm : m < 33) :
    (B (ofWords (pathW q w)) 0 0 m).re = (if 72 + m = q then value w else 0) ∧
      (B (ofWords (pathW q w)) 0 0 m).im = (if 600 + m = q then value w else 0) := by
  obtain ⟨hr, hi⟩ := B_path (low_pathW hq hw) (high_pathW hq hw) m
  have h1 : ¬(72 + m = 0 ∨ 72 + m = 16 ∨ 72 + m = 1128 ∨ 72 + m = 1168) := by omega
  have h2 : ¬(600 + m = 0 ∨ 600 + m = 16 ∨ 600 + m = 1128 ∨ 600 + m = 1168) := by omega
  rw [hr, hi, par_pathW hq hw, par_pathW hq hw, ite_eq_right h1, ite_eq_right h2]
  exact ⟨rfl, rfl⟩

/-- The altered arrays' coefficients: the word -1 at frequency -1 (`mirrorP`), in the real part
(`swapP`), and the word 1 (`flipP`). -/
theorem B_altered : B mirrorP 0 0 15 = -Complex.I ∧ B mirrorP 0 0 17 = 0 ∧
    B swapP 0 0 17 = -1 ∧ B flipP 0 0 17 = Complex.I := by
  have m15 := B_pathW (q := 615) (by norm_num) nan_neg_one (m := 15) (by norm_num)
  have m17 := B_pathW (q := 615) (by norm_num) nan_neg_one (m := 17) (by norm_num)
  have s17 := B_pathW (q := 89) (by norm_num) nan_neg_one (m := 17) (by norm_num)
  have f17 := B_pathW (q := 617) (by norm_num) nan_one (m := 17) (by norm_num)
  norm_num [value_neg_one, value_one] at m15 m17 s17 f17
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    simp [mirrorP, swapP, flipP, m15, m17, s17, f17]

/-- `V phaseP harm x = tanh (sin(2πx)/4)`. -/
theorem V_phase (x : ℝ) : V phaseP harm x = Real.tanh (Real.sin (2 * Real.pi * x) / 4) := by
  rw [phaseP, V_path (low_pathW (by norm_num) nan_neg_one) (high_pathW (by norm_num) nan_neg_one)]
  simp only [par_pathW (show 72 ≤ 617 ∧ 617 < 1128 by norm_num) nan_neg_one]
  norm_num [value_neg_one]

theorem quarter_cos : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]

theorem quarter_sin : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]

theorem tanh_quarter_pos : 0 < Real.tanh (1 / 4) := by
  have := sub_cube_le_tanh (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  linarith

/-- At `x = 1/4` the operator is `tanh (1/4) > 0`. -/
theorem V_phase_quarter : V phaseP harm (1 / 4) = Real.tanh (1 / 4) ∧ 0 < V phaseP harm (1 / 4) := by
  rw [V_phase, quarter_sin]
  exact ⟨by norm_num, by norm_num; exact tanh_quarter_pos⟩

/-- The word at frequency -1 instead of 1 gives `-tanh (1/4)` at `x = 1/4`. -/
theorem V_mirror_quarter : V mirrorP harm (1 / 4) = -Real.tanh (1 / 4) := by
  rw [mirrorP, V_path (low_pathW (by norm_num) nan_neg_one) (high_pathW (by norm_num) nan_neg_one)]
  simp only [par_pathW (show 72 ≤ 615 ∧ 615 < 1128 by norm_num) nan_neg_one, quarter_cos,
    quarter_sin]
  norm_num [value_neg_one, ← Real.tanh_neg]

/-- The word in the real part instead of the imaginary part gives 0 at `x = 1/4`. -/
theorem V_swap_quarter : V swapP harm (1 / 4) = 0 := by
  rw [swapP, V_path (low_pathW (by norm_num) nan_neg_one) (high_pathW (by norm_num) nan_neg_one)]
  simp only [par_pathW (show 72 ≤ 89 ∧ 89 < 1128 by norm_num) nan_neg_one, quarter_cos,
    quarter_sin]
  norm_num [value_neg_one]

/-- The opposite word gives `-tanh (1/4)` at `x = 1/4`. -/
theorem V_flip_quarter : V flipP harm (1 / 4) = -Real.tanh (1 / 4) := by
  rw [flipP, V_path (low_pathW (by norm_num) nan_one) (high_pathW (by norm_num) nan_one)]
  simp only [par_pathW (show 72 ≤ 617 ∧ 617 < 1128 by norm_num) nan_one, quarter_cos,
    quarter_sin]
  norm_num [value_one, ← Real.tanh_neg]

/-- The sign at `x = 1/4` separates the correct array from each altered one. -/
theorem phase_separates :
    V mirrorP harm (1 / 4) < 0 ∧ V swapP harm (1 / 4) = 0 ∧ V flipP harm (1 / 4) < 0 ∧
      0 < V phaseP harm (1 / 4) := by
  rw [V_mirror_quarter, V_swap_quarter, V_flip_quarter]
  exact ⟨neg_neg_of_pos tanh_quarter_pos, rfl, neg_neg_of_pos tanh_quarter_pos,
    V_phase_quarter.2⟩

#print axioms integral_mode
#print axioms coeff_half_cos
#print axioms spectralSum_half_cos
#print axioms V_path
#print axioms term_path
#print axioms B_path
#print axioms V_harm_B
#print axioms continuous_harm
#print axioms B_phase
#print axioms term_phase
#print axioms B_pathW
#print axioms B_altered
#print axioms V_phase
#print axioms V_phase_quarter
#print axioms V_mirror_quarter
#print axioms V_swap_quarter
#print axioms V_flip_quarter
#print axioms phase_separates

end LearnedPerturbation
