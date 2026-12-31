module

public import Library.Numerics.Fourier.Fft.Mixed

@[expose] public section

namespace Library.Numerics.Fourier.Fft

set_option exponentiation.threshold 4096

namespace Bluestein

private theorem first_bound {m : ℕ} {M : ℝ} (hm : m ≤ 28) (pos : 0 ≤ M) :
    forwardError m M (inputError m M) ≤
      (36 * m + 32) / 2 ^ 53 * M + 3 * 2 ^ m / 2 ^ 1072 := by
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have t := mul_le_mul_of_nonneg_right h (show 0 ≤ inputError m M by unfold inputError; positivity)
  unfold inputError at t
  unfold forwardError inputError
  linarith only [t, pos, show (0 : ℝ) ≤ 2 ^ m by positivity]

private theorem spectrum_bound {m : ℕ} {M : ℝ} (hm : m ≤ 28) (pos : 0 ≤ M) :
    spectrumError m M ≤ (72 * m + 68) / 2 ^ 53 * M + 4 * 2 ^ m / 2 ^ 1072 := by
  let F := forwardError m M (inputError m M)
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have e : kernelError m ≤ (36 * m + 26) / 2 ^ 53 := by
    unfold kernelError; linarith
  have hf : 0 ≤ F := by unfold F forwardError inputError; positivity
  have max : F ≤ (36 * m + 32) / 2 ^ 53 * M + 3 * 2 ^ m / 2 ^ 1072 := first_bound hm pos
  change productError M 1 F (kernelError m) ≤ _
  unfold productError
  linarith only [pos, max, mul_le_mul_of_nonneg_left e pos,
    mul_le_mul_of_nonneg_left (kernel_small hm) hf, mul_le_mul_of_nonneg_right h pos,
    show (1 : ℝ) ≤ 2 ^ m from one_le_pow₀ (by norm_num)]

private theorem convolution_bound {m : ℕ} {M : ℝ} (hm : m ≤ 28) (pos : 0 ≤ M) :
    convolutionError m M ≤
      (108 * m + 69) / 2 ^ 53 * (2 ^ m * M) + 6 * (2 ^ m)^2 / 2 ^ 1072 := by
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hn : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have P : 0 ≤ spectrumError m M := by
    unfold spectrumError productError forwardError inputError kernelError
    positivity
  have nh : (0 : ℝ) ≤ 2 ^ m := by positivity
  unfold convolutionError forwardError
  linarith only [mul_le_mul_of_nonneg_left (spectrum_bound hm pos) nh,
    mul_le_mul_of_nonneg_right h (mul_nonneg nh pos),
    mul_le_mul_of_nonneg_right h (mul_nonneg nh P), mul_le_mul_of_nonneg_left hn nh,
    mul_nonneg nh pos, nh]

theorem error_bound {m : ℕ} {M : ℝ} (hm : m ≤ 28) (pos : 0 ≤ M) :
    error m M ≤ (108 * m + 101) / 2 ^ 53 * (2 ^ m * M) + (2 ^ m)^2 / 2 ^ 1069 := by
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hn : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hs : (1 : ℝ) ≤ (2 ^ m)^2 := one_le_pow₀ hn
  unfold error productError
  linarith only [convolution_bound hm pos, pos, mul_le_mul_of_nonneg_right hn pos,
    mul_le_mul_of_nonneg_right h (show 0 ≤ 2 ^ m * M by positivity), hs]

theorem coarse {m : ℕ} {M : ℝ} (hm : m ≤ 28) (pos : 0 ≤ M) :
    error m M ≤ M / 8192 + 1 / 2 ^ 1013 := by
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have p : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  refine (error_bound hm pos).trans ?_
  refine le_trans (b := (108 * 28 + 101) / 2 ^ 53 * (2 ^ 28 * M) + (2 ^ 28)^2 / 2 ^ 1069)
    (by gcongr) ?_
  linarith

#print axioms error_bound
#print axioms coarse

end Bluestein

namespace Mixed

theorem error_bound {a m : ℕ} {M : ℝ} (ha : a ≤ 2 ^ 27) (hm : m ≤ 27) (pos : 0 ≤ M) :
    error a m M ≤ (36 * m + 3 * a + 33) / 2 ^ 53 * M + a * 2 ^ m / 2 ^ 1070 := by
  have am : (a : ℝ) ≤ 2 ^ 27 := by exact_mod_cast ha
  have h : (m : ℝ) ≤ 27 := by exact_mod_cast hm
  have p : 0 ≤ totalError a m M := by unfold totalError; positivity
  have t := mul_le_mul_of_nonneg_right am p
  unfold totalError at t
  unfold error sumError totalError
  linarith only [pos, t, mul_le_mul_of_nonneg_right h pos,
    show 0 ≤ (a : ℝ) * 2 ^ m by positivity]

theorem coarse {a m : ℕ} {M : ℝ} (ha : 0 < a) (hs : a * 2 ^ m ≤ 2 ^ 27) (pos : 0 ≤ M) :
    error a m M ≤ M / 2 ^ 24 + 1 / 2 ^ 1043 := by
  have h₁ := (Nat.le_mul_of_pos_right a (by positivity)).trans hs
  have h₂ : m ≤ 27 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ ha).trans hs)
  have ar : (a : ℝ) ≤ 2 ^ 27 := by exact_mod_cast h₁
  have mr : (m : ℝ) ≤ 27 := by exact_mod_cast h₂
  have prod : (a : ℝ) * 2 ^ m ≤ 2 ^ 27 := by exact_mod_cast hs
  linarith only [error_bound h₁ h₂ pos, pos, prod, mul_le_mul_of_nonneg_right ar pos,
    mul_le_mul_of_nonneg_right mr pos]

#print axioms error_bound
#print axioms coarse

end Mixed

end Library.Numerics.Fourier.Fft
