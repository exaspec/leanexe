module

public import Library.Numerics.Fourier.Fft.Bluestein

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Bluestein

noncomputable def inputError (m : ℕ) (M : ℝ) : ℝ :=
  31 / 2 ^ 53 * M + 2 ^ m / 2 ^ 1072

noncomputable def kernelError (m : ℕ) : ℝ :=
  (36 * m + 3) / 2 ^ 53 * (1 + 22 / 2 ^ 53) + 1 / 2 ^ 1071 + 22 / 2 ^ 53

noncomputable def spectrumError (m : ℕ) (M : ℝ) : ℝ :=
  productError M 1 (forwardError m M (inputError m M)) (kernelError m)

noncomputable def convolutionError (m : ℕ) (M : ℝ) : ℝ :=
  forwardError m (2 ^ m * M) (2 ^ m * spectrumError m M)

noncomputable def error (m : ℕ) (M : ℝ) : ℝ :=
  productError M 1 (convolutionError m M) (22 / 2 ^ 53)

theorem kernel_formula (m : ℕ) :
    backwardError m (2 ^ m) (2 ^ m * (22 / 2 ^ 53)) = kernelError m := by
  unfold backwardError kernelError
  field_simp

theorem product_small {a b ea eb : ℝ} (hb : 0 ≤ b) (heb : 0 ≤ eb)
    (ma : a ≤ 2 ^ 1000) (mb : b ≤ 1) (fa : ea ≤ 2 ^ 959) (fb : eb ≤ 1 / 2 ^ 41) :
    productError a b ea eb ≤ 2 ^ 962 := by
  unfold productError
  refine le_trans (b := productError (2 ^ 1000) 1 (2 ^ 959) (1 / 2 ^ 41)) ?_
    (by unfold productError; norm_num)
  unfold productError
  gcongr

variable {m : ℕ} {M : ℝ}

theorem first_error (hm : m ≤ 28) (hM : M ≤ 2 ^ 1000) : inputError m M ≤ 2 ^ 953 := by
  have hp : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  unfold inputError
  linarith

theorem kernel_small (hm : m ≤ 28) : kernelError m ≤ 1 / 2 ^ 41 := by
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  unfold kernelError
  linarith

theorem forward_small {E : ℝ} (hm : m ≤ 28) (hM : M ≤ 2 ^ 1000) (he : E ≤ 2 ^ 953) :
    forwardError m M E ≤ 2 ^ 959 := by
  have hp : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have b := mul_le_mul_of_nonneg_left (add_le_add hM he) (Nat.cast_nonneg (α := ℝ) m)
  unfold forwardError
  linarith

theorem spectrum_small (hm : m ≤ 28) (hM : M ≤ 2 ^ 1000) :
    spectrumError m M ≤ 2 ^ 962 := by
  apply product_small (by norm_num) _ hM le_rfl
    (forward_small hm hM (first_error hm hM)) (kernel_small hm)
  unfold kernelError
  positivity

theorem convolution_small (hm : m ≤ 28) (pos : 0 ≤ M) (hM : M ≤ 2 ^ 1000) :
    convolutionError m M ≤ 2 ^ 992 := by
  have hp : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have d := spectrum_small hm hM
  have p : 0 ≤ spectrumError m M := by
    unfold spectrumError productError forwardError inputError kernelError
    positivity
  have c : (2 : ℝ) ^ m * M ≤ 2 ^ 28 * 2 ^ 1000 := by gcongr
  have e : (2 : ℝ) ^ m * spectrumError m M ≤ 2 ^ 28 * 2 ^ 962 := by gcongr
  have b := mul_le_mul_of_nonneg_left (add_le_add c e) (Nat.cast_nonneg (α := ℝ) m)
  unfold convolutionError forwardError
  linarith

theorem sufficient (hm : m ≤ 28) (pos : 0 ≤ M) (hM : M ≤ 2 ^ 969) :
    M + inputError m M ≤ 2 ^ 998 ∧
    2 ^ m * M + 2 ^ m * spectrumError m M ≤ 2 ^ 998 := by
  have hp : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have small : M ≤ 2 ^ 1000 := hM.trans (by norm_num)
  have d := spectrum_small hm small
  have c : (2 : ℝ) ^ m * M ≤ 2 ^ 28 * 2 ^ 969 := by gcongr
  have e : (2 : ℝ) ^ m * spectrumError m M ≤ 2 ^ 28 * 2 ^ 962 :=
    (mul_le_mul_of_nonneg_left d (by positivity)).trans (mul_le_mul_of_nonneg_right hp (by positivity))
  exact ⟨by linarith [first_error hm small], by linarith⟩

#print axioms sufficient
#print axioms convolution_small

end Bluestein

end Library.Numerics.Fourier.Fft
