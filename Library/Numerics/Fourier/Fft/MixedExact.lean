module

public import Library.Numerics.Fourier.Fft.Convolution
public import Library.Numerics.Fourier.Fft.Accumulation

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Exact

theorem transform_eq_ring (n : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    transform n x k = dftRing (root n 1) n x k := by
  rw [transform, dftRing]
  refine sum_congr rfl fun j _ => ?_
  rw [root_pow, root, Nat.cast_mul, ← mul_assoc]

theorem root_stride {a b : ℕ} (ha : 0 < a) :
    root (a*b) 1 ^ a = root b 1 := by
  rw [root_pow, root, root]
  congr 1
  push_cast
  have ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [div_mul_eq_div_div, mul_div_cancel_right₀ _ ne, mul_one]

theorem mixed {a m : ℕ} (ha : 0 < a) (x : ℕ → ℂ) (k : ℕ) :
    transform (a * 2 ^ m) x k =
      ∑ r ∈ range a, fft m (fun i => x (a*i+r)) (k % 2 ^ m) * root (a * 2 ^ m) (r*k) := by
  have hk : k % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have root2 : root (2 ^ m) 1 = twiddle m 1 := by rw [root, twiddle]; push_cast; rfl
  rw [transform_eq_ring]
  nth_rw 1 [← Nat.mod_add_div k (2 ^ m)]
  rw [mixed_radix _ _ _ (root_period (by positivity)), root_stride ha, root2, dftRing]
  refine sum_congr rfl fun r _ => ?_
  rw [fft_eq_dft _ _ _ hk, dft_eq_dftRing, mul_assoc, ← pow_mul, ← pow_add,
    show r * (k % 2 ^ m) + 2 ^ m * (r * (k / 2 ^ m)) = r * k from by
      rw [mul_left_comm, ← mul_add, Nat.mod_add_div], root_pow]

#print axioms mixed

end Exact

namespace Mixed

noncomputable def productBound (m : ℕ) (M : ℝ) :=
  (36 * m + 32) / 2 ^ 53 * M + 2 ^ m / 2 ^ 1071

noncomputable def totalError (a m : ℕ) (M : ℝ) :=
  (36 * m + 32) / 2 ^ 53 * M + a * (2 ^ m / 2 ^ 1071)

noncomputable def error (a m : ℕ) (M : ℝ) := sumError a M (totalError a m M)

theorem local_bound {m : ℕ} {xs : Array Float} (hm : m ≤ 28) :
    productError (∑ j ∈ range (2 ^ m), ‖sig xs j‖) 1 (radius xs m) (22 / 2 ^ 53) ≤
      productBound m (∑ j ∈ range (2 ^ m), ‖sig xs j‖) := by
  unfold productError radius productBound
  set M := ∑ j ∈ range (2 ^ m), ‖sig xs j‖
  have h : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
  have x : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hmM := mul_le_mul_of_nonneg_right x h
  have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  linarith

theorem safe {a m : ℕ} (ha : a ≤ 2 ^ 28) (hm : m ≤ 28) {M : ℝ} (pos : 0 ≤ M)
    (h : M ≤ 2 ^ 1000) : M + totalError a m M ≤ 2 ^ 1001 := by
  have a' : (a : ℝ) ≤ 2 ^ 28 := by exact_mod_cast ha
  have h' : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have b' : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have ab := mul_le_mul a' b' (by positivity) (by positivity)
  have mM := mul_le_mul h' h pos (by norm_num)
  unfold totalError
  linarith

#print axioms local_bound

end Mixed

end Library.Numerics.Fourier.Fft
