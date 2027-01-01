module

public import Library.Numerics.Fourier.Fft.Real

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Exact

open Finset
open scoped ComplexConjugate

/-- Form the length-`2^m` complex spectrum whose inverse gives successive pairs
of real samples.  Only the bins from zero through `2^m` are read. -/
noncomputable def repack (m : ℕ) (h : ℕ → ℂ) (k : ℕ) : ℂ :=
  let c := conj (h (2^m - k))
  (h k + c) / 2 - itwiddle (m+1) k * ((h k - c) / (2 * Complex.I))

theorem conjugate_phase (m k : ℕ) : conj (twiddle m k) = itwiddle m k := by
  rw [twiddle, itwiddle, ← Complex.exp_conj]
  simp [map_ofNat]

theorem double_mirror (m k : ℕ) (hk : k < 2 ^ m) :
    lag (2^(m+1)) 0 (k + 2^m) = 2^m - k := by
  rw [lag, pow_succ, ite_eq_right (by omega)]
  omega

private theorem undo (a b w z : ℂ) (hz : z * w = 1) :
    (a + w*b + (a - w*b)) / 2 -
      z * ((a + w*b - (a - w*b)) / (2 * Complex.I)) = a + Complex.I * b := by
  have h : (a + w*b - (a - w*b)) / (2 * Complex.I) = -Complex.I * w * b := by
    rw [div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)]
    linear_combination 2 * w * b * Complex.I_mul_I
  rw [h]
  linear_combination Complex.I * b * hz

theorem fft_pack (m : ℕ) (x y : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ m) :
    fft m (pack x y) k = fft m (fun i => x i) k + Complex.I * fft m (fun i => y i) k := by
  simp only [fft_eq_dft m _ _ hk, dft, pack, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem repack_fft (m : ℕ) (x : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ m) :
    repack m (dft (m+1) (fun j => x j)) k =
      fft m (pack (fun j => x (2*j)) (fun j => x (2*j+1))) k := by
  have a : k < 2^(m+1) := by rw [pow_succ]; omega
  have b : k + 2^m < 2^(m+1) := by rw [pow_succ]; omega
  have c : 2^m - k < 2^(m+1) := by rw [pow_succ]; omega
  have h := mirror (m+1) (fun j => x j) _ b
  rw [double_mirror _ _ hk] at h
  simp only [Complex.conj_ofReal] at h
  have phase : twiddle (m+1) (k + 2^m) = -twiddle (m+1) k := by
    have half := twiddle_half (m+1) (by omega)
    rw [Nat.add_sub_cancel] at half
    rw [← twiddle_pow, pow_add, half, twiddle_pow, mul_neg_one]
  have unit : itwiddle (m+1) k * twiddle (m+1) k = 1 := by
    rw [mul_comm, ← itwiddle_pow, ← twiddle_pow, ← mul_pow, twiddle_mul_itwiddle, one_pow]
  unfold repack
  dsimp only
  rw [← fft_eq_dft _ _ _ a, ← fft_eq_dft _ _ _ c, h, split_fft _ _ _ a, split_fft _ _ _ b,
    Nat.add_mod_right, Nat.mod_eq_of_lt hk, phase, neg_mul, ← sub_eq_add_neg, fft_pack _ _ _ _ hk]
  exact undo _ _ _ _ unit

theorem ifft_congr {m : ℕ} {x y : ℕ → ℂ} (h : ∀ j < 2 ^ m, x j = y j)
    (k : ℕ) (hk : k < 2 ^ m) : ifft m x k = ifft m y k := by
  rw [ifft_eq_idft _ _ _ hk, ifft_eq_idft _ _ _ hk, idft, idft]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem real_roundtrip (m : ℕ) (x : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ m) :
    ifft m (repack m (dft (m+1) (fun j => x j))) k = x (2*k) + Complex.I * (x (2*k+1) : ℂ) := by
  rw [ifft_congr (repack_fft m x) k hk, ifft_fft _ _ _ hk]
  rfl

#print axioms repack_fft
#print axioms real_roundtrip

end Library.Numerics.Fourier.Fft.Exact
