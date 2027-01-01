module

public import Library.Numerics.Fourier.Fft.Chirp

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Exact

open Finset
open scoped ComplexConjugate

theorem mirror (m : ℕ) (x : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) :
    conj (fft m x (lag (2 ^ m) 0 k)) = fft m (fun j => conj (x j)) k := by
  have h : conj (twiddle m 1) = itwiddle m 1 := by
    rw [twiddle, itwiddle, ← Complex.exp_conj]
    simp [map_ofNat]
  rw [fft_eq_dft _ _ _ (lag_lt (by positivity) hk), fft_eq_dft _ _ _ hk,
    dft_eq_dftRing, dft_eq_dftRing, dftRing, dftRing, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have e := shift_phase m k 0 j hk
  rw [mul_zero, pow_zero, mul_one, mul_comm k j] at e
  rw [map_mul, map_pow, h, ← e]

noncomputable def pack (x y : ℕ → ℝ) (j : ℕ) : ℂ := x j + Complex.I * (y j : ℂ)

noncomputable def unpack (m : ℕ) (z : ℕ → ℂ) (k : ℕ) : ℂ × ℂ :=
  let b := conj (z (lag (2 ^ m) 0 k))
  ((z k + b) / 2, (z k - b) / (2 * Complex.I))

/-- A single complex transform gives the two spectra of its real and imaginary inputs. -/
theorem unpack_fft (m : ℕ) (x y : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ m) :
    unpack m (fft m (pack x y)) k =
      (fft m (fun i => x i) k, fft m (fun i => y i) k) := by
  rw [unpack, mirror _ _ _ hk]
  simp only [fft_eq_dft m _ k hk, dft, pack, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply Prod.ext
  · dsimp only
    rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), ← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  · dsimp only
    rw [div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero),
      ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun i _ => by ring

theorem phase_mod (m k : ℕ) : twiddle m 1 ^ (k % 2 ^ m) = twiddle m 1 ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h : twiddle 0 1 = 1 := by
      rw [twiddle]
      simp [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    rw [h, one_pow, one_pow]
  · have h := pow_mod_orderOf (twiddle m 1) k
    rwa [orderOf_root (by norm_num) _ _ hm (twiddle_half m hm)] at h

theorem split_fft (m : ℕ) (x : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ (m + 1)) :
    fft (m + 1) x k = fft m (fun j => x (2 * j)) (k % 2 ^ m) +
      twiddle (m + 1) k * fft m (fun j => x (2 * j + 1)) (k % 2 ^ m) := by
  have modlt : k % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  have half : twiddle (m + 1) 1 ^ 2 = twiddle m 1 := by
    rw [twiddle_pow, twiddle, twiddle]
    congr 1
    push_cast
    field_simp
    ring
  rw [fft_eq_dft _ _ _ hk, fft_eq_dft _ _ _ modlt, fft_eq_dft _ _ _ modlt,
    dft_eq_dftRing, dft_eq_dftRing, dft_eq_dftRing, dftRing, dftRing, dftRing,
    pow_succ' 2 m, sum_range_two_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm j (k % 2 ^ m), pow_mul _ (k % 2 ^ m), phase_mod, ← pow_mul, ← half,
    ← pow_mul, ← twiddle_pow (m + 1) k, Nat.add_mul, one_mul, pow_add,
    show 2 * (k * j) = 2 * j * k by ring]
  ring

/-- The spectrum of a real signal of length `2^(m+1)` from one complex transform of length `2^m`. -/
theorem packed_real (m : ℕ) (x : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ (m + 1)) :
    let z := fft m (pack (fun j => x (2 * j)) (fun j => x (2 * j + 1)))
    let parts := unpack m z (k % 2 ^ m)
    parts.1 + twiddle (m + 1) k * parts.2 = dft (m + 1) (fun j => x j) k := by
  dsimp only
  rw [unpack_fft _ _ _ _ (Nat.mod_lt _ (by positivity)), ← fft_eq_dft _ _ _ hk,
    split_fft m _ k hk]

#print axioms unpack_fft
#print axioms packed_real

end Library.Numerics.Fourier.Fft.Exact
