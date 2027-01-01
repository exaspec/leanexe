module

public import Library.Numerics.Fourier.Fft.ExactInverse

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Exact

open Finset

def lag (N k j : ℕ) : ℕ := if j ≤ k then k - j else N + k - j

theorem lag_lt {N k j : ℕ} (hk : k < N) (hj : j < N) : lag N k j < N := by
  unfold lag
  split <;> omega

theorem shift_phase (m j k l : ℕ) (hj : j < 2 ^ m) :
    twiddle m 1 ^ (j * l) * itwiddle m 1 ^ (l * k) =
      itwiddle m 1 ^ (l * lag (2 ^ m) k j) := by
  have cancel := twiddle_mul_itwiddle m
  have hn := right_ne_zero_of_mul_eq_one cancel
  apply mul_right_cancel₀ (pow_ne_zero (j * l) hn)
  rw [mul_right_comm, ← mul_pow, cancel, one_pow, one_mul, ← pow_add]
  unfold lag
  split
  · rw [show l * (k - j) + j * l = l * k by
      rw [mul_comm j l, ← Nat.mul_add, Nat.sub_add_cancel (by assumption)]]
  · have hm : 0 < m := by
      by_contra! h
      have : m = 0 := by omega
      subst m
      norm_num at hj
      omega
    have order := orderOf_root (F := ℂ) (by norm_num) _ m hm (itwiddle_half m hm)
    have period : itwiddle m 1 ^ (2 ^ m) = 1 := by rw [← order]; exact pow_orderOf_eq_one _
    rw [show l * (2 ^ m + k - j) + j * l = 2 ^ m * l + l * k by
      rw [mul_comm j l, ← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add, mul_comm l (2 ^ m)],
      pow_add, pow_mul _ (2 ^ m), period, one_pow, one_mul]

/-- Multiplication of the two spectra implements circular convolution. -/
theorem cyclic (m : ℕ) (x y : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) :
    ifft m (fun l => fft m x l * fft m y l) k =
      ∑ j ∈ range (2 ^ m), x j * y (lag (2 ^ m) k j) := by
  rw [ifft_eq_idft _ _ _ hk]
  have he : idft m (fun l => fft m x l * fft m y l) k =
      idft m (fun l => dft m x l * dft m y l) k :=
    idft_congr _ _ _ (fun l hl => by rw [fft_eq_dft _ _ l hl, fft_eq_dft _ _ l hl]) k
  rw [he, idft_eq_dftRing, dftRing]
  simp_rw [dft_eq_dftRing m x, dftRing, sum_mul]
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [← div_eq_mul_inv]
  conv_rhs => rw [← idft_dft m y _ (lag_lt hk hj'), idft_eq_dftRing, dftRing, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [← shift_phase m j k l hj']
  ring

noncomputable def chirp (n j : ℕ) : ℂ :=
  Complex.exp (-Real.pi * Complex.I * (j : ℂ) ^ 2 / n)

noncomputable def kernel (n N t : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((if t < n then t else N - t : ℕ) : ℂ) ^ 2 / n)

theorem chirp_mul (n N j k : ℕ) (pad : 2 * n - 1 ≤ N) (hj : j < n) (hk : k < n) :
    chirp n k * (chirp n j * kernel n N (lag N k j)) =
      Complex.exp (-2 * Real.pi * Complex.I * j * k / n) := by
  unfold chirp kernel lag
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  split
  · rw [ite_eq_left (by omega), Nat.cast_sub (by omega)]
    ring
  · rw [ite_eq_right (by omega), show N - (N + k - j) = j - k by omega, Nat.cast_sub (by omega)]
    ring

/-- One inverse FFT and two forward FFTs evaluate a DFT of any positive length
when the transform length can hold the positive and negative lags. -/
noncomputable def bluestein (m n : ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  chirp n k * ifft m (fun l =>
    fft m (fun j => if j < n then x j * chirp n j else 0) l *
    fft m (kernel n (2 ^ m)) l) k

theorem bluestein_eq (m n : ℕ) (x : ℕ → ℂ) (k : ℕ)
    (pad : 2 * n - 1 ≤ 2 ^ m) (hk : k < n) :
    bluestein m n x k = ∑ j ∈ range n,
      x j * Complex.exp (-2 * Real.pi * Complex.I * j * k / n) := by
  rw [bluestein, cyclic _ _ _ _ (by omega), mul_sum]
  rw [← sum_subset (s₁ := range n) (s₂ := range (2 ^ m))
    (range_mono (by omega)) (fun j _ hj => by simp [show ¬j < n from mt mem_range.mpr hj])]
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_left (mem_range.mp hj), ← chirp_mul n (2 ^ m) j k pad (mem_range.mp hj) hk]
  ring

#print axioms cyclic
#print axioms bluestein_eq

end Library.Numerics.Fourier.Fft.Exact
