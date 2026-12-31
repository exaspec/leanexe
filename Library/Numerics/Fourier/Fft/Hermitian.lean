module

public import Library.Numerics.Fourier.Fft.Repack

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Exact

open Finset
open scoped ComplexConjugate

def Hermitian (m : ℕ) (h : ℕ → ℂ) : Prop :=
  ∀ k < 2^m, conj (h (lag (2^m) 0 k)) = h k

/-- Extend a half spectrum by reflection across the Nyquist frequency. -/
noncomputable def reflectBins (m : ℕ) (h : ℕ → ℂ) (k : ℕ) : ℂ :=
  if k ≤ 2^m then h k else conj (h (2^(m+1) - k))

theorem reflect_hermitian (m : ℕ) (h : ℕ → ℂ) (zero : conj (h 0) = h 0)
    (last : conj (h (2^m)) = h (2^m)) : Hermitian (m+1) (reflectBins m h) := by
  intro k hk
  rw [pow_succ] at hk ⊢
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · simp [lag, reflectBins, zero]
  rw [lag, ite_eq_right (by omega), Nat.add_zero]
  unfold reflectBins
  rw [pow_succ]
  rcases lt_trichotomy k (2^m) with lt | rfl | gt
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), starRingEnd_self_apply,
      Nat.sub_sub_self hk.le]
  · rw [show 2^m * 2 - 2^m = 2^m by omega, ite_eq_left le_rfl, last, ite_eq_left le_rfl]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

theorem fft_congr {m : ℕ} {x y : ℕ → ℂ} (h : ∀ j < 2 ^ m, x j = y j)
    (k : ℕ) (hk : k < 2 ^ m) : fft m x k = fft m y k := by
  rw [fft_eq_dft _ _ _ hk, fft_eq_dft _ _ _ hk, dft, dft]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem Hermitian.real {m : ℕ} {h : ℕ → ℂ} (sym : Hermitian m h)
    (k : ℕ) (hk : k < 2^m) : conj (ifft m h k) = ifft m h k := by
  have e (j : ℕ) (hj : j < 2^m) : fft m (fun l => conj (ifft m h l)) j = h j := by
    rw [← mirror m _ _ hj, fft_ifft _ _ _ (lag_lt (by positivity) hj), sym _ hj]
  exact (ifft_fft m (fun l => conj (ifft m h l)) k hk).symm.trans (ifft_congr e _ hk)

theorem Hermitian.inverse {m : ℕ} {h : ℕ → ℂ} (sym : Hermitian (m+1) h)
    (k : ℕ) (hk : k < 2^m) :
    ifft m (repack m h) k = ifft (m+1) h (2*k) + Complex.I * ifft (m+1) h (2*k+1) := by
  let x (i : ℕ) := (ifft (m+1) h i).re
  have samples (i : ℕ) (hi : i < 2^(m+1)) : (x i : ℂ) = ifft (m+1) h i := by
    have z := congrArg Complex.im (sym.real i hi)
    rw [Complex.conj_im] at z
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      linarith
  have spectrum (i : ℕ) (hi : i < 2^(m+1)) :
      dft (m+1) (fun j => x j) i = h i := by
    rw [← fft_eq_dft _ _ _ hi, fft_congr samples _ hi, fft_ifft _ _ _ hi]
  have eq (i : ℕ) (hi : i < 2^m) :
      repack m h i = repack m (dft (m+1) (fun j => x j)) i := by
    simp only [repack, spectrum i (by rw [pow_succ]; omega),
      spectrum (2^m-i) (by rw [pow_succ]; omega)]
  rw [ifft_congr eq k hk, real_roundtrip m x k hk,
    samples _ (by rw [pow_succ]; omega), samples _ (by rw [pow_succ]; omega)]

#print axioms reflect_hermitian
#print axioms Hermitian.inverse

end Library.Numerics.Fourier.Fft.Exact
