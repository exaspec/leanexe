module

public import Library.Numerics.Fourier.Fft.Convolution
public import Library.Numerics.Fourier.Fft.Pairs

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Bluestein

open LeanExe.Dialect

theorem levels_eq (n : UInt64) (hn : n.toNat ≤ 2 ^ 28) :
    levels n = UInt64.ofNat (Nat.clog 2 n.toNat) := by
  have hm := Nat.clog_le_of_le_pow hn
  rw [← levels_pow _ (by omega)]
  unfold levels
  apply loop_congr
  intro k hk acc
  change k < 64 at hk
  rw [one_shiftLeft k hk]
  have h : UInt64.ofNat (2 ^ k) < n ↔ UInt64.ofNat (2 ^ k) < UInt64.ofNat (2 ^ Nat.clog 2 n.toNat) := by
    have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
    have hq : 2 ^ Nat.clog 2 n.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_ofNat_lt hp, toNat_ofNat_lt hq,
      Nat.pow_lt_pow_iff_right (by decide), Nat.lt_clog_iff_pow_lt (by decide)]
  simp only [h]

theorem pad {n : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 27) :
    let m := Nat.clog 2 (2 * n - 1)
    padding (UInt64.ofNat n) = UInt64.ofNat (2 ^ m) ∧ m ≤ 28 ∧ 2 * n - 1 ≤ 2 ^ m := by
  have hs' : 2 * n - 1 ≤ 2 ^ 28 := by omega
  have h : (2 * UInt64.ofNat n - 1).toNat = 2 * n - 1 := by
    have dn : (2 * UInt64.ofNat n).toNat = 2 * n := by
      rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
      exact Nat.mod_eq_of_lt (by change 2 * n < 2 ^ 64; omega)
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, dn]; change 1 ≤ 2*n; omega), dn]
    rfl
  have hm := Nat.clog_le_of_le_pow hs'
  dsimp only
  rw [padding, levels_eq _ (by omega), h, one_shiftLeft _ (by omega)]
  exact ⟨rfl, hm, Nat.le_pow_clog (by decide) _⟩

#print axioms pad

end Library.Numerics.Fourier.Fft.Bluestein
