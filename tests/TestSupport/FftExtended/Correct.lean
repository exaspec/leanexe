module

public import Library.Numerics.Fourier.Fft.PlanProof
public import Library.Numerics.Fourier.Fft.Extended.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Extended

open LeanExe.Dialect
open Library.Numerics.Float64.Trig (invPi halfPi)

theorem prepared {m : ℕ} (hm : m < 28) :
    Partition.Cached (prepare (UInt64.ofNat (2 ^ m))) m
      (Partition.phases invPi halfPi (UInt64.ofNat (2 ^ m))) := by
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have ht : UInt64.ofNat (2 ^ m) < 268435456 := by
    rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_lt (by omega)]
    exact hp
  rw [prepare, prepareWith, levels_pow _ (by omega), one_shiftLeft _ (by omega),
    ite_eq_left (by simp [ht])]
  exact Partition.cache_valid _ _ (by omega)

theorem half {m : ℕ} (hm : m < 62) (xs : Array Float) (size : xs.size = 2 * 2 ^ m) :
    xs.size.toUInt64 / 2 = UInt64.ofNat (2 ^ m) := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) hm
  apply UInt64.toNat.inj
  rw [half_size xs (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem groups (xs : Array Float) (hs : xs.size < 2 ^ 30) :
    grouped xs = fft xs ∧ unGrouped xs = ifft xs := by
  by_cases sh : ∃ m : ℕ, xs.size = 2 * 2 ^ m
  · obtain ⟨m, size⟩ := sh
    have hm : m < 62 := by
      by_contra! h
      have : 2 ^ 62 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
      omega
    simp only [grouped, groupWith, unGrouped, unGroupWith, fft, fftWith, ifft, ifftWith,
      half hm xs size, levels_pow m (by omega), Partition.core_eq _ _ _ hm, and_self]
  · push Not at sh
    simp only [grouped, groupWith, unGrouped, unGroupWith, fft, fftWith, ifft, ifftWith,
      rejects xs (by omega) sh, Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_self]

theorem plans (xs : Array Float) {m : ℕ} (hm : m < 28) (size : xs.size = 2 * 2 ^ m) :
    let p := prepare (UInt64.ofNat (2 ^ m))
    planned p xs = fft xs ∧ unPlanned p xs = ifft xs := by
  have hc := prepared hm
  have eq : (prepare (UInt64.ofNat (2 ^ m))).size.toUInt64 = xs.size.toUInt64 :=
    congrArg Nat.toUInt64 (hc.size.trans size.symm)
  simp only [planned, unPlanned, fft, fftWith, ifft, ifftWith, eq, beq_self_eq_true, Bool.and_true,
    half (by omega) xs size, levels_pow m (by omega), Partition.cachedCore_eq _ _ _ (by omega) hc,
    and_self]

#print axioms prepared
#print axioms groups
#print axioms plans

end Library.Numerics.Fourier.Fft.Extended
