module

public import Library.Numerics.Fourier.Fft.JoinTotal

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

open Library.Numerics.Float64.Trig (invPi halfPi)

@[inline] def length (z : Array Float) : UInt64 := z.size.toUInt64 / 2 - 1

def restoreWith (inv half : Array UInt64) (z : Array Float) : Array Float :=
  let len := z.size.toUInt64
  if 4 ≤ len && len ≤ 268435458 && len % 2 == 0 && massOk z 0 len then
    ifftWith inv half (rejoin inv half z (length z))
  else #[]

def restore (z : Array Float) : Array Float := restoreWith invPi halfPi z

noncomputable def restoreError (m : ℕ) (M E : ℝ) : ℝ :=
  backwardError m (2*M) (rejoinError m M E)

theorem test (z : Array Float) (hz : z.size < 2^64) :
    (4 ≤ z.size.toUInt64 && z.size.toUInt64 ≤ 268435458 && z.size.toUInt64 % 2 == 0 &&
      massOk z 0 z.size.toUInt64) = true ↔
    0 < (length z).toNat ∧ (length z).toNat ≤ 2^27 ∧ z.size = 2*((length z).toNat + 1) ∧
      massOk z 0 z.size.toUInt64 = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← UInt64.toNat_inj,
    UInt64.le_iff_toNat_le, UInt64.toNat_mod, length, UInt64.toNat_sub, UInt64.toNat_div,
    size_toUInt64 z hz, UInt64.reduceToNat]
  constructor
  · rintro ⟨⟨⟨lo, hi⟩, even⟩, ok⟩
    exact ⟨by omega, by omega, by omega, ok⟩
  · rintro ⟨lo, hi, size, ok⟩
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, ok⟩

theorem accepted {z : Array Float} {m : ℕ} (hm : m < 28) (sz : z.size = 2*(2^m+1))
    (ok : massOk z 0 z.size.toUInt64 = true) :
    (length z).toNat = 2^m ∧ restore z = ifft (rejoin invPi halfPi z (length z)) := by
  have hp : 2^m ≤ 2^27 := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < 2^m := by positivity
  have hz : z.size < 2^64 := by omega
  have eq : (length z).toNat = 2^m := by
    simp only [length, UInt64.toNat_sub, UInt64.toNat_div, size_toUInt64 z hz, UInt64.reduceToNat]
    omega
  refine ⟨eq, ?_⟩
  simp only [restore, restoreWith, ite_eq_left ((test z hz).mpr ⟨by omega, by omega, by omega, ok⟩)]
  rfl

theorem rejoin_safe {m : ℕ} (hm : m < 28) {M E : ℝ}
    (mass : M ≤ 2^996) (eps : 2^m * E ≤ 2^995) :
    2*M + rejoinError m M E ≤ 2^998 := by
  have hp : (2 : ℝ)^m ≤ 2^27 := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold rejoinError
  linarith

/-- A half spectrum with bounded total magnitude and a uniform input error
passes both mass tests and yields the inverse of its packed spectrum. -/
theorem restore_complete {m : ℕ} {z : Array Float} {h : ℕ → ℂ} {M E : ℝ}
    (hm : m < 28) (sz : z.size = 2*(2^m+1)) (hw : ∀ k ≤ 2^m, ApproxAt z k (h k) E)
    (mass : ∑ k ∈ range (2^m+1), ‖h k‖ ≤ M) (small : M ≤ 2^996) (eps : 2^m * E ≤ 2^995) :
    Uniform (restore z) (2^m) (Exact.ifft m (Exact.repack m h))
      (2*M / 2^m) (restoreError m M E) := by
  have hp : 2^m < 2^28 := Nat.pow_lt_pow_right (by decide) hm
  have ep := (norm_nonneg _).trans (hw 0 (Nat.zero_le _)).error
  have eb := (show E ≤ 2^m * E from le_mul_of_one_le_left ep (one_le_pow₀ (by norm_num))).trans eps
  have sizes : ∑ _k ∈ range (2^m+1), E ≤ 2^997 := by
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    linarith
  have zt : Total z (2^m+1) h M (2^997) :=
    Total.of_points (d := fun _ => E) sz (fun j hj => hw j (by omega)) mass sizes
  have ok := Rectangle.accept_length z (by omega) sz zt.fin (zt.computed.trans (by linarith))
  obtain ⟨len, eq⟩ := accepted hm sz ok
  have result := rejoin_total hm hw mass (by linarith) (by linarith) len
  have t := result.backward hm.le (result.accept hm.le (rejoin_safe hm small eps))
  rw [eq]
  exact t

#print axioms restore_complete

end Packed

end Library.Numerics.Fourier.Fft
