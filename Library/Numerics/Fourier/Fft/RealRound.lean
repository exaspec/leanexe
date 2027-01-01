module

public import Library.Numerics.Fourier.Fft.RestoreSound

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

open Library.Numerics.Float64.Trig (invPi halfPi)

noncomputable def sampleMass (xs : Array Float) : ℝ :=
  ∑ i ∈ range xs.size, |samples xs i|

theorem bound_le {xs : Array Float} {m : ℕ} (hm : m < 28)
    (hmass : partMass xs m 0 + partMass xs m 1 ≤ 2^1000) :
    bound xs m ≤ 2^962 := by
  have hr := radius_bound hm.le hmass
  have pos : 0 ≤ partMass xs m 0 := sum_nonneg fun _ _ => abs_nonneg _
  unfold bound rotationError error halfError
  linarith

theorem spectrum_mass {xs : Array Float} {m : ℕ} (sz : xs.size = 2*2^m) :
    ∑ i ∈ range (2^m+1), ‖Exact.dft (m+1) (fun j => samples xs j) i‖ ≤
      (2^m+1) * sampleMass xs := by
  have pt (i : ℕ) (hi : i ∈ range (2^m+1)) :
      ‖Exact.dft (m+1) (fun j => samples xs j) i‖ ≤ sampleMass xs := by
    have hp : 0 < 2^m := by positivity
    have lt : i < 2^(m+1) := by rw [pow_succ]; rw [mem_range] at hi; omega
    rw [← Exact.fft_eq_dft _ _ _ lt]
    apply (Exact.fft_norm _ _ _ lt).trans
    simp only [sampleMass, sz, pow_succ', Complex.norm_real, Real.norm_eq_abs, le_refl]
  simpa using sum_le_sum pt

/-- The inverse accepts the recovered bins and returns consecutive pairs of
the original real signal within the composed error. -/
theorem roundtrip {xs : Array Float} {m : ℕ} (hm : m < 28) (sz : xs.size = 2*2^m)
    (fin : ∀ v ∈ xs, Finite v.toBits) (mass : 2^m * sampleMass xs ≤ 2^995) :
    let ys := restore (recover invPi halfPi (fft xs))
    ys.size = xs.size ∧ ∀ k < 2^m, ApproxAt ys k (sig xs k)
      (restoreError m ((2^m+1) * sampleMass xs) (bound xs m)) := by
  have pos : 0 ≤ sampleMass xs := sum_nonneg fun _ _ => abs_nonneg _
  have cap := (show sampleMass xs ≤ 2^m * sampleMass xs from
    le_mul_of_one_le_left pos (one_le_pow₀ (by norm_num))).trans mass
  have ok : massOk xs 0 xs.size.toUInt64 = true := by
    apply fft_accepts xs m sz (by omega) fin
    unfold sampleMass at cap
    rw [sz, Exact.sum_range_two_mul] at cap
    exact cap.trans (by norm_num)
  have hp : (2 : ℝ)^m ≤ 2^27 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb := bound_le hm (mass_bound hm.le sz ok)
  have eb : 2^m * bound xs m ≤ 2^995 := by
    apply (mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2^m by positivity)).trans
    linarith
  obtain ⟨len, bins⟩ := recover_approx hm sz ok
  have r := restore_complete hm len bins (spectrum_mass sz) (by linarith) eb
  exact ⟨r.size.trans sz.symm, fun k hk => by
    have result := r.approx k hk
    rw [Exact.real_roundtrip _ _ _ hk] at result
    rw [← input]
    exact result⟩

#print axioms roundtrip

end Packed

end Library.Numerics.Fourier.Fft
