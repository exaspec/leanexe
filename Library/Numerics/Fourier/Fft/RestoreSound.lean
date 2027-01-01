module

public import Library.Numerics.Fourier.Fft.Restore

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

open Library.Numerics.Float64.Trig (invPi halfPi)

noncomputable def binMass (z : Array Float) (m : ℕ) : ℝ :=
  ∑ i ∈ range (2^m+1), ‖sig z i‖

theorem restore_sound (z : Array Float) (hz : z.size < 2^64) (ne : restore z ≠ #[]) :
    ∃ m : ℕ, m < 28 ∧ z.size = 2*(2^m+1) ∧ (∀ v ∈ z, Finite v.toBits) ∧
      binMass z m ≤ 2^1000 ∧
      Uniform (restore z) (2^m) (Exact.ifft m (Exact.repack m (sig z)))
        (2 * binMass z m / 2^m) (restoreError m (binMass z m) 0) := by
  have pass : 0 < (length z).toNat ∧ (length z).toNat ≤ 2^27 ∧
      z.size = 2*((length z).toNat + 1) ∧ massOk z 0 z.size.toUInt64 = true :=
    (test z hz).mp (by
      by_contra no
      exact ne (by unfold restore restoreWith; exact ite_eq_right no))
  have out : restore z = ifft (rejoin invPi halfPi z (length z)) := by
    unfold restore restoreWith
    exact ite_eq_left ((test z hz).mpr pass)
  obtain ⟨_, cap, shape, ok⟩ := pass
  rw [out] at ne
  have len : (rejoin invPi halfPi z (length z)).size = 2 * (length z).toNat :=
    (pairs (n := length z) (by omega) _).1
  obtain ⟨⟨m, sz⟩, gm⟩ := ifftWith_nonempty _ _ _ (by omega) ne
  have hn : (length z).toNat = 2^m := by omega
  rw [hn] at cap
  have hm : m < 28 := Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap)
  rw [hn] at shape
  obtain ⟨fin, bound⟩ := Rectangle.accepted_length shape (by omega) ok
  refine ⟨m, hm, shape, fin, bound, ?_⟩
  have h (i : ℕ) (_ : i ≤ 2^m) : ApproxAt z i (sig z i) 0 :=
    ⟨Reductions.Binary64.finite_get _ fin _, Reductions.Binary64.finite_get _ fin _, by simp⟩
  have data := rejoin_total (M := binMass z m) hm h le_rfl bound (by norm_num) hn
  rw [out]
  exact data.backward hm.le gm

/-- The components are consecutive real samples of the inverse of the
Hermitian extension when the DC and Nyquist bins are real. -/
theorem real_samples {m : ℕ} {h : ℕ → ℂ} (zero : conj (h 0) = h 0)
    (last : conj (h (2^m)) = h (2^m)) (k : ℕ) (hk : k < 2^m) :
    let x := Exact.ifft (m+1) (Exact.reflectBins m h)
    Exact.ifft m (Exact.repack m h) k = x (2*k) + Complex.I * x (2*k+1) := by
  have e (i : ℕ) (hi : i < 2^m) :
      Exact.repack m h i = Exact.repack m (Exact.reflectBins m h) i := by
    simp only [Exact.repack, Exact.reflectBins, ite_eq_left hi.le, ite_eq_left (Nat.sub_le _ _)]
  exact (Exact.ifft_congr e k hk).trans ((Exact.reflect_hermitian m h zero last).inverse k hk)

theorem sample_error {m k : ℕ} {h : ℕ → ℂ} {y : Array Float} {E : ℝ}
    (zero : conj (h 0) = h 0) (last : conj (h (2^m)) = h (2^m)) (hk : k < 2^m)
    (approx : ApproxAt y k (Exact.ifft m (Exact.repack m h) k) E) :
    let x := Exact.ifft (m+1) (Exact.reflectBins m h)
    FApprox y[2*k]! (x (2*k)).re E ∧ FApprox y[2*k+1]! (x (2*k+1)).re E := by
  let x := Exact.ifft (m+1) (Exact.reflectBins m h)
  have pure_im (i : ℕ) (hi : i < 2^(m+1)) : (x i).im = 0 := by
    have t : conj (x i) = x i := (Exact.reflect_hermitian m h zero last).real i hi
    have z := congrArg Complex.im t
    rw [Complex.conj_im] at z
    linarith
  rw [real_samples zero last k hk] at approx
  have a := pure_im (2*k) (by rw [pow_succ]; omega)
  have b := pure_im (2*k+1) (by rw [pow_succ]; omega)
  unfold x at a b
  simpa only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, a, b, zero_mul, one_mul, sub_zero, add_zero, zero_add]
    using approx.coordinates

#print axioms sample_error
#print axioms restore_sound
#print axioms real_samples

end Packed

end Library.Numerics.Fourier.Fft
