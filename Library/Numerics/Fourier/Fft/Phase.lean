module

public import Library.Numerics.Fourier.Fft.Product

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Exact

noncomputable def root (n j : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / n)

theorem root_arg (n j : ℕ) :
    -2 * (Real.pi : ℂ) * Complex.I * j / n = ((-(2 * Real.pi * j / n) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

theorem root_norm (n j : ℕ) : ‖root n j‖ = 1 := by
  rw [root, root_arg, Complex.norm_exp_ofReal_mul_I]

theorem root_pow (n j : ℕ) : root n 1 ^ j = root n j := by
  rw [root, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem root_period {n : ℕ} (hn : 0 < n) : root n 1 ^ n = 1 := by
  rw [root_pow, root, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0),
    neg_mul, neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem root_mod {n : ℕ} (hn : 0 < n) (j : ℕ) : root n (j % n) = root n j := by
  conv => rhs; rw [← Nat.mod_add_div j n]
  rw [← root_pow, ← root_pow n (j % n + _), pow_add, pow_mul, root_period hn, one_pow, mul_one]

theorem root_reverse {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    conj (root n (n - k)) = root n k := by
  have h : root n (n - k) * root n k = 1 := by
    rw [← root_pow, ← root_pow n k, ← pow_add, Nat.sub_add_cancel hk, root_period hn]
  have h' : conj (root n (n - k)) * root n (n - k) = 1 := by
    rw [Complex.conj_mul', root_norm, Complex.ofReal_one, one_pow]
  rw [← mul_one (conj _), ← h, ← mul_assoc, h', one_mul]

theorem chirp_root (n j : ℕ) : chirp n j = root (2*n) (j*j) := by
  rw [chirp, root]
  congr 1
  push_cast
  rw [div_mul_eq_div_div]
  ring

theorem kernel_chirp (n N t : ℕ) :
    kernel n N t = conj (chirp n (if t < n then t else N - t)) := by
  rw [kernel, chirp, ← Complex.exp_conj]
  split <;> simp

end Exact

namespace Phase

/-- Reflect the angle into the first half-turn before converting to binary64. -/
def turn (inv half : Array UInt64) (n j : UInt64) : Float × Float :=
  let t := j % n
  let low := decide (2 * t ≤ n)
  let k := if low then t else n - t
  let p := twiddleWith inv half n k
  (p.1, if low then -p.2 else p.2)

open Library.Numerics.Float64.Trig (invPi halfPi)

theorem first {n k : UInt64} (hn : 0 < n.toNat) (hs : n.toNat ≤ 2 ^ 53)
    (hk : 2 * k.toNat ≤ n.toNat) :
    let p := twiddleWith invPi halfPi n k
    PairApprox (p.1, -p.2) (Exact.root n.toNat k.toNat) (22 / 2 ^ 53) := by
  obtain ⟨fc, fs, c, s⟩ := Fourier.twiddle_half n k hn hk hs
  have r : FApprox (twiddle n k).1 (Exact.root n.toNat k.toNat).re (15 / 2 ^ 53) := by
    rw [Exact.root, Exact.root_arg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact ⟨fc, c⟩
  have i : FApprox (twiddle n k).2 (-(Exact.root n.toNat k.toNat).im) (15 / 2 ^ 53) := by
    rw [Exact.root, Exact.root_arg, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
    exact ⟨fs, s⟩
  obtain ⟨f, e⟩ := neg_value (twiddle n k).2 fs
  refine ⟨fc, f, ?_⟩
  change ‖cpx (twiddle n k).1 (-(twiddle n k).2) - _‖ ≤ _
  rw [cpx, e]
  exact factor_norm r i (by norm_num) (by norm_num)

theorem approx (n j : UInt64) (hn : 0 < n.toNat) (hs : n.toNat ≤ 2 ^ 53) :
    PairApprox (turn invPi halfPi n j) (Exact.root n.toNat j.toNat) (22 / 2 ^ 53) := by
  let t := j % n
  have tlt : t.toNat < n.toNat := by rw [show t = j % n from rfl, UInt64.toNat_mod]; exact Nat.mod_lt _ hn
  have eq : (2 * t).toNat = 2 * t.toNat := by
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt (by change 2 * t.toNat < 2 ^ 64; omega)
  rw [← Exact.root_mod hn j.toNat, ← UInt64.toNat_mod]
  by_cases h : 2 * t ≤ n
  · have bound := UInt64.le_iff_toNat_le.mp h
    rw [eq] at bound
    simp only [turn, show j % n = t from rfl, h]
    exact first hn hs bound
  · have bound : 2 * (n - t).toNat ≤ n.toNat := by
      rw [UInt64.le_iff_toNat_le, eq] at h
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr tlt.le)]
      omega
    obtain ⟨fc, fs, r⟩ := first hn hs bound
    let p := twiddle n (n - t)
    have pos := (Fourier.twiddle_half n (n - t) hn bound hs).2.1
    have e : cpx p.1 p.2 = conj (cpx p.1 (-p.2)) := by
      apply Complex.ext
      · rfl
      · rw [cpx_im, Complex.conj_im, cpx_im, (neg_value _ pos).2, neg_neg]
    simp only [turn, show j % n = t from rfl, h]
    refine ⟨fc, pos, ?_⟩
    change ‖cpx p.1 p.2 - Exact.root n.toNat t.toNat‖ ≤ _
    change ‖cpx p.1 (-p.2) - Exact.root n.toNat (n - t).toNat‖ ≤ _ at r
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr tlt.le)] at r
    rw [e, ← Exact.root_reverse hn tlt.le, ← map_sub, Complex.norm_conj]
    exact r

theorem chirp_approx {n j : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 28) (hj : j ≤ 2 ^ 28) :
    PairApprox (turn invPi halfPi (2 * UInt64.ofNat n) (UInt64.ofNat j * UInt64.ofNat j))
      (Exact.chirp n j) (22 / 2 ^ 53) := by
  have dn : (2 * UInt64.ofNat n).toNat = 2 * n := by
    rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by change 2 * n < 2 ^ 64; omega)
  have sq : (UInt64.ofNat j * UInt64.ofNat j).toNat = j * j := by
    rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    have h := Nat.mul_le_mul hj hj
    exact Nat.mod_eq_of_lt (by omega)
  rw [Exact.chirp_root, ← dn, ← sq]
  exact approx _ _ (by omega) (by omega)

#print axioms approx
#print axioms chirp_approx

end Phase

end Library.Numerics.Fourier.Fft
