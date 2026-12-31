module

public import Library.Numerics.Fourier.Fft.Rotation

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

noncomputable def samples (xs : Array Float) (i : ℕ) : ℝ := value xs[i]!.toBits

noncomputable def partMass (xs : Array Float) (m e : ℕ) : ℝ :=
  ∑ j ∈ range (2 ^ m), |samples xs (2 * j + e)|

noncomputable def bound (xs : Array Float) (m : ℕ) : ℝ :=
  let a := partMass xs m 0
  let b := partMass xs m 1
  let d := error (a + b) (radius xs m)
  rotationError a b d d

def bin (m : ℕ) (z : Array Float) (k e : ℕ) : Float × Float :=
  let l := Exact.lag (2 ^ m) 0 k
  let a := even z[2*k]! z[2*k+1]! z[2*l]! z[2*l+1]!
  let b := odd z[2*k]! z[2*k+1]! z[2*l]! z[2*l+1]!
  rotateAdd a b (table (m + 1))[k]! (e != 0)

theorem input (xs : Array Float) :
    Exact.pack (fun j => samples xs (2 * j)) (fun j => samples xs (2 * j + 1)) = sig xs := by
  funext j
  apply Complex.ext <;> simp [Exact.pack, sig, cpx_re, cpx_im, samples]

theorem mass_bound {xs : Array Float} {m : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m) (ok : massOk xs 0 xs.size.toUInt64 = true) :
    partMass xs m 0 + partMass xs m 1 ≤ 2 ^ 1000 := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have hok : massOk xs (UInt64.ofNat 0) (UInt64.ofNat xs.size) = true := by
    simpa [size_toUInt64 xs (by omega)] using ok
  have s := (massOk_sound xs 0 xs.size (by omega) (by omega) hok).2
  rw [sz, mass_pairs] at s
  simpa [partMass, samples, sum_add_distrib] using s

theorem safe {xs : Array Float} {m : ℕ} (hm : m ≤ 28)
    (hM : partMass xs m 0 + partMass xs m 1 ≤ 2 ^ 1000) :
    let M := partMass xs m 0 + partMass xs m 1
    let E := radius xs m
    let d := error M E
    M + E ≤ 2 ^ 1001 ∧ partMass xs m 0 + d + (partMass xs m 1 + d) ≤ 2 ^ 1001 := by
  have hu : (∑ j ∈ range (2 ^ m), ‖sig xs j‖) ≤ 2 ^ 1000 := by
    rw [← mass_total]
    apply (mass_total_le _ _).trans
    simpa [partMass, samples, sum_add_distrib] using hM
  have him : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hpow : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have hr : radius xs m ≤ 2 ^ 960 := by
    unfold radius
    refine le_trans (b := (28 : ℝ) * (36 / 2 ^ 53) * (2 ^ 1000) + 2 ^ 28 / 2 ^ 1072) ?_ (by norm_num)
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right him (by positivity))
      hu (by positivity) (by positivity)) (div_le_div_of_nonneg_right hpow (by positivity))
  dsimp only [error, halfError]
  constructor <;> linarith

/-- Forward DFT of real data from a half-length complex FFT.  The two halves
differ in the sign of the final butterfly. -/
theorem bin_approx {xs : Array Float} {m : ℕ} (hm : m + 1 ≤ 28)
    (sz : xs.size = 2 * 2 ^ m) (ok : massOk xs 0 xs.size.toUInt64 = true)
    (k : ℕ) (hk : k < 2 ^ m) (e : ℕ) (he : e < 2) :
    PairApprox (bin m (fft xs) k e)
      (Exact.dft (m+1) (fun i => samples xs i) (k + e * 2 ^ m)) (bound xs m) := by
  have small := safe (by omega : m ≤ 28) (mass_bound (by omega) sz ok)
  let x := fun j => samples xs (2 * j)
  let y := fun j => samples xs (2 * j + 1)
  have u : ∀ j < 2 ^ m, ApproxAt (fft xs) j (Exact.fft m (Exact.pack x y) j) (radius xs m) := by
    rw [show Exact.pack x y = sig xs from input xs]
    exact fft_radius _ _ sz (by omega) ok
  have v : ∑ j ∈ range (2 ^ m), ‖Exact.pack x y j‖ ≤ partMass xs m 0 + partMass xs m 1 := by
    rw [show Exact.pack x y = sig xs from input xs, ← mass_total]
    simpa [partMass, samples, sum_add_distrib] using mass_total_le xs m
  have r := spectra u v small.1 k hk
  have part (d : ℕ) : ‖Exact.fft m (fun j => samples xs (2 * j + d)) k‖ ≤ partMass xs m d := by
    apply (Exact.fft_norm _ _ _ hk).trans
    simp [partMass]
  have hk' : k + e * 2 ^ m < 2 ^ (m + 1) := by
    rw [pow_succ]; interval_cases e <;> simp <;> omega
  rw [← Exact.fft_eq_dft _ _ _ hk', Exact.split_fft _ _ _ hk',
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  exact rotateAdd_half r.1 r.2 (part 0) (part 1) small.2 hm hk e he

#print axioms bin_approx

end Packed

end Library.Numerics.Fourier.Fft
