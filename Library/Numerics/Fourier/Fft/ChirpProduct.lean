module

public import Library.Numerics.Fourier.Fft.ChirpData

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Bluestein

open Library.Numerics.Float64.Trig (invPi halfPi)

noncomputable def magnitude (xs : Array Float) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, ‖sig xs j‖

theorem nonnegative (xs : Array Float) (n : ℕ) : 0 ≤ magnitude xs n :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem signal {xs : Array Float} {m n : ℕ} (hm : m ≤ 28) (hn : 0 < n) (hl : n ≤ 2 ^ m)
    (fin : ∀ v ∈ xs, Finite v.toBits) (safe : magnitude xs n ≤ 2 ^ 1000) :
    let p := phases invPi halfPi (UInt64.ofNat n) (UInt64.ofNat (2 ^ m))
    Total (premultiply (UInt64.ofNat n) (UInt64.ofNat (2 ^ m)) xs p)
      (2 ^ m) (Exact.padded n (sig xs)) (magnitude xs n) (inputError m (magnitude xs n)) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  let x := Exact.padded n (sig xs)
  have e := Exact.padded_mass hl (sig xs)
  let d := fun j => 31 / 2 ^ 53 * ‖x j‖ + 1 / 2 ^ 1072
  refine Total.of_points (d := d) (length (by omega) _) ?_ e.le ?_
  · intro j hj
    unfold premultiply
    apply of_pairs (by omega) hj
    have test : (UInt64.ofNat j < UInt64.ofNat n) ↔ j < n := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    by_cases h : j < n
    · have le : ‖sig xs j‖ ≤ 2 ^ 1000 :=
        (single_le_sum (f := fun i => ‖sig xs i‖) (fun _ _ => norm_nonneg _) (mem_range.mpr h)).trans safe
      have q : PairApprox (xs[2*j]!, xs[2*j+1]!) (sig xs j) 0 :=
        PairApprox.exact_pair _ _ (Reductions.Binary64.finite_get _ fin _)
          (Reductions.Binary64.finite_get _ fin _)
      have t := (chirps hn hl hp h).pair
      simp only [test, h, ↓reduceIte, read (by omega : j < 2 ^ 62), d, x, Exact.padded, norm_mul,
        Exact.chirp_norm, mul_one]
      apply (q.mul t le_rfl (Exact.chirp_norm _ _).le (by linarith)).mono
      unfold productError
      linarith [norm_nonneg (sig xs j)]
    · simp only [test, h, ↓reduceIte, d, x, Exact.padded]
      exact PairApprox.zero.mono (by positivity)
  · simp only [d, x, sum_add_distrib, ← mul_sum, e, sum_const, card_range,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inputError, magnitude]
    exact le_of_eq (by ring)

theorem spectral {m n : ℕ} {x : ℕ → ℂ} {u v : Array Float} {M : ℝ} (hm : m ≤ 28)
    (pos : 0 ≤ M) (safe : M ≤ 2 ^ 1000)
    (hu : Uniform u (2 ^ m) (Exact.fft m (Exact.padded n x)) M
      (forwardError m M (inputError m M)))
    (hv : Uniform v (2 ^ m) (Exact.ifft m (fun j => conj (Exact.kernel n (2 ^ m) j))) 1
      (kernelError m)) :
    Uniform (multiply (UInt64.ofNat (2 ^ m)) u v) (2 ^ m)
      (Exact.scaledProduct m (Exact.padded n x) (Exact.kernel n (2 ^ m)))
      M (spectrumError m M) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  refine ⟨length (by omega) _, fun j hj => ?_, fun j hj =>
    multiplied (by omega) hj (hu.approx j hj) (hv.approx j hj) (hu.norm j hj) (hv.norm j hj) ?_⟩
  · rw [Exact.scaledProduct, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (hu.norm j hj) (hv.norm j hj) (norm_nonneg _) pos).trans (by rw [mul_one])
  · have hu' := forward_small hm safe (first_error hm safe)
    have hv' := kernel_small hm
    have p : 0 ≤ kernelError m := by unfold kernelError; positivity
    refine (mul_le_mul (add_le_add safe hu') (add_le_add le_rfl hv') (by linarith) (by positivity)).trans ?_
    norm_num

theorem finish {m n : ℕ} {x : ℕ → ℂ} {w : Array Float} {M : ℝ}
    (hm : m ≤ 28) (hn : 0 < n) (pad : 2*n - 1 ≤ 2 ^ m)
    (bound : (∑ j ∈ range n, ‖x j‖) ≤ M) (safe : M ≤ 2 ^ 1000)
    (hw : ∀ j < 2 ^ m, ApproxAt w j (Exact.convolution m n x j) (convolutionError m M)) :
    let p := phases invPi halfPi (UInt64.ofNat n) (UInt64.ofNat (2 ^ m))
    Uniform (multiply (UInt64.ofNat n) w p) n (Exact.transform n x) M (error m M) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have hl : n ≤ 2 ^ m := by omega
  have pos : 0 ≤ M := (sum_nonneg fun _ _ => norm_nonneg _).trans bound
  have norm (j : ℕ) (hj : j < 2 ^ m) : ‖Exact.convolution m n x j‖ ≤ M :=
    (Exact.convolution_norm x hl hj).trans bound
  refine ⟨length (by omega) _, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← Exact.finish x pad hj, norm_mul, Complex.norm_conj, Exact.chirp_norm, mul_one]
    exact norm j (by omega)
  · rw [← Exact.finish x pad hj]
    exact multiplied (by omega) hj (hw j (by omega)) (chirps hn hl hp hj)
      (norm j (by omega)) (Exact.chirp_norm _ _).le (by linarith [convolution_small hm pos safe])

#print axioms signal
#print axioms spectral
#print axioms finish

end Bluestein

end Library.Numerics.Fourier.Fft
