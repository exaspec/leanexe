module

public import Library.Numerics.Fourier.Fft.ChirpError

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Bluestein

open Library.Numerics.Float64.Trig (invPi halfPi)

theorem read {j : ℕ} (hj : j < 2 ^ 62) (xs : Array Float) :
    readPair xs (UInt64.ofNat j) = (xs[2*j]!, xs[2*j+1]!) := by
  simp only [readPair, UInt64.toNat_add, UInt64.toNat_mul, toNat_ofNat_lt (by omega : j < 2 ^ 64),
    UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (show 2 * j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 * j + 1 < 2 ^ 64 by omega)]

theorem of_pairs {n : ℕ} {f : UInt64 → Float × Float} (hn : n < 2 ^ 62)
    {k : ℕ} (hk : k < n) {x : ℂ} {E : ℝ} (h : PairApprox (f (UInt64.ofNat k)) x E) :
    ApproxAt (buildPairs (UInt64.ofNat n) f) k x E :=
  pairs_approx (by rw [toNat_ofNat_lt (by omega)]; omega) f
    (by rw [toNat_ofNat_lt (by omega)]; exact hk) h

theorem length {n : ℕ} (hn : n < 2 ^ 62) (f : UInt64 → Float × Float) :
    (buildPairs (UInt64.ofNat n) f).size = 2 * n := by
  have h : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  exact (pairs (n := UInt64.ofNat n) (by omega) f).1.trans (by rw [h])

theorem table {n N : ℕ} (hn : 0 < n) (hs : n ≤ N) (hN : N ≤ 2 ^ 28) :
    Uniform (phases invPi halfPi (UInt64.ofNat n) (UInt64.ofNat N)) N
      (fun j => conj (Exact.kernel n N j)) 1 (22 / 2 ^ 53) := by
  unfold phases
  refine ⟨length (by omega) _, fun j _ => ?_, fun i hi => ?_⟩
  · rw [Complex.norm_conj, Exact.kernel_norm]
  · apply of_pairs (by omega) hi
    have hi' : (UInt64.ofNat i < UInt64.ofNat n) ↔ i < n := by
      rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    have sub : UInt64.ofNat N - UInt64.ofNat i = UInt64.ofNat (N-i) := by
      apply UInt64.toNat_inj.mp
      have ti : (UInt64.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
      have tn : (UInt64.ofNat N).toNat = N := toNat_ofNat_lt (by omega)
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), ti, tn,
        toNat_ofNat_lt (by omega)]
    rw [Exact.kernel_chirp, starRingEnd_self_apply]
    simp only [hi', sub]
    split <;> exact Phase.chirp_approx hn (by omega) (by omega)

theorem chirps {n N : ℕ} (hn : 0 < n) (hs : n ≤ N) (hN : N ≤ 2 ^ 28)
    {j : ℕ} (hj : j < n) :
    ApproxAt (phases invPi halfPi (UInt64.ofNat n) (UInt64.ofNat N)) j
      (Exact.chirp n j) (22 / 2 ^ 53) := by
  have h := (table hn hs hN).approx j (hj.trans_le hs)
  rwa [Exact.kernel_chirp, ite_eq_left hj, starRingEnd_self_apply] at h

theorem phase_spectrum {m n : ℕ} (hm : m ≤ 28) (hn : 0 < n) (hl : n ≤ 2 ^ m) :
    let p := phases invPi halfPi (UInt64.ofNat n) (UInt64.ofNat (2 ^ m))
    Uniform (ifft p) (2 ^ m) (Exact.ifft m (fun j => conj (Exact.kernel n (2 ^ m) j))) 1
      (kernelError m) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have t := (table hn hl hp).total
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_one] at t
  have he : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have u := t.backward hm (t.accept hm (by linarith))
  rw [div_self (by positivity : (2 : ℝ) ^ m ≠ 0), kernel_formula] at u
  exact u

theorem multiplied {n : ℕ} {u v : Array Float} (hn : n < 2 ^ 62)
    {j : ℕ} (hj : j < n) {x y : ℂ} {a b ea eb : ℝ}
    (hu : ApproxAt u j x ea) (hv : ApproxAt v j y eb)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (safe : (a + ea) * (b + eb) ≤ 2 ^ 1010) :
    ApproxAt (multiply (UInt64.ofNat n) u v) j (conj x * y) (productError a b ea eb) := by
  unfold multiply
  apply of_pairs hn hj
  simp only [read (by omega : j < 2 ^ 62)]
  exact hu.pair.conjugate.mul hv.pair (by rw [Complex.norm_conj]; exact hx) hy safe

#print axioms phase_spectrum
#print axioms multiplied

end Bluestein

end Library.Numerics.Fourier.Fft
