module

public import Library.Numerics.Fourier.Fft.RoundRadius
public import Library.Numerics.Fourier.Fft.InverseBatch

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Rectangle

theorem accepted_iff {xs : Array Float} {m b : ℕ} (sz : xs.size = 2 * 2 ^ m * b)
    (hs : xs.size < 2 ^ 62) : accepted xs m b ↔
      ∀ i < b, massOk (blockOf xs (2 ^ m) i) 0 (blockOf xs (2 ^ m) i).size.toUInt64 = true := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have h := Nat.mul_le_mul_left (2 * 2 ^ m) hi
  rw [Nat.mul_succ] at h
  rw [massOk_block _ _ _ (by omega)]

theorem forward_block {xs : Array Float} {m b : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62) (ok : accepted xs m b)
    (i : ℕ) (hi : i < b) :
    blockOf (fftBatch (UInt64.ofNat (2 ^ m)) xs) (2 ^ m) i = fft (blockOf xs (2 ^ m) i) := by
  apply array_ext_get
  · rw [blockOf_size]
    exact (fftWith_size _ _ _ m (blockOf_size _ _ _) (by omega)
      ((accepted_iff sz hs).mp ok i hi)).symm
  · intro j hj
    rw [blockOf_size] at hj
    rw [blockOf_get _ _ _ _ hj, fftBatch_eq _ _ _ (by omega) sz hs ok i hi j hj]

theorem inverse_block {xs : Array Float} {m b : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62) (ok : accepted xs m b)
    (i : ℕ) (hi : i < b) :
    blockOf (ifftBatch (UInt64.ofNat (2 ^ m)) xs) (2 ^ m) i = ifft (blockOf xs (2 ^ m) i) := by
  apply array_ext_get
  · rw [blockOf_size]
    exact (ifftWith_size _ _ _ m (blockOf_size _ _ _) (by omega)
      ((accepted_iff sz hs).mp ok i hi)).symm
  · intro j hj
    rw [blockOf_size] at hj
    rw [blockOf_get _ _ _ _ hj, ifftBatch_eq _ _ _ (by omega) sz hs ok i hi j hj]

theorem batch_ready {xs : Array Float} {m b : ℕ} (hm : m ≤ 28) (hb : 0 < b)
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62) (fin : ∀ v ∈ xs, Finite v.toBits)
    (small : ∀ i < b, (∑ j ∈ range (2 ^ m), ‖sig (blockOf xs (2 ^ m) i) j‖) ≤ 2 ^ 970) :
    let y := fftBatch (UInt64.ofNat (2 ^ m)) xs
    accepted xs m b ∧ y.size = xs.size ∧ accepted y m b := by
  let n := UInt64.ofNat (2 ^ m)
  let y := fftBatch n xs
  have row (i : ℕ) : ∀ v ∈ blockOf xs (2 ^ m) i, Finite v.toBits := by
    apply forall_mem_of_get
    intro j hj
    rw [blockOf_size] at hj
    rw [zero_add, blockOf_get _ _ _ _ hj]
    exact Reductions.Binary64.finite_get _ fin _
  have ready (i : ℕ) (hi : i < b) :=
    roundtrip_ready _ _ (blockOf_size xs _ i) hm (row i) (small i hi)
  have ok : accepted xs m b := (accepted_iff sz hs).mpr fun i hi => (ready i hi).1
  have sy : y.size = xs.size := (fftBatch_get _ _ _ (by omega) sz hs hb ok).1
  have sy' := sy.trans sz
  have ys : y.size < 2 ^ 62 := by omega
  have back : accepted y m b := by
    apply (accepted_iff sy' ys).mpr
    intro i hi
    rw [show blockOf y (2 ^ m) i = _ from forward_block hm sz hs ok i hi]
    exact (ready i hi).2
  exact ⟨ok, sy, back⟩

/-- The error in each row depends only on that row, for any positive batch size. -/
theorem batch_roundtrip {xs : Array Float} {m b : ℕ} (hm : m ≤ 28) (hb : 0 < b)
    (sz : xs.size = 2 * 2 ^ m * b) (hs : xs.size < 2 ^ 62) (fin : ∀ v ∈ xs, Finite v.toBits)
    (small : ∀ i < b, (∑ j ∈ range (2 ^ m), ‖sig (blockOf xs (2 ^ m) i) j‖) ≤ 2 ^ 970) :
    let n := UInt64.ofNat (2 ^ m)
    let out := ifftBatch n (fftBatch n xs)
    out.size = xs.size ∧ ∀ i < b, ∀ k < 2 ^ m,
      let x := blockOf xs (2 ^ m) i
      ApproxAt (blockOf out (2 ^ m) i) k (sig x k)
        ((72 * m + 4) / 2 ^ 53 * (∑ j ∈ range (2 ^ m), ‖sig x j‖) + 2 ^ m / 2 ^ 1070) := by
  let n := UInt64.ofNat (2 ^ m)
  let y := fftBatch n xs
  obtain ⟨ok, sy, back⟩ := batch_ready hm hb sz hs fin small
  have sy' : y.size = 2 * 2 ^ m * b := sy.trans sz
  have ys : y.size < 2 ^ 62 := lt_of_eq_of_lt sy hs
  refine ⟨(ifftBatch_get _ _ _ (by omega) sy' ys hb back).1.trans sy, ?_⟩
  intro i hi k hk
  rw [inverse_block hm sy' ys back i hi,
    show blockOf y (2 ^ m) i = _ from forward_block hm sz hs ok i hi]
  have accept := (accepted_iff sy' ys).mp back i hi
  rw [show blockOf y (2 ^ m) i = _ from forward_block hm sz hs ok i hi] at accept
  exact roundtrip_radius _ _ (blockOf_size xs _ i) hm ((accepted_iff sz hs).mp ok i hi) accept k hk

#print axioms batch_ready
#print axioms batch_roundtrip

end Rectangle

end Library.Numerics.Fourier.Fft
