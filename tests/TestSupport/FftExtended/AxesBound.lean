module

public import Library.Numerics.Fourier.Fft.RoundAxes
public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.Axes

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open LeanExe.Dialect

theorem fftBatch_le (xs : Array Float) (hs : xs.size < 2 ^ 62) {m : ℕ} (hm : m ≤ 28) :
    (fftBatch (UInt64.ofNat (2^m)) xs).size ≤ xs.size := by
  by_cases h : fftBatch (UInt64.ofNat (2^m)) xs = #[]
  · simp [h]
  obtain ⟨j, b, e, sz, hb, ok⟩ := fftBatchWith_nonempty _ _ _ xs hs h
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  rw [toNat_ofNat_lt (by omega)] at e
  have : m = j := Nat.pow_right_injective le_rfl e
  subst j
  exact (fftBatch_get xs m b (by omega) sz hs hb ok).1.le

theorem ifftBatch_le (xs : Array Float) (hs : xs.size < 2 ^ 62) {m : ℕ} (hm : m ≤ 28) :
    (ifftBatch (UInt64.ofNat (2^m)) xs).size ≤ xs.size := by
  by_cases h : ifftBatch (UInt64.ofNat (2^m)) xs = #[]
  · simp [h]
  obtain ⟨j, b, e, sz, hb, ok⟩ := ifftBatchWith_nonempty _ _ _ xs hs h
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  rw [toNat_ofNat_lt (by omega)] at e
  have : m = j := Nat.pow_right_injective le_rfl e
  subst j
  exact (ifftBatch_get xs m b (by omega) sz hs hb ok).1.le

theorem axis_shape (xs : Array Float) {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a) :
    (UInt64.ofNat a < 29 && UInt64.ofNat b < 29 &&
      xs.size.toUInt64 == 2 * UInt64.ofNat (2 ^ b) * UInt64.ofNat (2 ^ a)) = true := by
  have hs := Rectangle.fits ha hb sz
  have pa := Partition.powSize (m := a) (by omega)
  have pb := Partition.powSize (m := b) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
    toNat_ofNat_lt (show a < 2 ^ 64 by omega), toNat_ofNat_lt (show b < 2 ^ 64 by omega), beq_iff_eq]
  refine ⟨⟨by omega, by omega⟩, UInt64.toNat_inj.mp ?_⟩
  rw [size_toUInt64 xs (by omega), UInt64.toNat_mul, pb.2.2, pa.1, ← sz, Nat.mod_eq_of_lt (by omega)]

theorem axis_eq (xs : Array Float) {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a) :
    let u := UInt64.ofNat a
    let v := UInt64.ofNat b
    let h := UInt64.ofNat (2 ^ a)
    let w := UInt64.ofNat (2 ^ b)
    rectangle xs u v = Rectangle.both h w xs ∧ rowsCols xs u v = Rectangle.both h w xs ∧
    undoRows xs u v = Rectangle.backward h w xs := by
  have hs := Rectangle.fits ha hb sz
  have hf := fftBatch_le xs hs hb
  have hi := ifftBatch_le xs hs hb
  simp only [rectangle, rowsCols, undoRows, rectangleWith, rowsColsWith, undoRowsWith,
    one_shiftLeft a (by omega), one_shiftLeft b (by omega), axis_shape xs ha hb sz, ite_true]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Partition.forward_eq _ _ _ _ hs, Partition.forward_eq _ _ _ _ (by
      rw [Rectangle.size (by exact (hf.trans_lt hs).trans (by norm_num : 2^62 < (2:ℕ)^64))]
      exact hf.trans_lt hs)]
    rfl
  · rw [Partition.inverse_eq _ _ _ _ hs, Partition.inverse_eq _ _ _ _ (by
      rw [Rectangle.size (by exact (hi.trans_lt hs).trans (by norm_num : 2^62 < (2:ℕ)^64))]
      exact hi.trans_lt hs)]
    rfl

theorem axis_cost (xs : Array Float) (hs : xs.size < 2^62) {m : ℕ} (hm : m ≤ 28) :
    axes.fftBatchWith.bound (invPi, halfPi, UInt64.ofNat (2^m), xs) ≤
      8 * xs.size + 40 * 2^m + 224 := by
  have hp := Partition.powSize (m := m) (by omega)
  simp only [axes.fftBatchWith.bound_eq, Verified.blockCost_eq, hp.2.1, hp.2.2,
    size_toUInt64 xs (by omega), UInt64.toNat_zero]
  split <;> omega

theorem all_cost (xs : Array Float) (hs : xs.size < 2^62) {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (run : UInt64 → Array Float → Array Float)
    (le : ∀ (x : Array Float), x.size < 2^62 → ∀ {m}, m ≤ 28 →
      (run (UInt64.ofNat (2^m)) x).size ≤ x.size) :
    let h := UInt64.ofNat (2 ^ a)
    let w := UInt64.ofNat (2 ^ b)
    let y := run w xs
    let z := Rectangle.transpose h w y
    axes.fftBatchWith.bound (invPi, halfPi, w, xs) + axes.transpose.bound (h,w,y) +
      (axes.fftBatchWith.bound (invPi, halfPi, h, z) + axes.transpose.bound (w,h,run h z)) ≤
        32 * xs.size + 40 * (2^a + 2^b) + 560 := by
  have s := le xs hs hb
  let h := UInt64.ofNat (2^a)
  let w := UInt64.ofNat (2^b)
  let y := run w xs
  let z := Rectangle.transpose h w y
  have sy : y.size ≤ xs.size := s
  have sz : z.size ≤ xs.size := by unfold z; rw [Rectangle.size (by omega)]; exact sy
  have sr : (run h z).size ≤ z.size := le z (by omega) ha
  have f := axis_cost xs hs hb
  have g := axis_cost z (by omega) ha
  dsimp only
  rw [axes.transpose.bound_eq, axes.transpose.bound_eq, Verified.blockCost_eq,
    Verified.blockCost_eq, size_toUInt64 y (by omega), size_toUInt64 (run h z) (by omega)]
  dsimp only [h,w,y,z] at *
  omega

#print axioms axis_eq
#print axioms all_cost

end Library.Numerics.Fourier.Fft.Extended
