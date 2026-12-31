module

public import Library.Numerics.Fourier.Fft.Vector
public import Library.Numerics.Fourier.Fft.BatchRound
public import Library.Numerics.Fourier.Fft.InverseBatchMaster

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

theorem Exact.inverse_axes (a b : ℕ) (x : ℕ → ℕ → ℂ) {p q : ℕ} (hp : p < 2^a) (hq : q < 2^b) :
    ifft a (fun i => ifft b (x i) q) p = ifft2 a b x p q := by
  unfold ifft2
  simp_rw [ifft_eq_idft _ _ _ hp, ifft_eq_idft _ _ _ hq, idft, sum_div, sum_mul, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

namespace Rectangle

def inverseColumns (h w : UInt64) (xs : Array Float) := transpose h w (ifftBatch w xs)

def backward (h w : UInt64) (xs : Array Float) :=
  inverseColumns w h (inverseColumns h w xs)

theorem inverse_column {xs : Array Float} {h m i j : ℕ} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m * h) (hs : xs.size < 2 ^ 62)
    (ok : accepted xs m h) (hi : i < h) (hj : j < 2 ^ m) :
    ∀ c < 2, (blockOf (inverseColumns (UInt64.ofNat h) (UInt64.ofNat (2 ^ m)) xs) h j)[2*i+c]! =
      (ifft (blockOf xs (2 ^ m) i))[2*j+c]! := by
  have su := (ifftBatch_get xs m h (by omega) sz hs (by omega) ok).1
  intro c hc
  rw [blockOf_get _ _ _ _ (by omega), inverseColumns, get (su.trans sz) (by omega) hi hj hc]
  exact ifftBatch_eq xs m h (by omega) sz hs ok i hi _ (by omega)

noncomputable def columnError (a b : ℕ) (M E : ℝ) :=
  (36 * b + 3) / 2 ^ 53 * (M + E) / 2 ^ b + 2 ^ a / 2 ^ 1071 + E / 2 ^ b

noncomputable def backwardBound (a b : ℕ) (M E : ℝ) :=
  backwardError a (M / 2 ^ b) (columnError a b M E)

theorem sum_rows {a b : ℕ} {u v : ℕ → ℝ} {M E : ℝ}
    (m : ∑ i ∈ range (2 ^ a), u i ≤ M) (e : ∑ i ∈ range (2 ^ a), v i ≤ E) :
    ∑ i ∈ range (2 ^ a), backwardError b (u i) (v i) ≤ columnError a b M E := by
  simp only [backwardError, columnError, sum_add_distrib, ← sum_div, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul]
  push_cast
  rw [mul_one]
  exact add_le_add (add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add m e) (by positivity)) (by positivity)) _)
    (div_le_div_of_nonneg_right e (by positivity))

theorem inverse_input {xs : Array Float} {a b q : ℕ} (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a) (hs : xs.size < 2 ^ 62) (ok : accepted xs b (2 ^ a))
    {x : ℕ → ℕ → ℂ} {u v : ℕ → ℝ} {M E : ℝ}
    (data : ∀ i < 2 ^ a, Total (blockOf xs (2 ^ b) i) (2 ^ b) (x i) (u i) (v i))
    (m : ∑ i ∈ range (2 ^ a), u i ≤ M) (e : ∑ i ∈ range (2 ^ a), v i ≤ E) (hq : q < 2 ^ b) :
    let y := inverseColumns (UInt64.ofNat (2 ^ a)) (UInt64.ofNat (2 ^ b)) xs
    Total (blockOf y (2 ^ a) q) (2 ^ a) (fun i => Exact.ifft b (x i) q)
      (M / 2 ^ b) (columnError a b M E) := by
  have row (i : ℕ) (hi : i < 2 ^ a) :=
    (data i hi).backward hb (single_ok sz hs ok hi)
  refine Total.of_points (d := fun i => backwardError b (u i) (v i)) (blockOf_size _ _ _)
    (fun i hi => move (inverse_column hb sz hs ok hi hq) ((row i hi).approx q hq)) ?_ (sum_rows m e)
  apply le_trans (sum_le_sum fun i hi => (row i (mem_range.mp hi)).norm q hq)
  rw [← sum_div]
  exact div_le_div_of_nonneg_right m (by positivity)

#print axioms inverse_input
#print axioms Exact.inverse_axes

end Rectangle

end Library.Numerics.Fourier.Fft
