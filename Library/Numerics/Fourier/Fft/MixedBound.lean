module

public import Library.Numerics.Fourier.Fft.MixedData

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Mixed

open Library.Numerics.Float64.Trig (invPi halfPi)
open Bluestein (magnitude readPair)

theorem rows_size {xs : Array Float} {a b : ℕ} (sz : xs.size = 2 * (a*b)) (hs : a*b ≤ 2 ^ 28) :
    (Rectangle.transpose (UInt64.ofNat b) (UInt64.ofNat a) xs).size = 2 * b * a := by
  rw [Rectangle.size (by omega), sz, mul_comm a, mul_assoc]

theorem single_mass {xs : Array Float} {a b r : ℕ} (sz : xs.size = 2 * (a*b))
    (hs : a*b ≤ 2 ^ 28) (hr : r < a) :
    magnitude (rows xs a b r) b ≤ magnitude xs (a*b) := by
  rw [← masses sz hs]
  exact single_le_sum (fun _ _ => Bluestein.nonnegative _ _) (mem_range.mpr hr)

noncomputable def term (xs : Array Float) (a m k r : ℕ) :=
  Exact.fft m (fun i => sig xs (a*i+r)) (k % 2 ^ m) * Exact.root (a * 2 ^ m) (r*k)

theorem row_exact {xs : Array Float} {a m r : ℕ} (sz : xs.size = 2 * (a*2^m))
    (hs : a*2^m ≤ 2 ^ 28) (hr : r < a) (k : ℕ) :
    term xs a m k r = Exact.fft m (sig (rows xs a (2^m) r)) (k % 2 ^ m) *
      Exact.root (a * 2 ^ m) (r*k) := by
  have hk := Nat.mod_lt k (show 0 < 2 ^ m by positivity)
  rw [term, Exact.fft_eq_dft _ _ _ hk, Exact.fft_eq_dft _ _ _ hk,
    Exact.dft_congr m (sig (rows xs a (2^m) r)) (fun i => sig xs (a*i+r))
      (fun _ => sample sz hs hr)]

theorem term_bound {xs : Array Float} {a m r : ℕ} (sz : xs.size = 2 * (a*2^m))
    (hs : a*2^m ≤ 2 ^ 28) (hr : r < a) (k : ℕ) :
    ‖term xs a m k r‖ ≤ magnitude (rows xs a (2^m) r) (2^m) := by
  rw [row_exact sz hs hr, norm_mul, Exact.root_norm, mul_one]
  exact Exact.fft_norm _ _ _ (Nat.mod_lt _ (by positivity))

theorem term_approx {xs : Array Float} {a m r k : ℕ} (hm : m ≤ 28) (sz : xs.size = 2 * (a*2^m))
    (hs : a*2^m ≤ 2 ^ 28) (hr : r < a) (hk : k < a*2^m)
    (bound : magnitude xs (a*2^m) ≤ 2 ^ 1000)
    (ok : Rectangle.accepted (Rectangle.transpose (UInt64.ofNat (2^m)) (UInt64.ofNat a) xs) m a) :
    let b := UInt64.ofNat (2 ^ m)
    let n := UInt64.ofNat (a*2^m)
    let ys := fftBatch b (Rectangle.transpose b (UInt64.ofNat a) xs)
    PairApprox (complexProduct (readPair ys (UInt64.ofNat r * b + UInt64.ofNat k % b))
      (readPair (roots invPi halfPi n) (UInt64.ofNat r * UInt64.ofNat k % n)))
      (term xs a m k r) (productBound m (magnitude (rows xs a (2^m) r) (2^m))) := by
  have hsz := rows_size sz hs
  have hfit : (Rectangle.transpose (UInt64.ofNat (2^m)) (UInt64.ofNat a) xs).size < 2 ^ 62 := by
    rw [hsz, mul_assoc, mul_comm (2^m)]
    omega
  have hp : a ≤ a*2^m := Nat.le_mul_of_pos_right _ (by positivity)
  have h := fft_radius (rows xs a (2^m) r) m (blockOf_size _ _ _) hm
    (Rectangle.single_ok hsz hfit ok hr) _ (Nat.mod_lt k (by positivity))
  have hroot := lookup (by omega) hs (hr.trans_le hp) hk
  have hmass := (single_mass sz hs hr).trans bound
  dsimp only
  rw [row_read (by omega) (by positivity) hs hr hk, Rectangle.forward_block hm hsz hfit ok r hr,
    row_exact sz hs hr]
  apply PairApprox.mono _ (local_bound (xs := rows xs a (2^m) r) hm)
  apply PairApprox.mul h.pair hroot (Exact.fft_norm _ _ _ (Nat.mod_lt _ (by positivity)))
    (Exact.root_norm _ _).le
  have hE := radius_le (xs := rows xs a (2^m) r) hm hmass
  unfold magnitude at hmass
  linarith

theorem product_total {xs : Array Float} {a m : ℕ} (sz : xs.size = 2 * (a*2^m))
    (hs : a*2^m ≤ 2 ^ 28) :
    ∑ r ∈ range a, productBound m (magnitude (rows xs a (2^m) r) (2^m)) =
      totalError a m (magnitude xs (a*2^m)) := by
  unfold productBound totalError
  rw [sum_add_distrib, ← mul_sum, masses sz hs, sum_const, card_range, nsmul_eq_mul]

theorem combine_result {xs : Array Float} {a m : ℕ} (ha : 0 < a) (hm : m ≤ 28)
    (sz : xs.size = 2 * (a*2^m)) (hs : a*2^m ≤ 2 ^ 28) (bound : magnitude xs (a*2^m) ≤ 2 ^ 1000)
    (ok : Rectangle.accepted (Rectangle.transpose (UInt64.ofNat (2^m)) (UInt64.ofNat a) xs) m a) :
    let b := UInt64.ofNat (2 ^ m)
    let ys := fftBatch b (Rectangle.transpose b (UInt64.ofNat a) xs)
    Uniform (combine (UInt64.ofNat a) b ys (roots invPi halfPi (UInt64.ofNat a * b))) (a*2^m)
      (Exact.transform (a*2^m) (sig xs)) (magnitude xs (a*2^m)) (error a m (magnitude xs (a*2^m))) := by
  have h1 : a ≤ a*2^m := Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : 2^m ≤ a*2^m := Nat.le_mul_of_pos_left _ ha
  have ta : (UInt64.ofNat a).toNat = a := toNat_ofNat_lt (by omega)
  have prod : UInt64.ofNat a * UInt64.ofNat (2^m) = UInt64.ofNat (a*2^m) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, ta, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega),
      toNat_ofNat_lt (by omega)]
  let f := fun r => magnitude (rows xs a (2^m) r) (2^m)
  have hmass : ∑ r ∈ range a, f r = magnitude xs (a*2^m) := masses sz hs
  have cap := safe (show a ≤ 2 ^ 28 by omega) hm (Bluestein.nonnegative _ _) bound
  dsimp only [combine]
  rw [prod]
  refine ⟨Bluestein.length (by omega) _, fun k _ => ?_, fun k hk => ?_⟩
  · rw [Exact.mixed ha]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun _ hr =>
      term_bound sz hs (mem_range.mp hr) k).trans hmass.le)
  · rw [Exact.mixed ha]
    apply Bluestein.of_pairs (by omega) hk
    apply accumulate_approx a (by omega) _ (term xs a m k) f (fun r => productBound m (f r))
      (fun r hr => term_bound sz hs hr k) _ hmass.le (product_total sz hs).le cap
    exact fun _ hr => term_approx hm sz hs hr hk bound ok

#print axioms combine_result
#print axioms term_approx
#print axioms product_total

end Mixed

end Library.Numerics.Fourier.Fft
