module

public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.GeneralInverse

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open Bluestein LeanExe.Dialect

theorem any_bounds (inv halfPi : Array UInt64) (xs : Array Float) {m : ℕ}
    (hm : m ≤ 28) (size : xs.size = 2 * 2 ^ m) :
    dual.groupWith.bound (inv, halfPi, xs) ≤ 40 * 2 ^ m + 168 ∧
    dual.unGroupWith.bound (inv, halfPi, xs) ≤ 56 * 2 ^ m + 224 := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have q := Partition.powSize (m := m) (by omega)
  simp only [dual.groupWith.bound_eq, dual.unGroupWith.bound_eq,
    dual.coreWith.bound_eq, half (by omega) xs size, Verified.blockCost_eq, q.2.1,
    q.2.2, size_toUInt64 xs (by omega), UInt64.toNat_zero]
  split <;> omega

theorem run_bound (inv h : Array UInt64) (xs : Array Float) (n m : ℕ) (hn : n ≤ 2 ^ 27)
    (hm : m ≤ 28) :
    dual.fastRun.bound (inv, h, xs, UInt64.ofNat n, UInt64.ofNat (2 ^ m)) ≤
      184 * 2 ^ m + 16 * n + 784 := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  let N := UInt64.ofNat (2 ^ m)
  let p := phases inv h (UInt64.ofNat n) N
  let y := premultiply (UInt64.ofNat n) N xs p
  let u := groupWith inv h y
  let v := unGroupWith inv h p
  let q := multiply N u v
  have py := (any_bounds inv h y hm (length (by omega) _)).1
  have pp := (any_bounds inv h p hm (length (by omega) _)).2
  have pq := (any_bounds inv h q hm (length (by omega) _)).1
  have dn : (2 * UInt64.ofNat n).toNat = 2 * n := by
    rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by change 2 * n < 2 ^ 64; omega)
  simp only [dual.fastRun.bound_eq, dual.phases.bound_eq, dual.premultiply.bound_eq,
    dual.multiply.bound_eq, Verified.blockCost_eq, two_pow_toNat _ (by omega : m < 62),
    dn, UInt64.toNat_zero]
  simp only [q, u, y, v, p, N] at py pp pq
  split
  · omega
  · split <;> omega

theorem any_bound (xs : Array Float) (n : ℕ) (hn : 0 < n) (cap : n ≤ 2 ^ 27)
    (sz : xs.size = 2*n) :
    dual.fastTransform.bound xs ≤ 184 * 2 ^ Nat.clog 2 (2*n-1) + 16 * n + 784 := by
  have eq : xs.size.toUInt64 / 2 = UInt64.ofNat n := by
    apply UInt64.toNat_inj.mp
    rw [half_size _ (by omega), sz, toNat_ofNat_lt (by omega)]; omega
  rw [dual.fastTransform.bound_eq, dual.fastWith.bound_eq, eq, (pad hn cap).1]
  split
  · exact run_bound _ _ _ _ _ cap (pad hn cap).2.1
  · rw [Verified.blockCost_eq, UInt64.toNat_zero]; omega

def anyBudget (n calls : ℕ) := 4288 + calls * (184 * 2 ^ Nat.clog 2 (2*n-1) + 32 * n + 840)

theorem mixed_bound (xs : Array Float) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (cap : a*b ≤ 2 ^ 27) (sz : xs.size = 2*(a*b)) :
    dual.fastMixed.bound (xs, UInt64.ofNat a, UInt64.ofNat b) ≤ 64*(a*b) + 40*b + 392 := by
  have p := (Nat.le_mul_of_pos_right a hb).trans cap
  have q := (Nat.le_mul_of_pos_left b ha).trans cap
  have da : (UInt64.ofNat a).toNat = a := toNat_ofNat_lt (by omega)
  have db : (UInt64.ofNat b).toNat = b := toNat_ofNat_lt (by omega)
  have tb : (2 * UInt64.ofNat b).toNat = 2 * b := by
    rw [UInt64.toNat_mul, db]
    exact Nat.mod_eq_of_lt (by change 2 * b < 2 ^ 64; omega)
  have tn : (2 * (UInt64.ofNat a * UInt64.ofNat b)).toNat = 2 * (a*b) := by
    rw [UInt64.toNat_mul, UInt64.toNat_mul, da, db, Nat.mod_eq_of_lt (show a*b < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by change 2 * (a*b) < 2 ^ 64; omega)
  simp only [dual.fastMixed.bound_eq, dual.fastMixedWith.bound_eq,
    dual.forward.bound_eq, dual.transpose.bound_eq, dual.roots.bound_eq,
    dual.combine.bound_eq, Verified.blockCost_eq, Rectangle.size (by omega : xs.size < 2 ^ 64),
    size_toUInt64 xs (by omega), tb, tn, UInt64.toNat_zero, UInt64.toNat_div, db,
    UInt64.reduceToNat]
  split_ifs <;> omega

def mixedBudget (a b calls : ℕ) := 4288 + calls * (80 * (a*b) + 40 * b + 448)

#print axioms mixed_bound
#print axioms any_bound

end Library.Numerics.Fourier.Fft.Extended
