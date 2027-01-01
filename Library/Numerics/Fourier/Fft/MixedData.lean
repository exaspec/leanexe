module

public import Library.Numerics.Fourier.Fft.MixedExact
public import Library.Numerics.Fourier.Fft.MixedProgram
public import Library.Numerics.Fourier.Fft.Rectangle
public import Library.Numerics.Fourier.Fft.Arbitrary
public import Library.Numerics.Fourier.Fft.BatchRound

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Mixed

open Library.Numerics.Float64.Trig (invPi halfPi)
open Bluestein (magnitude readPair)

theorem table {n : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 28) :
    Uniform (roots invPi halfPi (UInt64.ofNat n)) n (Exact.root n) 1 (22 / 2 ^ 53) := by
  refine ⟨Bluestein.length (by omega) _, fun j _ => (Exact.root_norm _ _).le, fun j hj => ?_⟩
  apply Bluestein.of_pairs (by omega) hj
  have h : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  simpa only [h, toNat_ofNat_lt (show j < 2 ^ 64 by omega)] using
    Phase.approx (UInt64.ofNat n) (UInt64.ofNat j) (by omega) (by omega)

theorem lookup {n r k : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 28) (hr : r < n) (hk : k < n) :
    PairApprox (readPair (roots invPi halfPi (UInt64.ofNat n))
      (UInt64.ofNat r * UInt64.ofNat k % UInt64.ofNat n)) (Exact.root n (r*k)) (22 / 2 ^ 53) := by
  have ht := Nat.mod_lt (r*k) hn
  have hp : r * k < 2 ^ 64 := by
    have h := Nat.mul_le_mul (hr.le.trans hs) (hk.le.trans hs)
    omega
  have e : UInt64.ofNat r * UInt64.ofNat k % UInt64.ofNat n = UInt64.ofNat (r*k%n) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, UInt64.toNat_mul, toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hp, toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by omega)]
  rw [e, Bluestein.read (by omega), ← Exact.root_mod hn]
  exact ((table hn hs).approx _ ht).pair

theorem row_read {a b r k : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a*b ≤ 2 ^ 28)
    (hr : r < a) (hk : k < a*b) (ys : Array Float) :
    readPair ys (UInt64.ofNat r * UInt64.ofNat b + UInt64.ofNat k % UInt64.ofNat b) =
      ((blockOf ys b r)[2 * (k%b)]!, (blockOf ys b r)[2 * (k%b) + 1]!) := by
  have bd : b ≤ a*b := Nat.le_mul_of_pos_left _ ha
  have ra : a ≤ a*b := Nat.le_mul_of_pos_right _ hb
  have t := Nat.mul_le_mul_right b hr
  rw [Nat.succ_mul] at t
  have j := Nat.mod_lt k hb
  have e : UInt64.ofNat r * UInt64.ofNat b + UInt64.ofNat k % UInt64.ofNat b =
      UInt64.ofNat (r*b + k%b) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (show r*b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega),
      toNat_ofNat_lt (by omega)]
  rw [e, Bluestein.read (by omega), blockOf_get _ _ _ _ (by omega),
    blockOf_get _ _ _ _ (by omega), mul_add, mul_comm r, ← mul_assoc, add_assoc]

def rows (xs : Array Float) (a b : ℕ) (r : ℕ) :=
  blockOf (Rectangle.transpose (UInt64.ofNat b) (UInt64.ofNat a) xs) b r

theorem row_get {xs : Array Float} {a b r i e : ℕ} (sz : xs.size = 2 * (a*b))
    (hs : a*b ≤ 2 ^ 28) (hr : r < a) (hi : i < b) (he : e < 2) :
    (rows xs a b r)[2*i+e]! = xs[2*(a*i+r)+e]! := by
  rw [rows, blockOf_get _ _ _ _ (by omega), Rectangle.get (by rw [sz, mul_assoc]) (by omega)
    hi hr he, mul_add, ← mul_assoc, add_assoc]

theorem sample {xs : Array Float} {a b r i : ℕ} (sz : xs.size = 2 * (a*b))
    (hs : a*b ≤ 2 ^ 28) (hr : r < a) (hi : i < b) :
    sig (rows xs a b r) i = sig xs (a*i+r) := by
  unfold sig
  have e := row_get sz hs hr hi (show 0 < 2 by decide)
  simp only [Nat.add_zero] at e
  rw [e, row_get sz hs hr hi (by decide)]

theorem masses {xs : Array Float} {a b : ℕ} (sz : xs.size = 2 * (a*b))
    (hs : a*b ≤ 2 ^ 28) :
    ∑ r ∈ range a, magnitude (rows xs a b r) b = magnitude xs (a*b) := by
  unfold magnitude
  rw [Exact.residue_blocks]
  exact sum_congr rfl fun r hr => sum_congr rfl fun i hi =>
    congrArg _ (sample sz hs (mem_range.mp hr) (mem_range.mp hi))

#print axioms lookup
#print axioms row_read
#print axioms masses

end Mixed

end Library.Numerics.Fourier.Fft
