module

public import TestSupport.FftVector.Butterfly
public import TestSupport.FftVector.Program
public import Library.Numerics.Fourier.Fft.Partition
public import Library.Numerics.Fourier.Fft.Error

@[expose] public section

/-! Word addresses for each stage and the disjoint sets of samples that the butterflies update. -/

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

def u := UInt32.ofNat

theorem nat_u {x : Nat} (h : x < 2 ^ 32) : (u x).toNat = x :=
  UInt32.toNat_ofNat_of_lt' h

theorem u_add (x y : Nat) : u x + u y = u (x + y) := by
  apply UInt32.toNat_inj.mp
  simp only [u, UInt32.toNat_add]
  exact (Nat.add_mod x y _).symm

theorem u_lt {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : u x < u y ↔ x < y := by
  rw [UInt32.lt_iff_toNat_lt, nat_u hx, nat_u hy]

structure Layout where
  base : Nat
  phase : Nat
  m : Nat
  cap : base + 32 * 2 ^ m < 2 ^ 32
  endPhase : phase + 8 * 2 ^ m < 2 ^ 32
  split : base + 32 * 2 ^ m ≤ phase ∨ phase + 8 * 2 ^ m ≤ base

namespace Layout

variable {P : Layout} {i j : Nat}

def data (P : Layout) (i : Nat) := u (P.base + 32 * i)
def coef (P : Layout) (i : Nat) := u (P.phase + 16 * i)
def len (P : Layout) := u (32 * 2 ^ P.m)

theorem small (P : Layout) : P.m ≤ 26 := by
  by_contra! h
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 27 ≤ P.m by omega)
  have := P.cap
  omega

theorem index (hi : i ≤ 2 ^ P.m) : (P.data i).toNat = P.base + 32 * i :=
  nat_u (by have := P.cap; omega)

theorem room (hi : i < 2 ^ P.m) : (P.data i).toNat + 32 ≤ 2 ^ 32 := by
  rw [index hi.le]
  have := P.cap
  omega

theorem diff (hi : i < 2 ^ P.m) (hj : j < 2 ^ P.m) (hne : i ≠ j) :
    apart (P.data i) 32 (P.data j) 32 := by
  rw [apart, index hi.le, index hj.le]
  omega

theorem coefIndex (hi : i ≤ 2 ^ P.m / 2) : (P.coef i).toNat = P.phase + 16 * i :=
  nat_u (by have := P.endPhase; omega)

theorem coefRoom (hi : i < 2 ^ P.m / 2) : (P.coef i).toNat + 16 ≤ 2 ^ 32 := by
  rw [coefIndex hi.le]
  have := P.endPhase
  omega

theorem separate (hi : i < 2 ^ P.m / 2) (hj : j < 2 ^ P.m) :
    apart (P.coef i) 16 (P.data j) 32 := by
  rw [apart, coefIndex hi.le, index hj.le]
  have := P.split
  omega

end Layout

def point (j b k e : Nat) := (2 * b + e) * 2 ^ j + k

theorem point_lt {d j b k e : Nat} (hb : b < 2 ^ d) (hk : k < 2 ^ j) (he : e < 2) :
    point j b k e < 2 ^ (d + j + 1) := by
  have h := bounded hb hk he (show 0 < 2 by decide)
  unfold slot at h
  unfold point
  omega

theorem point_cover {d j i : Nat} (hi : i < 2 ^ (d + j + 1)) :
    ∃ b < 2 ^ d, ∃ k < 2 ^ j, ∃ e < 2, i = point j b k e := by
  obtain ⟨b, hb, k, hk, e, he, c, hc, hi⟩ := cover (d := d) (s := j) (i := 2 * i) (by omega)
  refine ⟨b, hb, k, hk, e, he, ?_⟩
  unfold point
  unfold slot at hi
  omega

theorem point_eq {j b k e b' k' e' : Nat} (hk : k < 2 ^ j) (he : e < 2)
    (hk' : k' < 2 ^ j) (he' : e' < 2) (eq : point j b k e = point j b' k' e') :
    b = b' ∧ k = k' ∧ e = e' := by
  have h := disjoint hk he (show 0 < 2 by decide) hk' he' (show 0 < 2 by decide)
    (congrArg (fun x => 2 * x + 0) eq)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem phase_lt {d j k : Nat} (hk : k < 2 ^ j) :
    k * 2 ^ d < 2 ^ (d + j + 1) / 2 := by
  rw [pow_succ, Nat.mul_div_cancel _ (by decide), pow_add, Nat.mul_comm k]
  exact Nat.mul_lt_mul_of_pos_left hk (by positivity)

end FftVector

namespace FftVector

open Wasm Wasm.Simd

open Library.Numerics.Fourier.Fft
open Library.Numerics.Fourier.Fft.Partition

def width (j : Nat) := u (32 * 2 ^ j)
def stride (d : Nat) := u (16 * 2 ^ d)

namespace Layout

def top (P : Layout) := P.data (2 ^ P.m)
def cursor (P : Layout) (j b k : Nat) := P.data (point j b k 0)
def stop (P : Layout) (j b : Nat) := P.cursor j b (2 ^ j)
def tw (P : Layout) (d k : Nat) := P.coef (k * 2 ^ d)
def increment (P : Layout) (j : Nat) := u (8 * 2 ^ (P.m - j))

variable {P : Layout} {d j b k : Nat}

theorem step (P : Layout) (j b k : Nat) :
    32 + P.cursor j b k = P.cursor j b (k + 1) := by
  change u 32 + _ = _
  rw [cursor, data, u_add]
  unfold cursor data
  congr 1
  unfold point
  ring

theorem nextTw (P : Layout) (d k : Nat) :
    stride d + P.tw d k = P.tw d (k + 1) := by
  unfold stride tw coef
  rw [u_add]
  congr 1
  ring

theorem other (P : Layout) (j b k : Nat) :
    width j + P.cursor j b k = P.data (point j b k 1) := by
  unfold width cursor data point
  rw [u_add]
  congr 1
  ring

theorem stop_eq (P : Layout) (j b : Nat) :
    width j + P.cursor j b 0 = P.stop j b := by
  rw [other]
  unfold stop cursor point
  congr 1
  ring

theorem nextBlock (P : Layout) (j b : Nat) :
    width j + P.stop j b = P.cursor j (b + 1) 0 := by
  rw [stop, other, cursor]
  congr 1
  unfold point
  ring

theorem first (P : Layout) (j : Nat) : P.cursor j 0 0 = u P.base := by
  simp [cursor, data, point]

theorem firstTw (P : Layout) (d : Nat) : P.tw d 0 = u P.phase := by
  simp [tw, coef]

theorem cap_eq (P : Layout) : P.len + u P.base = P.top := by
  rw [len, u_add, Nat.add_comm]
  rfl

theorem past (height : P.m = d + j + 1) : P.cursor j (2 ^ d) 0 = P.top := by
  unfold top cursor point
  rw [height, pow_succ, pow_add]
  congr 1
  ring

theorem prior (height : P.m = d + j + 1) (hb : b ≤ 2 ^ d) :
    P.cursor j b 0 < P.top ↔ b < 2 ^ d := by
  rw [← past height]
  have hp : 0 < 2 ^ j := by positivity
  have last : point j (2 ^ d) 0 0 = 2 ^ P.m := by
    rw [point, height, pow_succ, pow_add]
    ring
  have monotone : ∀ i k, point j i 0 0 < point j k 0 0 ↔ i < k := by
    intro i k
    simp only [point, Nat.add_zero, Nat.mul_lt_mul_right hp, Nat.mul_lt_mul_left (by decide : 0 < 2)]
  have h : point j b 0 0 ≤ 2 ^ P.m := by
    rw [← last]
    rcases hb.eq_or_lt with eq | lt
    · rw [eq]
    · exact ((monotone b _).mpr lt).le
  rw [cursor, cursor, UInt32.lt_iff_toNat_lt, index h, index last.le]
  exact Nat.add_lt_add_iff_left.trans ((Nat.mul_lt_mul_left (by decide : 0 < 32)).trans
    (monotone _ _))

theorem within (height : P.m = d + j + 1) (hb : b < 2 ^ d) (hk : k ≤ 2 ^ j) :
    P.cursor j b k < P.stop j b ↔ k < 2 ^ j := by
  have h : point j b (2 ^ j) 0 ≤ 2 ^ P.m := by
    rw [height, show point j b (2 ^ j) 0 = point j b 0 1 by unfold point; ring]
    exact (point_lt hb (by positivity) (by decide)).le
  have h' : point j b k 0 ≤ 2 ^ P.m := le_trans (Nat.add_le_add_left hk _) h
  rw [stop, cursor, cursor, UInt32.lt_iff_toNat_lt, index h', index h]
  unfold point
  omega

theorem stride_eq (height : P.m = d + j + 1) : P.increment j = stride d := by
  rw [increment, show P.m - j = d + 1 by omega, pow_succ, stride]
  congr 1
  ring

theorem smaller (P : Layout) (hj : j ≤ P.m) : width j < P.len ↔ j < P.m := by
  have := P.cap
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj
  rw [width, len, u_lt (by omega) (by omega), Nat.mul_lt_mul_left (by decide : 0 < 32),
    Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]

theorem init_step (P : Layout) : shr P.len 2 = P.increment 0 := by
  have := P.cap
  rw [len, shr, nat_u (by omega), Nat.shiftRight_eq_div_pow, increment, Nat.sub_zero]
  change u ((32 * 2 ^ P.m / 4) % 4294967296) = _
  congr 1
  omega

theorem halve (hj : j < P.m) : shr (P.increment j) 1 = P.increment (j + 1) := by
  have := P.cap
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.sub_le P.m j)
  rw [increment, shr, nat_u (by omega), Nat.shiftRight_eq_div_pow, increment]
  change u ((8 * 2 ^ (P.m - j) / 2) % 4294967296) = _
  have h : 2 ^ (P.m - j) = 2 ^ (P.m - (j + 1)) * 2 := by
    rw [← pow_succ, show P.m - (j + 1) + 1 = P.m - j by omega]
  congr 1
  omega

end Layout

theorem twice (j : Nat) : width j + width j = width (j + 1) := by
  rw [width, u_add, width, pow_succ]
  congr 1
  ring

end FftVector
