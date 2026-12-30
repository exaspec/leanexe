module

public import LeanExe.Optimization.ArrayRange

@[expose] public section

/-! Protect one eight-byte header against writes to a bounded array of
eight-byte elements. The subtraction in the guard is modulo 2^32 even
when the original pointers or element addresses have wrapped. -/

namespace LeanExe.Optimization.Alias

open Wasm ArrayRange

def wordAt (base i : UInt64) : UInt32 :=
  address (base + ((i + 1) <<< (3 % 64))) + 0

def Apart (x y : UInt32) : Prop :=
  x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat

def span (n : UInt64) := UInt32.ofNat (8 * (n.toNat + 1))

def Separate (n src dst : UInt64) : Prop :=
  span n ≤ address src - address dst

theorem offset (dst i : UInt64) :
    (wordAt dst i).toNat = ((address dst).toNat + 8 * (i.toNat + 1)) % 2^32 := by
  unfold wordAt address
  rw [UInt32.add_zero]
  simp only [UInt32.toNat_ofNat', UInt64.toNat_add, UInt64.toNat_shiftLeft,
    Nat.shiftLeft_eq, show ((3 : UInt64) % 64).toNat % 64 = 3 from rfl,
    show (1 : UInt64).toNat = 1 from rfl]
  omega

/-- The first possible store starts eight bytes after the base. A
seven-byte partial overlap on either side must also be excluded. -/
theorem apart {n src dst i : UInt64} (fits : 8 * (n.toNat + 1) < 2^32)
    (guard : Separate n src dst) (idx : i < n) :
    Apart (address src + 0) (wordAt dst i) := by
  unfold Separate span at guard
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' fits, UInt32.toNat_sub] at guard
  have a := (address src).toNat_lt
  have b := (address dst).toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at idx
  unfold Apart
  rw [UInt32.add_zero, offset]
  omega

/-- Bytewise framing in the interpreter-only dependency set. -/
theorem unchanged (mem : Mem) (src dst : UInt32) (x : UInt64) (h : Apart src dst) :
    (mem.write64 dst x).read64 src = mem.read64 src := by
  have outside (k : Nat) (hk : k < 8) :
      (mem.write64 dst x).bytes (src.toNat + k) = mem.bytes (src.toNat + k) := by
    unfold Apart at h
    simp only [Mem.write64]
    repeat' first | rfl | split | omega
  have first := outside 0 (by decide)
  rw [Nat.add_zero] at first
  simp only [Mem.read64, first, outside 1 (by decide), outside 2 (by decide),
    outside 3 (by decide), outside 4 (by decide), outside 5 (by decide),
    outside 6 (by decide), outside 7 (by decide)]

end LeanExe.Optimization.Alias
