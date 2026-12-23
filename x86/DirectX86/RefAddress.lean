module

public import DirectX86.StoreCertificate

/-! Compute the address of a header word before the payload of a live
child. Both offsets use the same stack layout and differ in the literal. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Bounds

def headerAddress (ws : Words) (back : UInt64) := low32 (ws 10 - back)

def addressWords (ws : Words) (back : UInt64) :=
  put (put ws 14 back) 13 (headerAddress ws back).toUInt64

def addrBytes (back : UInt64) :=
  pushLocal 10 13 ++ pushLiteral back 14 ++ block .sub 13 ++ wrapBytes 13

def literalOK (x : UInt64) :=
  checkFill ((pushLiteral x 14).map UInt8.toBitVec) 0 14 (.literal x)

theorem push14 {n : Nat} (ws : Words) (room : 15 ≤ n) {x : UInt64} (ok : literalOK x = true) :
    Interval n ws (put ws 14 x) (pushLiteral x 14) 2 :=
  Interval.fill (arg := .literal x) trivial (by omega) ok
    (by simp [pushLiteral, Native.word, Native.le, Input.width])

theorem header_address {n : Nat} (ws : Words) (room : 15 ≤ n)
    {back : UInt64} (ok : literalOK back = true) :
    Interval n ws (addressWords ws back) (addrBytes back) 11 := by
  have a : Interval n ws (put ws 13 (ws 10)) (pushLocal 10 13) 2 :=
    Interval.fill (arg := .localWord 10) (show 10 < n by omega) (by omega) (by decide +kernel) rfl
  have b := a.append (push14 _ room ok)
  have c := b.append (Interval.binary (implements (op := .sub) (pos := 13)
    (by decide +kernel)) (by omega))
  have run := c.append (Interval.wrap (i := 13) _ (by omega) (by decide +kernel))
  have eq :
      put (put (put (put ws 13 (ws 10)) 14 back) 13 (ws 10 - back)) 13
        (headerAddress ws back).toUInt64 = addressWords ws back := by
    funext i
    by_cases a : i = 13 <;> simp [addressWords, put, a]
  rw [← eq]
  exact run

def refMagic : UInt64 := 5501223100278326855

theorem literals : literalOK 48 = true ∧ literalOK 40 = true ∧
    literalOK refMagic = true ∧ literalOK 1 = true := by decide +kernel

def setCount := pushLocal 13 1 ++ pushLocal 1 13
def copyPending := pushLocal 10 13 ++ pushLocal 13 2

theorem count_store {n : Nat} (ws : Words) (room : 15 ≤ n) :
    Interval n ws (put (put ws 1 (ws 13)) 13 (ws 13)) setCount 4 := by
  have a : Interval n ws (put ws 1 (ws 13)) (pushLocal 13 1) 2 :=
    Interval.fill (arg := .localWord 13) (show 13 < n by omega) (by omega) (by decide +kernel) rfl
  exact a.append (Interval.fill (arg := .localWord 1) (i := 13)
    (show 1 < n by omega) (by omega) (by decide +kernel) rfl)

theorem pending_copy {n : Nat} (ws : Words) (room : 15 ≤ n) :
    Interval n ws (put (put ws 13 (ws 10)) 2 (ws 10)) copyPending 4 := by
  have a : Interval n ws (put ws 13 (ws 10)) (pushLocal 10 13) 2 :=
    Interval.fill (arg := .localWord 10) (show 10 < n by omega) (by omega) (by decide +kernel) rfl
  exact a.append (Interval.fill (arg := .localWord 13) (i := 2)
    (show 13 < n by omega) (by omega) (by decide +kernel) rfl)

#print axioms header_address
#print axioms literals
#print axioms count_store
#print axioms pending_copy

end LeanExe.X86.Loop
