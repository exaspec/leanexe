import LeanExe.RV32.Parts

/-!
An isolated check of the 240-byte suffix shared by the two SRAM images.
It checks neither the preceding bytes nor the location of the last function.
The full file proofs establish the length premise of `suffix_eq`.
-/

namespace TestSupport.RV32.Esp32Tail

open LeanExe.RV32

def suffixOk (n size : Nat) : Bool :=
  decide (240 ≤ size) &&
    sliceOk (pure (trapStubs none ++ udivmod64 2048 ++ [.jalr 0 ra 0])) n (size - 240) 240

theorem suffix_eq (n size off : Nat) (s0 : List UInt64) (ns : List Nat)
    (h : size = off + 4 * (mainSize s0 2048 + ns.sum) + 240) :
    suffixOk n size = tailPartOk s0 2048 ns udivmod64 n off 240 := by
  have hsize : 240 ≤ size := by omega
  rw [suffixOk, decide_eq_true hsize, Bool.true_and, h, Nat.add_sub_cancel, tailPartOk]

def imageBytesRead : Nat := file_nat% "sram.bin"
def imageLength : Nat := file_size% "sram.bin"

theorem suffix_checked : suffixOk imageBytesRead imageLength = true := by
  decide +kernel

#print axioms suffix_eq
#print axioms suffix_checked

end TestSupport.RV32.Esp32Tail
