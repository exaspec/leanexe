module

public import LeanExe.Base
public import Lean
public import LeanExe.FileNat.Bytes
public meta import LeanExe.FileNat.Bytes

@[expose] public section

/-!
`file_nat% "PATH"` reads the file at elaboration and gives its bytes as a natural number,
least significant byte first.  `file_size% "PATH"` gives the length, including any final zeros.
Lean resolves the path relative to its working directory.

The reader uses `natOfBytesPaired`.  The theorem `natOfBytesPaired_eq` identifies the result
with `natOfBytes`, and `byteAt_natOfBytes` recovers each byte.  File proofs compare the literal
with the output of the generator in the kernel.
-/

namespace LeanExe.FileNat

/-- Byte `j` of the number `n`, in the order of `natOfBytes`. -/
def byteAt (n j : Nat) : UInt8 := UInt8.ofNat (n / 256 ^ j % 256)

theorem byteAt_natOfBytes (l : List UInt8) (j : Nat) (hj : j < l.length) :
    byteAt (natOfBytes l) j = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b l ih =>
      have hb : b.toNat < 256 := b.toNat_lt
      cases j with
      | zero =>
          have h : natOfBytes (b :: l) / 256 ^ 0 % 256 = b.toNat := by
            show (b.toNat + 256 * natOfBytes l) / 256 ^ 0 % 256 = b.toNat
            rw [Nat.pow_zero, Nat.div_one]
            omega
          rw [List.getElem_cons_zero]
          unfold byteAt
          rw [h]
          simp
      | succ j =>
          rw [List.getElem_cons_succ, ← ih j (by simp at hj; omega)]
          have e : natOfBytes (b :: l) / 256 ^ (j + 1) = natOfBytes l / 256 ^ j := by
            rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
            congr 1
            show (b.toNat + 256 * natOfBytes l) / 256 = natOfBytes l
            omega
          unfold byteAt
          rw [e]

theorem digitsVal_pairDigits (b : Nat) :
    ∀ l, digitsVal (b * b) (pairDigits b l) = digitsVal b l
  | [] => rfl
  | [x] => by simp [pairDigits, digitsVal]
  | x :: y :: l => by
      rw [pairDigits, digitsVal, digitsVal_pairDigits b l, digitsVal, digitsVal, Nat.mul_add,
        Nat.mul_assoc, Nat.add_assoc]

theorem pairVal_eq : ∀ fuel b l, pairVal fuel b l = digitsVal b l
  | 0, _, _ => by rw [pairVal]
  | _ + 1, _, [] => by rw [pairVal, digitsVal]
  | _ + 1, _, [x] => by simp [pairVal, digitsVal]
  | fuel + 1, b, x :: y :: l => by
      rw [pairVal, pairVal_eq fuel, digitsVal_pairDigits]
      · simp
      · simp

theorem natOfBytes_digitsVal : ∀ l, natOfBytes l = digitsVal 256 (l.map UInt8.toNat)
  | [] => rfl
  | b :: l => by rw [natOfBytes, List.map_cons, digitsVal, natOfBytes_digitsVal l]

theorem natOfBytesPaired_eq (l : List UInt8) : natOfBytesPaired l = natOfBytes l := by
  rw [natOfBytesPaired, pairVal_eq, natOfBytes_digitsVal]

open Lean Elab Term in
/-- `natOfBytes` of the bytes of the file at the path, read when the term elaborates. -/
elab "file_nat% " path:str : term => do
  let b ← IO.FS.readBinFile path.getString
  return mkNatLit (natOfBytesPaired b.toList)

open Lean Elab Term in
/-- The number of bytes of the file at the path, read when the term elaborates. -/
elab "file_size% " path:str : term => do
  let b ← IO.FS.readBinFile path.getString
  return mkNatLit b.size

end LeanExe.FileNat
