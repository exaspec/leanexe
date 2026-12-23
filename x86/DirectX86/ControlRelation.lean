module

public import DirectX86.GuardOps
public import Interpreter.Wasm.Syntax

/-! The integer comparisons admitted by LeanExe's i64 binary profile.
Relate the actual SETcc condition to the source predicate. In the signed
case the sign of the subtraction alone is insufficient after overflow. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Wasm
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Loop LeanExe.X86.Slot LeanExe.X86.Dispatch

inductive Relation where
  | eq | ne | ult | ule | uge | slt | sle

namespace Relation

def op : Relation → Instruction
  | .eq => .eqI64
  | .ne => .neI64
  | .ult => .ltUI64
  | .ule => .leUI64
  | .uge => .geUI64
  | .slt => .ltSI64
  | .sle => .leSI64

def read (i : Instruction) : Option { r : Relation // i = r.op } :=
  match i with
  | .eqI64 => some ⟨.eq, rfl⟩
  | .neI64 => some ⟨.ne, rfl⟩
  | .ltUI64 => some ⟨.ult, rfl⟩
  | .leUI64 => some ⟨.ule, rfl⟩
  | .geUI64 => some ⟨.uge, rfl⟩
  | .ltSI64 => some ⟨.slt, rfl⟩
  | .leSI64 => some ⟨.sle, rfl⟩
  | _ => none

def test (r : Relation) (a b : UInt64) : UInt32 :=
  match r with
  | .eq => if a = b then 1 else 0
  | .ne => if a ≠ b then 1 else 0
  | .ult => if a < b then 1 else 0
  | .ule => if a ≤ b then 1 else 0
  | .uge => if a ≥ b then 1 else 0
  | .slt => if a.toInt64 < b.toInt64 then 1 else 0
  | .sle => if a.toInt64 ≤ b.toInt64 then 1 else 0

def cond : Relation → Cond
  | .eq => .equal
  | .ne => .notEqual
  | .ult => .below
  | .ule => .belowOrEqual
  | .uge => .aboveOrEqual
  | .slt => .less
  | .sle => .lessOrEqual

private theorem zf (a b : U64) (f : Flags) :
    (compareFlags a b f).zf = true ↔ a = b := by
  change (a-b == 0#64) = true ↔ a = b
  rw [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

private theorem signed (a b : BitVec 64) (f : Flags) :
    Cond.less.holds (compareFlags a b f) = BitVec.slt a b := by
  have carry : (compareFlags a b f).cf = BitVec.ult a b := by
    rw [BitVec.ult_eq_decide, Bool.eq_iff_iff, decide_eq_true_eq, Budget.carry]
  rw [BitVec.slt_eq_ult, ← carry]
  change ((a-b).msb != ((a ^^^ b) &&& (a ^^^ (a-b))).msb) =
    (a.msb != b.msb).xor ((~~~a &&& b) ||| ((~~~a ||| b) &&& (a-b))).msb
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor]
  cases a.msb <;> cases b.msb <;> cases (a-b).msb <;> rfl

theorem holds (r : Relation) (a b : UInt64) (f : Flags) :
    r.cond.holds (compareFlags a.toBitVec b.toBitVec f) = true ↔ r.test a b = 1 := by
  have eq := zf a.toBitVec b.toBitVec f
  rw [UInt64.toBitVec_inj] at eq
  have lt := Budget.carry a.toBitVec b.toBitVec f
  change _ ↔ a < b at lt
  have slt := signed a.toBitVec b.toBitVec f
  have less : Cond.less.holds (compareFlags a.toBitVec b.toBitVec f) = true ↔
      a.toInt64 < b.toInt64 := by rw [slt]; rfl
  cases r with
  | slt => simp [cond, test, less]
  | sle =>
    have le : Cond.lessOrEqual.holds (compareFlags a.toBitVec b.toBitVec f) = true ↔
        a.toInt64 ≤ b.toInt64 := by
      change (_ || Cond.less.holds _) = true ↔ _
      rw [Bool.or_eq_true, eq, slt]
      change _ ↔ a.toBitVec.sle b.toBitVec = true
      rw [BitVec.sle_eq_slt_or_eq, Bool.or_eq_true, beq_iff_eq, UInt64.toBitVec_inj, or_comm]
    simp [cond, test, le]
  | eq => simp [cond, test, Cond.holds, eq]
  | ne => simp [cond, test, Cond.holds, Bool.eq_false_iff, eq]
  | ult => simp [cond, test, Cond.holds, lt]
  | ule =>
    have le : Cond.belowOrEqual.holds (compareFlags a.toBitVec b.toBitVec f) = true ↔ a ≤ b := by
      rw [Cond.holds, Bool.or_eq_true, lt, eq, UInt64.le_iff_lt_or_eq]
    simp [cond, test, le]
  | uge => simp [cond, test, Cond.holds, Bool.eq_false_iff, lt, ge_iff_le]

theorem correct (r : Relation) (a b : UInt64) (f : Flags) :
    extendAL (Bits.splice a.toBitVec 0 (Bits.ofBool 8
      (r.cond.holds (compareFlags a.toBitVec b.toBitVec f)))) =
      (r.test a b).toUInt64.toBitVec := by
  rw [Loop.extract]
  have val : r.test a b = 0 ∨ r.test a b = 1 := by
    cases r <;> simp only [test] <;> split <;> simp
  rcases val with z | o
  · rw [Bool.eq_false_iff.mpr (mt (holds r a b f).mp (by rw [z]; decide)), z]
    rfl
  · rw [(holds r a b f).mpr o, o]
    rfl

#print axioms correct

end Relation
end LeanExe.X86.Native.Control
