module

public import DirectX86.DispatchSize

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}

def octet (g : Table Gpr U64) (r : Gpr) : Bits 8 := (g.get r).setWidth 8

theorem testByte (k : ∀ f : Flags, f.zf = ((octet a.gpr .rcx &&& octet a.gpr .rax) == 0#8) →
    f.df = a.flags.df → Q {a with flags := f} x.mem) :
    s.Computes (.arithmetic (.test .b8 (.reg (.low .rcx)) (.reg (.low .rax)))) a x Q := by
  rintro r _ rfl
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_ ?_⟩ <;> rfl
  · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_ ?_⟩⟩ <;> rfl

theorem testIndex (k : ∀ f : Flags, f.zf = ((GPR.low a.gpr .r9 &&& 1#32) == 0#32) →
    f.df = a.flags.df → Q {a with flags := f} x.mem) :
    s.Computes (.arithmetic (.test .b32 (.reg (.low .r9)) (.imm 1))) a x Q := by
  rintro r _ rfl
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · refine ⟨rfl, _, rfl, k _ ?_ ?_⟩ <;> rfl
  · refine ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ ?_ ?_⟩⟩ <;> rfl

theorem splice_extract (v : U64) (b : Bool) :
    (Bits.splice v 0 (Bits.ofBool 8 b)).setWidth 8 = Bits.ofBool 8 b := by
  cases b <;> simp [Bits.splice, Bits.zext, Bits.slice, Bits.ofBool, Bits.ofNat, ← BitVec.xor_assoc]

theorem smallRead {f : Flags} {ptr len : UInt32} (h : f.zf = (len.toBitVec == 0#32))
    (left right : U64) :
    (((Bits.splice left 0 (Bits.ofBool 8 (Cond.notEqual.holds f))).setWidth 8 &&&
       (Bits.splice right 0 (Bits.ofBool 8
         (Cond.belowOrEqual.holds (compareFlags ptr.toBitVec 15 f)))).setWidth 8)
      == 0#8) = true ↔ len = 0 ∨ 16 ≤ ptr.toNat := by
  rw [splice_extract, splice_extract]
  have nz : Cond.notEqual.holds f = true ↔ len ≠ 0 := by
    change (!f.zf) = true ↔ _
    rw [h, ne_eq, ← UInt32.toBitVec_inj]
    simp
  have lo : Cond.belowOrEqual.holds (compareFlags ptr.toBitVec 15 f) = true ↔ ptr.toNat < 16 := by
    rw [GPR.le32]
    change ptr.toNat ≤ 15 ↔ _
    omega
  have disj (u v : Bool) :
      ((Bits.ofBool 8 u &&& Bits.ofBool 8 v) == 0#8) = true ↔ ¬(u = true ∧ v = true) := by
    cases u <;> cases v <;> decide
  rw [disj, nz, lo, not_and_or, not_not, Nat.not_lt]

#print axioms testByte
#print axioms testIndex
#print axioms smallRead

end LeanExe.X86.StaticSum
