module

public import DirectX86.GuardOps
public import DirectX86.WordDF

/-! The six low count bits are all that the 64-bit variable shift reads. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def shr : Instr := .shift (.shift .shr .b64 (.inPlace (.reg (.low .rax))) .cl .set)

def amount (v : U64) := Bits.field (Bits.zext 8 v) 0 6

theorem amount_eq (v : UInt64) : amount v.toBitVec = v.toNat % 64 := by
  simp [amount, Bits.field, Bits.slice, Bits.toNat, Bits.zext]

theorem shiftDF : LeanExe.X86.Native.SetsKeepingDF shr .rax (fun t => t.get .rax >>> amount (t.get .rcx)) := by
  rintro s a x Q k r _ rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl ?_)
  refine .bind (.done (when_false ?_) ?_)
  · exact Bool.and_false _
  refine .bind (.done rfl ?_)
  rw [Sem.when]
  split
  · exact .bind (.done rfl (.bind (.done rfl (undefineDF fun _ df => ⟨rfl, _, rfl, k _ df⟩))))
  · exact ⟨rfl, _, rfl, k _ rfl⟩

theorem shift : Sets shr .rax (fun t => t.get .rax >>> amount (t.get .rcx)) :=
  shiftDF.sets

def shifted (v k : UInt64) := v >>> (k % 64)

theorem shifted_eq (v k : UInt64) :
    v.toBitVec >>> amount k.toBitVec = (shifted v k).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [amount_eq, shifted, BitVec.toNat_ushiftRight]

def neFlag : Instr := .bitOps (.setcc .notEqual (.reg (.low .rax)))

def setNE (v : U64) (f : Flags) :=
  Bits.splice v 0 (Bits.ofBool 8 (Cond.notEqual.holds f))

theorem set_ne {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (k : Q (a.set .rax (setNE (a.gpr.get .rax) a.flags)) x.mem) :
    s.Computes neFlag a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

def neq (a b : UInt64) : UInt32 := if a = b then 0 else 1

theorem ne_correct (a b : UInt64) (f : Flags) :
    extendAL (setNE a.toBitVec (compareFlags a.toBitVec b.toBitVec f)) =
      (neq a b).toUInt64.toBitVec := by
  rw [setNE, extract]
  have eq : a.toBitVec - b.toBitVec = 0#64 ↔ a = b := by
    constructor
    · intro h
      suffices e : a.toBitVec = b.toBitVec from congrArg UInt64.ofBitVec e
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using congrArg (· + b.toBitVec) h
    · rintro rfl
      simp
  change Bits.ofBool 64 (!(a.toBitVec - b.toBitVec == 0#64)) = _
  by_cases h : a = b
  · subst b
    simp [neq]
    rfl
  · rw [Bool.eq_false_iff.mpr (mt (beq_iff_eq.mp) (mt eq.mp h)), neq, ite_eq_right h]
    rfl

#print axioms amount_eq
#print axioms shift
#print axioms shifted_eq
#print axioms ne_correct
end LeanExe.X86.Loop
