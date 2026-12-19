module

public import DirectX86.LoopBack
public import DirectX86.Bounds

/-! The i64.ge_u and i32 condition test used by counted loops. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def cmp : Instr := .arithmetic (.cmp .b64 (.reg (.low .rax) (.reg (.low .rcx))))
def flag : Instr := .bitOps (.setcc .aboveOrEqual (.reg (.low .rax)))
def widen : Instr := .move (.extend .unsigned .b32 .rax .b8 (.reg (.low .rax)))
def test : Instr := .arithmetic (.test .b32 (.reg (.low .rax)) (.reg (.low .rax)))
def skip : Instr := .branch (.jcc .equal .b64 5)

variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}

theorem compare (k : Q { a with flags := compareFlags (a.gpr.get .rax) (a.gpr.get .rcx) a.flags } x.mem) :
    s.Computes cmp a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

def setAL (v : U64) (f : Flags) :=
  Bits.splice v 0 (Bits.ofBool 8 (Cond.aboveOrEqual.holds f))

theorem set (k : Q (a.set .rax (setAL (a.gpr.get .rax) a.flags)) x.mem) :
    s.Computes flag a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

def extendAL (v : U64) : U64 := ((v.setWidth 8).setWidth 32).setWidth 64

theorem extend (k : Q (a.set .rax (extendAL (a.gpr.get .rax))) x.mem) :
    s.Computes widen a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem extract (v : U64) (b : Bool) :
    extendAL (Bits.splice v 0 (Bits.ofBool 8 b)) = Bits.ofBool 64 b := by
  cases b <;> simp [extendAL, Bits.splice, Bits.zext, Bits.slice, Bits.ofBool,
    Bits.ofNat, ← BitVec.xor_assoc]

def ge (a b : UInt64) : UInt32 := if a ≥ b then 1 else 0

theorem ge_correct (a b : UInt64) (f : Flags) :
    extendAL (setAL a.toBitVec (compareFlags a.toBitVec b.toBitVec f)) =
      (ge a b).toUInt64.toBitVec := by
  have borrow := Budget.carry a.toBitVec b.toBitVec f
  change _ ↔ a < b at borrow
  rw [setAL, extract]
  by_cases lt : a < b
  · have ne : ¬b ≤ a := Nat.not_le.mpr lt
    simp [Cond.holds, borrow.mpr lt, ge, ne]
    rfl
  · have no := Bool.eq_false_iff.mpr (mt borrow.mp lt)
    simp [Cond.holds, no, ge, show b ≤ a from Nat.le_of_not_lt lt]
    rfl

theorem zero (k : ∀ f : Flags, f.zf = ((a.gpr.get .rax).setWidth 32 == 0#32) →
    Q {a with flags := f} x.mem) : s.Computes test a x Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := ((intRegs r.user).gpr.get .rax).setWidth 32)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl⟩⟩

#print axioms ge_correct
#print axioms zero

end LeanExe.X86.Loop
