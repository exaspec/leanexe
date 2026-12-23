module

public import DirectX86.CallSetup

/-! After a call, test the low 32 bits of the returned status. On
failure branch directly to the refund code, keeping the error intact. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem statusFlag {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    (k : ∀ f : Flags, f.zf = ((a.gpr.get .rax).setWidth 32 == 0#32) →
      Q { a with flags := f } x.mem) :
    s.Computes testStatus a x Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := ((intRegs r.user).gpr.get .rax).setWidth 32)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl⟩⟩

theorem status {X : Setting} {a : IntRegs} {v : MachineView} {bytes : List Byte}
    {start : Nat} {offset : U64}
    (ok : statusOK bytes offset = true)
    (rip : a.rip = pc start 0)
    (low : start+8 < 2^47)
    (target : (pc start 8 + offset).toNat < 2^47)
    (held : PointsTo v.kernel.space X.footprint v.mem .execute start bytes) :
    Reaches X (fun b w => w = v ∧ b.gpr = a.gpr ∧
      b.rip = if (a.gpr.get .rax).setWidth 32 = 0 then pc start 8 else pc start 8 + offset)
      2 a v := by
  simp only [statusOK, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨len, test⟩, jump⟩ := ok
  have room : start + bytes.length < 2^47 := by omega
  refine Slot.step held room test rip fun _ _ _ _ _ => statusFlag fun f z => ?_
  refine Slot.step held room jump rfl fun _ _ _ _ _ =>
    .jcc target (fun taken => ?_) fun skipped => ?_
  · change (!f.zf) = true at taken
    change f.zf = ((a.gpr.get .rax).setWidth 32 == 0#32) at z
    simp [z] at taken
    rw [Reaches]
    exact ⟨rfl, rfl, (ite_eq_right taken).symm⟩
  · change (!f.zf) = false at skipped
    change f.zf = ((a.gpr.get .rax).setWidth 32 == 0#32) at z
    simp [z] at skipped
    rw [Reaches]
    exact ⟨rfl, rfl, (ite_eq_left skipped).symm⟩

#print axioms status

end LeanExe.X86.Link
