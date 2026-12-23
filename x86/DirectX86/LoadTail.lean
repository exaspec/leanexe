module

public import DirectX86.LoadHead

/-! After the successful guard, relocate the address, load from linear
memory and overwrite the operand slot. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def checksTail (code : List Byte) (pos i : Nat) : Bool :=
  matchesOp code pos 4 relocate &&
  matchesOp code (pos+4) 3 (readData .rax .rax 0) &&
  matchesOp code (pos+7) 8 (store (disp i))

def Readable (X : Setting) (v : MachineView) (p word : U64) : Prop :=
  p.toNat % 8 = 0 ∧ p.toNat < 2^47 ∧
    PointsTo v.kernel.space X.footprint v.mem .read p.toNat word.toBytes

def Mapped (X : Setting) (v : MachineView) (ctx offset : U64) (word : UInt64) : Prop :=
  ∃ base, Readable X v ctx base ∧ Readable X v (offset + base) word.toBitVec

theorem tail {X : Setting} {r : IntRegs} {v : MachineView} {start pos n i : Nat}
    {code : List Byte} {sp : U64} {ws : Words} {word : UInt64}
    (init : At X start code sp n ws pos r v)
    (lt : i < n) (data : Mapped X v (r.gpr.get .r12) (r.gpr.get .rax) word)
    (ok : checksTail code pos i = true) :
    Reaches X (fun b w => At X start code sp n (put ws i word) (pos+15) b w ∧
      Keeps r b ∧ Outside X sp n v w) 3 r v := by
  obtain ⟨rip, rsp, cells⟩ := init
  obtain ⟨align, low⟩ := cells.limits lt
  obtain ⟨base, ⟨al, lo, ptr⟩, aligned, below, val⟩ := data
  simp only [checksTail, Bool.and_eq_true] at ok
  obtain ⟨⟨plus, ld⟩, save⟩ := ok
  refine Slot.step cells.text cells.low plus rip fun _ _ _ plain restarts =>
    relocate_addr (value := base) plain restarts rfl al lo ptr fun _ => ?_
  refine Slot.step cells.text cells.low ld rfl fun _ _ _ plain restarts =>
    read (value := word.toBitVec) plain restarts ?_ aligned below val ?_
  · simp [IntRegs.set, Table.get_set]
  refine Slot.step cells.text cells.low save rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws i).toBitVec) plain restarts ?_ align low (cells.data i lt _ (.inr rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.update lt word
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.outside lt word

#print axioms tail

end LeanExe.X86.Bounds
