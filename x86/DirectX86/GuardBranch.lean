module

public import DirectX86.GuardOps

/-! The conditional branch following a zero-extended i32 result. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def branchOK (code : List Byte) (pos i extra : Nat) : Bool :=
  matchesOp code pos 8 (load .rax (disp i)) &&
  matchesOp code (pos+8) 2 test &&
  matchesOp code (pos+10) 6 skip &&
  matchesOp code (pos+16) 5 (goto (BitVec.ofNat 64 extra))

def after (pos extra : Nat) (x : UInt32) := if x = 0 then pos+21 else pos+21+extra

def cost (x : UInt32) : Nat := if x = 0 then 3 else 4

private theorem zf_eq (x : UInt32) :
    (x.toUInt64.toBitVec.setWidth 32 == 0#32) = true ↔ x = 0 := by
  rw [beq_iff_eq]
  simp
  exact ⟨fun h => congrArg UInt32.ofBitVec h, fun h => congrArg UInt32.toBitVec h⟩

theorem choose {X : Setting} {start n i pos extra : Nat} {sp : U64} {code : List Byte}
    {r : IntRegs} {v : MachineView} {ws : Words} {x : UInt32}
    (h : At X start code sp n ws pos r v) (lt : i < n) (val : ws i = x.toUInt64)
    (ok : branchOK code pos i extra = true) (fits : pos+21+extra ≤ code.length) :
    Reaches X (fun b w => At X start code sp n ws (after pos extra x) b w ∧
      Keeps r b ∧ w = v) (cost x) r v := by
  obtain ⟨rip, rsp, cells⟩ := h
  obtain ⟨al, low⟩ := cells.limits lt
  simp only [branchOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ld, check⟩, skipOp⟩, go⟩ := ok
  have room := cells.low
  have skipEq : pc start (pos+16) + 5 = pc start (pos+21) := (BitVec.ofNat_add ..).symm
  have skipLow : (pc start (pos+16) + 5).toNat < 2^47 := by
    rw [skipEq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have target : pc start (pos+21) + BitVec.ofNat 64 extra = pc start (pos+21+extra) := by
    unfold pc Bits.ofNat
    rw [← BitVec.ofNat_add, Nat.add_assoc]
  have destLow : (pc start (pos+21) + BitVec.ofNat 64 extra).toNat < 2^47 := by
    rw [target]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  rw [show cost x = (if x = 0 then 0 else 1) + 1 + 1 + 1 by unfold cost; split <;> rfl]
  refine Slot.step cells.text room ld rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al low
      (cells.data i lt _ (.inl rfl)) ?_
  refine Slot.step cells.text room check rfl fun _ _ _ _ _ => zero fun f flag => ?_
  have testEq : Cond.equal.holds f = true ↔ x = 0 := by
    change f.zf = true ↔ _
    rw [flag]
    simp only [IntRegs.set, Table.get_set_self, val, zf_eq]
  refine Slot.step cells.text room skipOp rfl fun _ _ _ _ _ =>
    .jcc skipLow (fun yes => ?_) fun no => ?_
  · have isZero := testEq.mp yes
    rw [ite_eq_left isZero, Reaches, after, ite_eq_left isZero]
    refine ⟨⟨skipEq, ?_, cells⟩, ?_, rfl⟩
    · simp [IntRegs.set, Table.get_set, rsp]
    · intro g ne _
      simp [IntRegs.set, Table.get_set, ne]
  · have nz := mt testEq.mpr (Bool.eq_false_iff.mp no)
    rw [ite_eq_right nz]
    refine Slot.step cells.text room go rfl fun _ _ _ _ _ => jumpTo destLow ?_
    rw [Reaches, after, ite_eq_right nz]
    refine ⟨⟨target, ?_, cells⟩, ?_, rfl⟩
    · simp [IntRegs.set, Table.get_set, rsp]
    · intro g ne _
      simp [IntRegs.set, Table.get_set, ne]

#print axioms choose

end LeanExe.X86.Loop
