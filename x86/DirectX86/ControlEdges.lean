module

public import DirectX86.GuardBranch

/-! Native branch edges after relocation, including negative displacements.
The destination is an offset in the same mapped text as the source. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Native.Control
open LeanExe.X86.Slot LeanExe.X86.Dispatch LeanExe.X86.Loop

def rel64 (next dst : Nat) : U64 := BitVec.ofNat 64 dst - BitVec.ofNat 64 next

def jmpOK (text : List Byte) (off dst : Nat) : Bool :=
  dst ≤ text.length && matchesOp text off 5 (goto (rel64 (off+5) dst))

def testOK (text : List Byte) (off slot dst : Nat) : Bool :=
  dst ≤ text.length &&
  matchesOp text off 8 (load .rax (disp slot)) &&
  matchesOp text (off+8) 2 test &&
  matchesOp text (off+10) 6 (.branch (.jcc .equal .b64 (rel64 (off+16) dst)))

theorem relative (base next dst : Nat) :
    pc base next + rel64 next dst = pc base dst := by
  unfold pc Bits.ofNat rel64
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 next),
    BitVec.sub_add_cancel]

variable {X : Setting} {base n off slot dst : Nat} {sp : U64} {text : List Byte}
  {a : IntRegs} {v : MachineView} {ws : Words}

theorem jumpDF (atPC : At X base text sp n ws off a v) (ok : jmpOK text off dst = true) :
    Reaches X (fun b w => At X base text sp n ws dst b w ∧ b.gpr = a.gpr ∧ b.flags = a.flags ∧ w = v) 1 a v := by
  obtain ⟨rip, rsp, cells⟩ := atPC
  simp only [jmpOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have low : (pc base (off+5) + rel64 (off+5) dst).toNat < 2^47 := by
    rw [relative]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by have := cells.low; omega)
  refine Slot.step cells.text cells.low ok.2 rip fun _ _ _ _ _ => jumpTo low ?_
  rw [Reaches]
  exact ⟨⟨relative .., rsp, cells⟩, rfl, rfl, rfl⟩

theorem jump (atPC : At X base text sp n ws off a v) (ok : jmpOK text off dst = true) :
    Reaches X (fun b w => At X base text sp n ws dst b w ∧ b.gpr = a.gpr ∧ w = v) 1 a v := by
  exact (jumpDF atPC ok).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩

theorem branch {x : UInt32} (atPC : At X base text sp n ws off a v)
    (lt : slot < n) (value : ws slot = x.toUInt64) (ok : testOK text off slot dst = true) :
    Reaches X (fun b w => At X base text sp n ws (if x = 0 then dst else off+16) b w ∧
      Keeps a b ∧ w = v) 3 a v := by
  obtain ⟨rip, rsp, cells⟩ := atPC
  obtain ⟨al, low⟩ := cells.limits lt
  simp only [testOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨bound, ld⟩, check⟩, go⟩ := ok
  have dest : (pc base (off+16) + rel64 (off+16) dst).toNat < 2^47 := by
    rw [relative]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by have := cells.low; omega)
  refine Slot.step cells.text cells.low ld rip fun _ _ _ plain restarts =>
    loadWord (value := (ws slot).toBitVec) plain restarts (by rw [rsp]; rfl) al low
      (cells.data slot lt _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low check rfl fun _ _ _ _ _ => zero fun f flag => ?_
  have isZero : Cond.equal.holds f = true ↔ x = 0 := by
    change f.zf = true ↔ _
    rw [flag]
    simp [IntRegs.set, Table.get_set, value]
    exact ⟨fun h => congrArg UInt32.ofBitVec h, fun h => congrArg UInt32.toBitVec h⟩
  refine Slot.step cells.text cells.low go rfl fun _ _ _ _ _ =>
    .jcc dest (fun yes => ?_) fun no => ?_
  · rw [Reaches, ite_eq_left (isZero.mp yes)]
    refine ⟨⟨relative .., ?_, cells⟩, ?_, rfl⟩
    · simp [IntRegs.set, Table.get_set, rsp]
    · intro g ne _
      simp [IntRegs.set, Table.get_set, ne]
  · rw [Reaches, ite_eq_right (mt isZero.mpr (Bool.eq_false_iff.mp no))]
    refine ⟨⟨rfl, ?_, cells⟩, ?_, rfl⟩
    · simp [IntRegs.set, Table.get_set, rsp]
    · intro g ne _
      simp [IntRegs.set, Table.get_set, ne]

#print axioms jump
#print axioms branch

end LeanExe.X86.Native.Control
