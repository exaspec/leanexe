module

public import DirectX86.LoadOps

/-! From a frame word to the registers used for the bounds decision. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def checksHead (code : List Byte) (pos i : Nat) (off : UInt32) : Bool :=
  matchesOp code pos 8 (load .rax (disp i)) &&
  matchesOp code (pos+8) 2 truncateA &&
  matchesOp code (pos+10) 5 (imm .rcx off.toBitVec) &&
  matchesOp code (pos+15) 3 (X86.Demo.alu .add .rax .rcx) &&
  matchesOp code (pos+18) 4 endPtr &&
  matchesOp code (pos+22) 5 (readData .rdx .r12 8) &&
  matchesOp code (pos+27) 4 pageShift

def sum (a off : UInt32) : U64 :=
  BitVec.ofNat 64 a.toNat + BitVec.ofNat 64 off.toNat

def preserve (a b : IntRegs) : Prop :=
  ∀ g, g ≠ Gpr.rax → g ≠ Gpr.rcx → g ≠ Gpr.rdx → b.gpr.get g = a.gpr.get g

structure PageCount (X : Setting) (r : IntRegs) (v : MachineView) (pages : Nat) : Prop where
  align : (r.gpr.get .r12 + 8).toNat % 8 = 0
  low : (r.gpr.get .r12 + 8).toNat < 2^47
  held : PointsTo v.kernel.space X.footprint v.mem .read (r.gpr.get .r12 + 8).toNat
    (Bits.toBytes (BitVec.ofNat 64 pages))

theorem widen (a : UInt32) : a.toBitVec.setWidth 64 = BitVec.ofNat 64 a.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem head {X : Setting} {r : IntRegs} {v : MachineView} {start pos n i pages : Nat}
    {code : List Byte} {sp : U64} {ws : Words} {a off : UInt32}
    (init : At X start code sp n ws pos r v)
    (lt : i < n) (value : ws i = a.toUInt64) (count : PageCount X r v pages)
    (ok : checksHead code pos i off = true) :
    Reaches X (fun b w => w = v ∧ b.rip = pc start (pos+31) ∧ preserve r b ∧
      b.gpr.get .rax = sum a off ∧ b.gpr.get .rcx = endAddr a off 8 ∧
      b.gpr.get .rdx = limit pages) 7 r v := by
  obtain ⟨rip, rsp, cells⟩ := init
  obtain ⟨align, low⟩ := cells.limits lt
  simp only [checksHead, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ld, trunc⟩, immediate⟩, add⟩, lea⟩, cnt⟩, shift⟩ := ok
  refine Slot.step cells.text cells.low ld rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) align low
      (cells.data i lt _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low trunc rfl fun _ _ _ _ _ => Slot.truncate ?_
  refine Slot.step cells.text cells.low immediate rfl fun _ _ _ _ _ => setImm ?_
  refine Slot.step cells.text cells.low add rfl fun _ _ _ _ _ =>
    Sets.alu .add _ _ _ _ fun _ => ?_
  refine Slot.step cells.text cells.low lea rfl fun _ _ _ _ _ =>
    endPtr_sets _ _ _ _ fun _ => ?_
  refine Slot.step cells.text cells.low cnt rfl fun _ _ _ plain restarts =>
    read (value := BitVec.ofNat 64 pages) plain restarts ?_ count.align count.low count.held ?_
  · simp [IntRegs.set, Table.get_set]
  refine Slot.step cells.text cells.low shift rfl fun _ _ _ _ _ =>
    pageShift_sets _ _ _ _ fun _ => ?_
  rw [Reaches]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro g ne nc nd
    simp [IntRegs.set, Table.get_set, ne, nc, nd]
  · simp [IntRegs.set, Table.get_set, value, widen, AluOp.apply, sum]
  · simp [IntRegs.set, Table.get_set, value, widen, AluOp.apply, endAddr]
  · simp [IntRegs.set, Table.get_set, limit]

#print axioms head

end LeanExe.X86.Bounds
