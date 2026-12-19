module

public import DirectX86.MaskShift

/-! Fetch and execute the stack forms of i64.shr_u and i64.ne. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def shiftOK (bytes : List Byte) (pos i : Nat) : Bool :=
  matchesOp bytes pos 8 (load .rax (disp i)) &&
  matchesOp bytes (pos+8) 8 (load .rcx (disp (i+1))) &&
  matchesOp bytes (pos+16) 3 shr &&
  matchesOp bytes (pos+19) 8 (store (disp i))

def shiftedWords (ws : Words) (i : Nat) :=
  put ws i (shifted (ws i) (ws (i+1)))

theorem shift_at {X : Setting} {start n i pos : Nat} {sp : U64} {code : List Byte}
    {r : IntRegs} {v : MachineView} {ws : Words}
    (h : At X start code sp n ws pos r v) (room : i+1 < n)
    (ok : shiftOK code pos i = true) :
    Reaches X (fun b w => At X start code sp n (shiftedWords ws i) (pos+27) b w ∧
      Keeps r b ∧ Outside X sp n v w) 4 r v := by
  obtain ⟨rip, rsp, cells⟩ := h
  have lt : i < n := by omega
  obtain ⟨al, low⟩ := cells.limits lt
  obtain ⟨al', low'⟩ := cells.limits room
  simp only [shiftOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,f⟩ := ok
  refine Slot.step cells.text cells.low a rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al low
      (cells.data i lt _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low b rfl fun _ _ _ plain restarts =>
    loadWord (value := (ws (i+1)).toBitVec) plain restarts ?_ al' low'
      (cells.data (i+1) room _ (.inl rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  refine Slot.step cells.text cells.low c rfl fun _ _ _ _ _ => shift _ _ _ _ fun _ => ?_
  refine Slot.step cells.text cells.low f rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws i).toBitVec) plain restarts ?_ al low (cells.data i lt _ (.inr rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa [IntRegs.set, Table.get_set, shifted_eq, shiftedWords, updated] using
      cells.update lt (shifted (ws i) (ws (i+1)))
  · intro g ne nc
    simp [IntRegs.set, Table.get_set, ne, nc]
  · simpa [IntRegs.set, Table.get_set, shifted_eq, updated] using
      cells.outside lt (shifted (ws i) (ws (i+1)))

#print axioms shift_at

def unequalOK (bytes : List Byte) (pos i : Nat) : Bool :=
  matchesOp bytes pos 8 (load .rax (disp i)) &&
  matchesOp bytes (pos+8) 8 (load .rcx (disp (i+1))) &&
  matchesOp bytes (pos+16) 3 cmp &&
  matchesOp bytes (pos+19) 3 neFlag &&
  matchesOp bytes (pos+22) 3 widen &&
  matchesOp bytes (pos+25) 8 (store (disp i))

def unequal (ws : Words) (i : Nat) :=
  put ws i (neq (ws i) (ws (i+1))).toUInt64

theorem unequal_at {X : Setting} {start n i pos : Nat} {sp : U64} {code : List Byte}
    {r : IntRegs} {v : MachineView} {ws : Words}
    (h : At X start code sp n ws pos r v) (room : i+1 < n)
    (ok : unequalOK code pos i = true) :
    Reaches X (fun b w => At X start code sp n (unequal ws i) (pos+33) b w ∧
      Keeps r b ∧ Outside X sp n v w) 6 r v := by
  obtain ⟨rip, rsp, cells⟩ := h
  have lt : i < n := by omega
  obtain ⟨al, low⟩ := cells.limits lt
  obtain ⟨al', low'⟩ := cells.limits room
  simp only [unequalOK, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  refine Slot.step cells.text cells.low a rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al low
      (cells.data i lt _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low b rfl fun _ _ _ plain restarts =>
    loadWord (value := (ws (i+1)).toBitVec) plain restarts ?_ al' low'
      (cells.data (i+1) room _ (.inl rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  refine Slot.step cells.text cells.low c rfl fun _ _ _ _ _ => compare ?_
  refine Slot.step cells.text cells.low d rfl fun _ _ _ _ _ => set_ne ?_
  refine Slot.step cells.text cells.low e rfl fun _ _ _ _ _ => extend ?_
  refine Slot.step cells.text cells.low f rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws i).toBitVec) plain restarts ?_ al low (cells.data i lt _ (.inr rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa [IntRegs.set, Table.get_set, ne_correct, unequal, updated] using
      cells.update lt (neq (ws i) (ws (i+1))).toUInt64
  · intro g ne nc
    simp [IntRegs.set, Table.get_set, ne, nc]
  · simpa [IntRegs.set, Table.get_set, ne_correct, updated] using
      cells.outside lt (neq (ws i) (ws (i+1))).toUInt64

#print axioms unequal_at

end LeanExe.X86.Loop
