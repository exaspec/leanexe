module

public import DirectX86.StoreOps
public import DirectX86.CopyIn

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Global
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Bounds

def getOK (code : List Byte) (off index slot : Nat) : Bool :=
  matchesOp code off 5 (readData .rcx .r12 24) &&
  matchesOp code (off+5) 7 (readData .rax .rcx (disp index)) &&
  matchesOp code (off+12) 8 (store (disp slot))

def setOK (code : List Byte) (off index slot : Nat) : Bool :=
  matchesOp code off 5 (readData .rcx .r12 24) &&
  matchesOp code (off+5) 8 (load .rax (disp slot)) &&
  matchesOp code (off+13) 7 (storeAt .rcx .rax (disp index))

variable {X : Setting} {a : IntRegs} {v : MachineView}
    {start off n m i j : Nat} {code : List Byte} {sp base : U64} {ws gs : Words}

theorem getWord (atPC : At X start code sp n ws off a v)
    (ptr : Readable X v (a.gpr.get .r12 + 24) base)
    (globals : Cells X start code base m gs v) (idx : i < m) (slot : j < n)
    (ok : getOK code off i j = true) :
    Reaches X (fun b w => At X start code sp n (put ws j (gs i)) (off+20) b w ∧
      Keeps a b ∧ b.flags.df = a.flags.df ∧ Outside X sp n v w) 3 a v := by
  obtain ⟨rip, rsp, cells⟩ := atPC
  obtain ⟨align, low⟩ := globals.limits idx
  obtain ⟨aligned, below⟩ := cells.limits slot
  simp only [getOK, Bool.and_eq_true] at ok
  refine Slot.step cells.text cells.low ok.1.1 rip fun _ _ _ plain restarts =>
    Bounds.read (value := base) plain restarts rfl ptr.1 ptr.2.1 ptr.2.2 ?_
  refine Slot.step cells.text cells.low ok.1.2 rfl fun _ _ _ plain restarts =>
    Bounds.read (value := (gs i).toBitVec) plain restarts ?_ align low
      (globals.data i idx _ (.inl rfl)) ?_
  · simp [IntRegs.set, Table.get_set, addr]
  refine Slot.step cells.text cells.low ok.2 rfl fun _ _ _ plain restarts =>
    storeWord (value := (ws j).toBitVec) plain restarts ?_ aligned below
      (cells.data j slot _ (.inr rfl)) ?_
  · simp [IntRegs.set, Table.get_set, rsp, addr]
  rw [Reaches]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, rfl, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.update slot (gs i)
  · intro g ne nc
    simp [IntRegs.set, Table.get_set, ne, nc]
  · simpa only [IntRegs.set, Table.get_set_self, updated] using cells.outside slot (gs i)

theorem setWord (atPC : At X start code sp n ws off a v)
    (ptr : Readable X v (a.gpr.get .r12 + 24) base)
    (globals : Cells X start code base m gs v) (idx : i < m) (slot : j < n)
    (sep : Separate sp n (addr base i)) (ok : setOK code off i j = true) :
    Reaches X (fun b w => At X start code sp n ws (off+20) b w ∧ Keeps a b ∧
      b.flags.df = a.flags.df ∧ Cells X start code base m (put gs i (ws j)) w ∧ Outside X (addr base i) 1 v w) 3 a v := by
  obtain ⟨rip, rsp, cells⟩ := atPC
  obtain ⟨align, low⟩ := globals.limits idx
  obtain ⟨aligned, below⟩ := cells.limits slot
  simp only [setOK, Bool.and_eq_true] at ok
  refine Slot.step cells.text cells.low ok.1.1 rip fun _ _ _ plain restarts =>
    Bounds.read (value := base) plain restarts rfl ptr.1 ptr.2.1 ptr.2.2 ?_
  refine Slot.step cells.text cells.low ok.1.2 rfl fun _ _ _ plain restarts =>
    loadWord (value := (ws j).toBitVec) plain restarts ?_ aligned below
      (cells.data j slot _ (.inl rfl)) ?_
  · simp [IntRegs.set, Table.get_set, rsp, addr]
  refine Slot.step cells.text cells.low ok.2 rfl fun _ _ _ plain restarts =>
    storeAt_run (value := (gs i).toBitVec) plain restarts ?_ align low
      (globals.data i idx _ (.inr rfl)) ?_
  · simp [IntRegs.set, Table.get_set, addr]
  rw [Reaches]
  have old : Writable X v (addr base i) (gs i).toBitVec :=
    ⟨⟨align, low, globals.data i idx _ (.inl rfl)⟩, globals.data i idx _ (.inr rfl)⟩
  have change := (write_word old cells.apart (ws j).toBitVec).2
  have before : start + code.length ≤ (addr base i).toNat := by
    rw [globals.address idx]
    exact Nat.le_trans globals.before (Nat.le_add_right _ _)
  simp only [IntRegs.set, Table.get_set_self]
  refine ⟨⟨rfl, ?_, write_frame cells sep (.inl before) _⟩, ?_, trivial, globals.update idx _, change⟩
  · simp [Table.get_set, rsp]
  · intro g ne nc
    simp [Table.get_set, ne, nc]

#print axioms getWord
#print axioms setWord

end LeanExe.X86.Global
