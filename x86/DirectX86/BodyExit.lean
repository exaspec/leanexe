module

public import DirectX86.GlobalWord
public import DirectX86.ControlEdges

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Copy
open Dispatch Native Slot Bounds

variable {X : Setting} {a : IntRegs} {v : MachineView} {start n m off i len : Nat}
    {code : List Byte} {sp q : U64} {ws args : Words}

def saveOK (code : List Byte) (off i : Nat) :=
  matchesOp code off 8 (load .rax (disp i)) && matchesOp code (off+8) 4 writeResult

theorem saveFirst (atPC : At X start code sp n ws off a v) (slot : i < n)
    (dst : Cells X start code q m args v) (space : 0 < m) (ptr : a.gpr.get .r13 = q)
    (sep : Separate sp n q) (ok : saveOK code off i = true) :
    Reaches X (fun b w => At X start code sp n ws (off+12) b w ∧ Keeps a b ∧
      b.flags.df = a.flags.df ∧ Cells X start code q m (put args 0 (ws i)) w ∧
      Outside X q 1 v w) 2 a v := by
  obtain ⟨rip, rsp, src⟩ := atPC
  obtain ⟨al, lo⟩ := src.limits slot
  have first : addr q 0 = q := by simp [addr, disp, Bits.ofNat]
  have wr := dst.data 0 space .write (.inr rfl)
  have rd := dst.data 0 space .read (.inl rfl)
  rw [first] at wr rd
  have low : q.toNat < 2^47 := by have := dst.room; omega
  simp only [saveOK, Bool.and_eq_true] at ok
  refine Slot.step src.text src.low ok.1 rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl)
      al lo (src.data i slot _ (.inl rfl)) ?_
  refine Slot.step src.text src.low ok.2 rfl fun _ _ _ plain restarts =>
    write plain restarts (by simp [IntRegs.set, Table.get_set, ptr]) dst.aligned low wr ?_
  rw [Reaches]
  have cell : Writable X v q (args 0).toBitVec := ⟨⟨dst.aligned, low, rd⟩, wr⟩
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, rfl, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simp only [IntRegs.set, Table.get_set_self]
    exact write_frame src sep (.inl dst.before) _
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]
  · simpa only [IntRegs.set, Table.get_set_self, updated, first] using dst.update space (ws i)
  · simp only [IntRegs.set, Table.get_set_self]
    exact (write_word cell dst.apart (ws i).toBitVec).2

def exitOK (code : List Byte) (off len : Nat) (op : Instr) :=
  matchesOp code off len op && Control.jmpOK code (off+len) code.length

theorem statusDF (status : BitVec 32) :
    SetsKeepingDF (imm .rax status) .rax (fun _ => status.setWidth 64) :=
  fun _ _ _ _ k => setImm (k _ rfl)

theorem exitToRefund {op : Instr} {status : U64}
    (atPC : At X start code sp n ws off a v)
    (sets : SetsKeepingDF op .rax (fun _ => status))
    (ok : exitOK code off len op = true) :
    Reaches X (fun b w => At X start code sp n ws code.length b w ∧ Keeps a b ∧
      b.flags.df = a.flags.df ∧ b.gpr.get .rax = status ∧ w = v) 2 a v := by
  obtain ⟨rip, rsp, cells⟩ := atPC
  simp only [exitOK, Bool.and_eq_true] at ok
  refine Slot.step cells.text cells.low ok.1 rip fun _ _ _ _ _ => sets _ _ _ _ fun f df => ?_
  have here : At X start code sp n ws (off+len)
      { a.set .rax status with rip := pc start (off+len), flags := f } v :=
    ⟨rfl, by simp [IntRegs.set, Table.get_set, rsp], cells⟩
  refine (Control.jumpDF here ok.2).mono ?_
  rintro b w ⟨dst, regs, flags, rfl⟩
  refine ⟨dst, ?_, by rw [flags]; exact df, ?_, rfl⟩
  · intro g ne _
    simp [regs, IntRegs.set, Table.get_set, ne]
  · simp [regs, IntRegs.set, Table.get_set]

#print axioms saveFirst
#print axioms exitToRefund

end LeanExe.X86.Copy
