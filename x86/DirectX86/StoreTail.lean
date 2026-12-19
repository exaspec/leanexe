module

public import DirectX86.StoreOps

/-! The last three instructions of a successful i64.store. -/

@[expose] public section

open X86 X86.Insn X86.User X86.Demo
namespace LeanExe.X86.Bounds
open LeanExe.X86.Dispatch LeanExe.X86.Slot

def storesTail (code : List Byte) (pos i : Nat) : Bool :=
  matchesOp code pos 4 relocate &&
  matchesOp code (pos+4) 8 (load .rcx (disp (i+1))) &&
  matchesOp code (pos+12) 3 writeData

structure Destination (X : Setting) (v : MachineView) (ctx offset sp : U64)
    (n start length : Nat) (base old : U64) : Prop where
  ptr : Readable X v ctx base
  data : Writable X v (offset+base) old
  frame : Separate sp n (offset+base)
  text : start + length ≤ (offset+base).toNat ∨ (offset+base).toNat + 8 ≤ start

structure Stored (X : Setting) (p word : U64) (v w : MachineView) : Prop where
  equal : w = writeAt v p word
  data : Writable X w p word
  outside : Outside X p 1 v w

theorem store_tail {X : Setting} {r : IntRegs} {v : MachineView} {start pos n i : Nat}
    {code : List Byte} {sp base old : U64} {ws : Words}
    (init : At X start code sp n ws pos r v) (lt : i+1 < n)
    (data : Destination X v (r.gpr.get .r12) (r.gpr.get .rax) sp n start code.length base old)
    (ok : storesTail code pos i = true) :
    Reaches X (fun b w => At X start code sp n ws (pos+15) b w ∧ Keeps r b ∧
      Stored X (r.gpr.get .rax + base) (ws (i+1)).toBitVec v w) 3 r v := by
  obtain ⟨rip, rsp, cells⟩ := init
  obtain ⟨al, lo, ptr⟩ := data.ptr
  obtain ⟨align, low⟩ := cells.limits lt
  simp only [storesTail, Bool.and_eq_true] at ok
  obtain ⟨⟨plus, ld⟩, save⟩ := ok
  refine Slot.step cells.text cells.low plus rip fun _ _ _ plain restarts =>
    relocate_addr (value := base) plain restarts rfl al lo ptr fun _ => ?_
  refine Slot.step cells.text cells.low ld rfl fun _ _ _ plain restarts =>
    loadWord (value := (ws (i+1)).toBitVec) plain restarts ?_ align low
      (cells.data (i+1) lt _ (.inl rfl)) ?_
  · simp [addr, IntRegs.set, Table.get_set, rsp]
  refine Slot.step cells.text cells.low save rfl fun _ _ _ plain restarts =>
    store_data (value := old) plain restarts ?_ data.data.1.1 data.data.1.2.1 data.data.2 ?_
  · simp [IntRegs.set, Table.get_set]
  rw [Reaches]
  have effect := write_word data.data cells.apart (ws (i+1)).toBitVec
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · simpa only [IntRegs.set, Table.get_set_self, writeAt] using
      write_frame cells data.frame data.text (ws (i+1)).toBitVec
  · intro g ne nc
    simp [IntRegs.set, Table.get_set, ne, nc]
  · exact ⟨rfl, effect.1, effect.2⟩

#print axioms store_tail

end LeanExe.X86.Bounds
