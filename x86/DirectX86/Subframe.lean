module

public import DirectX86.NestedMemory

/-! Reserve a callee's stack footprint before the enclosing invocation.
Transport the permissions through the caller's prologue and local stores. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot

structure Subframe (exe : Disk) (pos len size n : Nat) (X : Setting) (v : MachineView)
    (start : Nat) (sp low base p : U64) (saves scratch : Words) : Prop where
  returnStack : Cells X start (exe.codeSlice pos len) sp 3 saves v
  reserved : Cells X start (exe.codeSlice pos len) low n scratch v
  adjacent : base = sp + 24
  alloc : sp - Bits.ofNat 64 size = low
  stack : low.toNat + 8*n ≤ sp.toNat
  field : p.toNat + 8 ≤ low.toNat ∨ sp.toNat + 24 ≤ p.toNat
  codeField : start + len ≤ p.toNat

variable {exe : Disk} {pos len size n : Nat} {X : Setting} {v w : MachineView}
    {start : Nat} {sp low base p : U64} {saves scratch : Words}

theorem Subframe.top (f : Subframe exe pos len size n X v start sp low base p saves scratch) :
    base.toNat = sp.toNat + 24 := by
  have room := f.returnStack.room
  change BitVec.toNat sp + 8*3 < 2^47 at room
  rw [f.adjacent]
  simp [BitVec.toNat_add]
  omega

theorem Subframe.active (f : Subframe exe pos len size n X v start sp low base p saves scratch)
    {a : IntRegs} {charge slots : Nat} {outer balance : U64}
    (room : outer.toNat + 24 < 2^47) (stack : base.toNat + 8*slots ≤ outer.toNat)
    (pre : Outside X base slots (FrameContract.activeView v a outer p balance charge) w) :
    Subframe exe pos len size n X w start sp low base p saves scratch := by
  have ends := f.reserved.before
  have bound := f.codeField
  rw [← Disk.codeSliceLength exe pos len] at bound
  have fits := f.stack
  have sep := f.field
  have top := f.top
  have load : ∀ {addr count words}, Cells X start (exe.codeSlice pos len) addr count words v →
      low.toNat ≤ addr.toNat → addr.toNat + 8*count ≤ base.toNat →
      Cells X start (exe.codeSlice pos len) addr count words w := by
    intro addr count words cells lo hi
    exact pre.cells (Outside.entryCells cells room (by omega) (by omega) (by omega) (by omega))
      (by omega) (.inl hi)
  exact ⟨load f.returnStack (by omega) (by omega), load f.reserved (by omega) (by omega),
    f.adjacent, f.alloc, fits, sep, f.codeField⟩

theorem Subframe.prepareCall (f : Subframe exe pos len size n X v start sp low base p saves scratch)
    {a : IntRegs} {balance : U64} {here slots slot count : Nat} {code : List Byte} {ws : Words}
    (rsp : a.gpr.get .rsp = base) (instanceLow : (a.gpr.get .r12).toNat + 40 ≤ 2^47)
    (field : a.gpr.get .r12 + 32 = p) (funds : Budget.Field X v p balance)
    (context : CallerFrame X a v here slots slot count code ws p low) :
    PreparedCall exe pos len size n X (prepare a slot) v start count sp low p
      (addr (a.gpr.get .rsp) slot) balance saves (fromSlot ws slot) scratch := by
  have cells := context.old.vector context.space context.fits
  have pointer := context.old.address (i := slot) (by have := context.fits; have := context.space; omega)
  have top := f.top
  have sep := f.field
  have ends := f.reserved.before
  have stack := f.stack
  have disjoint := context.disjoint
  have fits := context.fits
  rw [rsp] at cells pointer disjoint ⊢
  refine ⟨?_, ?_, ?_, ?_, f.alloc, funds, f.returnStack, f.reserved,
    ⟨cells.apart, by omega, cells.aligned, cells.room, f.reserved.text, cells.data⟩,
    f.codeField, stack, sep, by omega, by omega⟩
  · simpa [prepare, Table.get_set, rsp] using f.adjacent
  · simpa [prepare, Table.get_set] using instanceLow
  · simpa [prepare, Table.get_set] using field
  · simp [prepare, Table.get_set, rsp]

#print axioms Subframe.top
#print axioms Subframe.active
#print axioms Subframe.prepareCall

end LeanExe.X86.Link
