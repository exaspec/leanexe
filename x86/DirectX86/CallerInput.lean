module

public import DirectX86.CallerRun

/-! Transport a prepared layout across code which computes the arguments
in the caller's frame. No assumptions about their prior values. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

theorem Cells.dropCode {X : Setting} {v : MachineView} {start n : Nat}
    {pre post : List Byte} {sp : U64} {ws : Words}
    (h : Cells X start (pre ++ post) sp n ws v) :
    Cells X (start+pre.length) post sp n ws v := by
  have top := h.before
  rw [List.length_append, ← Nat.add_assoc] at top
  have text := h.text.drop pre.length
  rw [List.drop_left] at text
  exact ⟨h.apart, top, h.aligned, h.room, text, h.data⟩

end LeanExe.X86.Slot

namespace LeanExe.X86.Link
open LeanExe.X86.Dispatch LeanExe.X86.Slot

theorem PreparedCall.arguments {X : Setting} {a b : IntRegs} {v w : MachineView}
    {exe : Disk} {pos len size n target m slot start slots : Nat} {code : List Byte}
    {sp frame p balance : U64} {saves args scratch old ws : Words}
    (ready : PreparedCall exe pos len size n X (prepare a slot) v target m sp frame p
      (addr (a.gpr.get .rsp) slot) balance saves args scratch)
    (context : CallerFrame X a v start slots slot m code old p frame)
    (kept : Keeps a b) (out : Outside X (a.gpr.get .rsp) slots v w)
    (after : Cells X start code (a.gpr.get .rsp) slots ws w) :
    PreparedCall exe pos len size n X (prepare b slot) w target m sp frame p
      (addr (b.gpr.get .rsp) slot) balance saves (fromSlot ws slot) scratch := by
  have rsp := kept .rsp (by decide) (by decide)
  have r12 := kept .r12 (by decide) (by decide)
  have top : a.gpr.get .rsp = sp + 24 := by simpa [prepare, Table.get_set] using ready.rsp
  have below : (a.gpr.get .rsp).toNat = sp.toNat + 24 := by
    have room := ready.saves.room
    change BitVec.toNat sp + 8*3 < 2^47 at room
    rw [top]
    simp [BitVec.toNat_add]
    omega
  have pre := ready.saves.before
  have stack := ready.stack
  have saved := out.cells ready.saves (by omega) (.inl (by omega))
  have reserved := out.cells ready.frame (by omega) (.inl (by omega))
  have vec := after.vector context.space context.fits
  rw [rsp]
  refine ⟨?_, ?_, ?_, ?_, ready.alloc, out.field ready.funds context.disjoint, saved, reserved,
    ⟨vec.apart, ready.vector.before, vec.aligned, vec.room, saved.text, vec.data⟩,
    ready.codeField, stack, ready.fieldStack, ready.vectorField, ready.vectorStack⟩
  · simpa [prepare, Table.get_set, rsp] using top
  · simpa [prepare, Table.get_set, r12] using ready.instanceLow
  · simpa [prepare, Table.get_set, r12] using ready.field
  · simp [prepare, Table.get_set, rsp]

#print axioms Cells.dropCode
#print axioms PreparedCall.arguments

end LeanExe.X86.Link
