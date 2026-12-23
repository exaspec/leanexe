module

public import DirectX86.ElfSegments

@[expose] public section

namespace LeanExe.X86.Link
open _root_.X86 _root_.X86.User _root_.X86.User.Linux _root_.X86.Demo Execution Dispatch

set_option maxRecDepth 12000

variable {e : Disk} {im : ProcessImage} {boot : Boot} {os : Linux.Launch}
    {g : Elf.Segment} {addr len off flags : Nat} {kind : AccessKind} {X : Setting}

theorem Disk.inImage_of_valid (file : e.accepted = true)
    (h : im.Valid boot e.asFile os) : e.inImage im.program.elf = true := by
  simpa only [accepted,h.parsed.2,Option.any_some] using file

theorem Disk.static_image (info : e.inImage im.program.elf = true)
    (h : im.Valid boot e.asFile os) :
    im.program.base = 0 ∧ EntryRegs (e.read 24 8) im.regs := by
  simp only [inImage,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at info
  obtain ⟨⟨⟨exe,static⟩,entry⟩,_⟩ := info
  have fixed := h.placed.2 exe
  have regs := h.regs
  rw [h.interpreter.static static] at regs
  refine ⟨fixed,?_⟩
  simpa only [Option.getD_none,Image.entry,fixed,Nat.zero_add,entry] using regs

theorem Disk.byte_of_segment (low : g.addr ≤ addr) (high : addr+len ≤ g.addr+g.fileSize)
    (inside : g.fileSize ≤ g.memSize) (backed : g.offset+g.fileSize ≤ e.size)
    (loc : off = g.offset+(addr-g.addr)) {k b}
    (at_k : ((e.bytes off len).map UInt8.toBitVec)[k]? = some b) :
    g.contains (addr+k) = true ∧ g.byte e.asFile (addr+k) = b := by
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp at_k
  have lt : k < len := by simpa [bytes] using bound
  have covers := covers_offset (g := g) (k := addr+k-g.addr) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at covers
  refine ⟨covers,?_⟩
  have nonzero : g.fileSize ≠ 0 := by omega
  have zero : ¬ g.addr + g.fileSize ≤ addr + k := by omega
  have small : off + k < e.asFile.size := by change _ < e.size; omega
  rw [Elf.Segment.byte,show g.offset + (addr + k) - g.addr = off+k by omega]
  simp only [bytes,List.getElem_map,List.getElem_range] at eq
  simp [nonzero,leb_iff,ltb_iff,zero,File.get,small]
  exact eq

theorem Disk.zero_of_segment (low : g.addr+g.fileSize ≤ addr)
    (high : addr < g.addr+g.memSize) :
    g.contains addr = true ∧ g.byte e.asFile addr = 0#8 := by
  have covers := covers_offset (g := g) (k := addr-g.addr) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at covers
  have lt : g.fileSize < g.memSize := by omega
  exact ⟨covers,by simp [Elf.Segment.byte,ltb_iff,leb_iff,lt,low]⟩

#print axioms Disk.static_image
#print axioms Disk.byte_of_segment

end LeanExe.X86.Link
