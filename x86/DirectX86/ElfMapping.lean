module

public import DirectX86.ElfBytes
public import DirectX86.MappedBytes

@[expose] public section

namespace LeanExe.X86.Link
open _root_.X86 _root_.X86.User _root_.X86.User.Linux _root_.X86.Demo Execution Dispatch

set_option maxRecDepth 12000

variable {e : Disk} {im : ProcessImage} {boot : Boot} {os : Linux.Launch}
    {g : Elf.Segment} {addr len off flags : Nat} {kind : AccessKind} {X : Setting}

theorem Disk.pointed (info : e.inImage im.program.elf = true)
    (h : im.Valid boot e.asFile os) (apart : im.pages.space.Apart)
    (found : e.mapped addr len flags = some off)
    (access : usable (flags == 6) (flags == 5) kind = true) :
    PointsTo im.pages.space im.pages.space.footprint im.contents kind addr
      ((e.bytes off len).map UInt8.toBitVec) := by
  obtain ⟨g,mem,read,write,exec,low,high,size,fits,loc⟩ := mapped_segment info found
  apply h.holds apart (static_image info h).1 mem read (by rw [write,exec]; exact access)
  intro k b at_k
  rw [h.parsed.1]
  exact byte_of_segment low high size fits loc at_k

theorem Disk.cleared (info : e.inImage im.program.elf = true)
    (h : im.Valid boot e.asFile os) (apart : im.pages.space.Apart)
    (zero : e.zeroFill addr len = true)
    (access : kind = .read ∨ kind = .write) (i) (lt : i < len) :
    PointsTo im.pages.space im.pages.space.footprint im.contents kind (addr+i) [0] := by
  obtain ⟨g,mem,read,write,low,high⟩ := clear_segment info zero
  apply h.holds apart (static_image info h).1 mem read
  · rw [write]
    rcases access with rfl|rfl <;> rfl
  rintro (_|k) b at_k
  · cases at_k
    rw [h.parsed.1,Nat.add_zero]
    exact zero_of_segment (by omega) (by omega)
  · simp at at_k

theorem Disk.loaded (file : e.accepted = true) (h : im.Valid boot e.asFile os)
    (formed : WellFormed (im.machine boot os))
    (own : X.footprint = im.pages.space.footprint) :
    Loaded e X (im.machine boot os).view := by
  have apart : im.pages.space.Apart := formed.spaceApart rfl
  have info := inImage_of_valid file h
  refine ⟨apart,?_,?_,?_,?_⟩
  · intro a n p found
    rw [own]
    exact pointed info h apart found rfl
  · intro a n p found
    rw [own]
    exact pointed info h apart found rfl
  · intro a n p found k access
    rw [own]
    exact pointed info h apart found (by rcases access with rfl|rfl <;> rfl)
  · intro a n found i lt k access
    rw [own]
    exact cleared info h apart found access i lt

#print axioms Disk.loaded

end LeanExe.X86.Link
