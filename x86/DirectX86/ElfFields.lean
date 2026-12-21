module

public import DirectX86.DiskParts

@[expose] public section

namespace LeanExe.X86.Link.Disk

open Native Native.Object

variable {o : Disk} {p n a b i off len flags align : Nat}

theorem Has.record
    (h : o.Has (o.section i) (shdr n 1 flags off len align))
    (start : off < 256^8) (extent : len < 256^8) :
    o.offset i = off ∧ o.length i = len := by
  have fields := h.split.1.split.1.split.2
  change o.Has (o.section i + 8) (q flags ++ (q 0 ++ (q off ++ (q len ++ [])))) at fields
  have rest := fields.split.2.split.2
  exact ⟨rest.split.1.word start,rest.split.2.split.1.word extent⟩

theorem Has.table {rest : List UInt8}
    (h : o.Has p (List.replicate 64 0 ++ shdr 1 1 6 64 a 16 ++
      shdr 7 1 2 off b 8 ++ rest))
    (pos : o.read 40 8 = p) (start : off < 256^8) (one : a < 256^8) (two : b < 256^8) :
    (o.offset 1 = 64 ∧ o.length 1 = a) ∧ (o.offset 2 = off ∧ o.length 2 = b) := by
  subst p
  have parts := h.split.1.split
  have text : o.Has (o.section 1) (shdr 1 1 6 64 a 16) := parts.1.split.2
  have data : o.Has (o.section 2) (shdr 7 1 2 off b 8) := by
    rw [List.length_append] at parts
    exact parts.2
  exact ⟨text.record (by decide) one, data.record start two⟩

theorem Has.header {pre tail : List UInt8}
    (h : o.Has 0 (pre ++ q p ++ tail))
    (width : pre.length = 40) (fits : p < 256^8) : o.read 40 8 = p := by
  have field := h.split.1.split.2.word fits
  rwa [Nat.zero_add,width] at field

#print axioms Has.table

end LeanExe.X86.Link.Disk
