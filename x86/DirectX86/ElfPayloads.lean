module

public import DirectX86.ElfTable

@[expose] public section

namespace LeanExe.X86.Link

open Native Native.Object

variable {o e : Disk} {code info : ByteArray}

theorem Disk.at_payloads (small : o.size < 2^64) (file : elf code info = o.contents) :
    o.bytes (o.offset 1) (o.length 1) = code.data.toList ∧
    o.bytes (o.offset 2) (o.length 2) = info.data.toList := by
  obtain ⟨⟨start,one⟩,atInfo,two⟩ := Disk.payloads_of_elf small file
  rw [start,one,atInfo,two]
  obtain ⟨hdr,tail,width,eq⟩ := elf_payload code info
  have all := o.whole
  rw [← file,eq] at all
  have text := all.split.1.split.1.split.1.split.2
  have data := all.split.1.split.2
  rw [Nat.zero_add,width] at text
  rw [Nat.zero_add,List.length_append,List.length_append,width,Array.length_toList,
    List.length_replicate] at data
  simpa only [Disk.Has,Disk.rodata,ByteArray.size,Array.length_toList] using And.intro text data

theorem Preserved.payloads (small : o.size < 2^64) (file : elf code info = o.contents)
    (kept : Preserved o e .code ∧ Preserved o e .info) :
    ∃ pos data, locate o e .code = some pos ∧ locate o e .info = some data ∧
      code.data.toList = e.bytes pos (o.length 1) ∧
      info.data.toList = e.bytes data (o.length 2) := by
  obtain ⟨text,desc⟩ := Disk.at_payloads small file
  obtain ⟨pos,first,copy⟩ := kept.1.bytes
  obtain ⟨data,second,record⟩ := kept.2.bytes
  exact ⟨pos,data,first,second,text.symm.trans copy,desc.symm.trans record⟩

#print axioms Disk.at_payloads
#print axioms Preserved.payloads

end LeanExe.X86.Link
