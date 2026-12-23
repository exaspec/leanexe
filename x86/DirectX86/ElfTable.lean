module

public import DirectX86.ElfFields

@[expose] public section

namespace LeanExe.X86.Link.Disk

open Native Native.Object

variable {o : Disk} {code info : ByteArray}

def rodata (n : Nat) := 64 + n + (8 - n % 8) % 8

def Payloads (o : Disk) (code info : ByteArray) : Prop :=
  (o.offset 1 = 64 ∧ o.length 1 = code.size) ∧
  (o.offset 2 = rodata code.size ∧ o.length 2 = info.size)

private theorem payloads_of_parts (pre tail rest : List UInt8) (mid : ByteArray)
    (len : pre.length = 40) (more : tail.length = 16)
    (size : info.size < 256^8) (small : o.size < 256^8)
    (eq : o.contents.data.toList =
      (pre ++ q (rodata code.size + mid.size) ++ tail) ++ code.data.toList ++
      (List.replicate ((8 - code.size % 8) % 8) 0 ++ (mid.data.toList ++
        (List.replicate 64 0 ++ shdr 1 1 6 64 code.size 16 ++
          shdr 7 1 2 (rodata code.size) info.size 8 ++ rest)))) :
    o.Payloads code info := by
  have width : (pre ++ q (rodata code.size + mid.size) ++ tail).length = 64 := by
    rw [List.length_append,List.length_append,len,more]
    rfl
  have all := o.whole
  rw [eq] at all
  have bound := congrArg List.length eq
  rw [List.length_append,List.length_append,width,List.length_append,List.length_append,
    List.length_replicate] at bound
  have length (b : ByteArray) : b.data.toList.length = b.size := by simp
  simp only [contents,List.toList_data_toByteArray,bytes,List.length_map,List.length_range,
    length] at bound
  have fits : rodata code.size + mid.size < 256^8 := by unfold rodata; omega
  have hdr := all.split.1.split.1.header len fits
  have table := all.split.2.split.2.split.2
  rw [Nat.zero_add,List.length_append,width,length,List.length_replicate,length] at table
  have off : code.size ≤ rodata code.size := by unfold rodata; omega
  exact table.table hdr (by omega) (by omega) size

private theorem payloads_in (bound : info.size < 256^8) (small : o.size < 2^64)
    (mid : ByteArray) (u v w z : List UInt8)
    (eq : ([0x7f,0x45,0x4c,0x46,2,1,1] ++ List.replicate 9 0 ++
      shorts [1,62] ++ Native.word 1 ++ longs [0,0,rodata code.size + mid.size] ++
      Native.word 0 ++ shorts [64,0,0,64,7,5]).toByteArray ++ code ++
      pack [(List.replicate ((8 - code.size % 8) % 8) (0 : UInt8)).toByteArray, mid,
        block (List.replicate 64 0 ++ shdr 1 1 6 64 code.size 16 ++
          shdr 7 1 2 (rodata code.size) info.size 8 ++ u ++ v ++ w ++ z)] = o.contents) :
    o.Payloads code info := by
  apply payloads_of_parts ([0x7f,0x45,0x4c,0x46,2,1,1] ++ List.replicate 9 0 ++
    shorts [1,62] ++ Native.word 1 ++ longs [0,0])
    (Native.word 0 ++ shorts [64,0,0,64,7,5]) (u ++ v ++ w ++ z) mid rfl rfl bound small
  rw [← eq]
  have contents (xs : List UInt8) : (block xs).data.toList = xs := rfl
  simp only [ByteArray.toList_data_append,List.toList_data_toByteArray,pack_contents,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,contents,longs,List.append_assoc]

set_option maxRecDepth 5000 in
theorem payloads_of_elf (small : o.size < 2^64) (file : elf code info = o.contents) :
    o.Payloads code info := by
  have enough : (elf code info).size < 2^64 := by
    rw [file]
    simpa [contents,bytes] using small
  have bound := (elf_fits code info enough).2
  simp only [elf,envelope,Id.run,pure, List.length_replicate] at file
  exact payloads_in bound small _ _ _ _ _ file

#print axioms payloads_of_elf

end LeanExe.X86.Link.Disk
