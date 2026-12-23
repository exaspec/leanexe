module

public import DirectX86.ImageCheck

@[expose] public section

namespace LeanExe.X86.Link.Disk
open LeanExe.FileNat LeanExe.X86.Native

theorem text_size (o : Disk) : o.text.size = o.length 1 := by
  simp [text, bytes]

theorem at_text (o : Disk) (i : Nat) :
    o.text.data[i]? = if i < o.length 1 then some (byteAt o.number (64+i)) else none := by
  rw [← Array.getElem?_toList, text, List.toList_data_toByteArray]
  split
  next h => rw [List.getElem?_eq_getElem (by simp [bytes, h])]; simp [bytes]
  next h => exact List.getElem?_eq_none (by simp [bytes]; omega)

theorem slice (o : Disk) (start n i len : Nat) :
    ((o.bytes start n).drop i).take len = o.bytes (start+i) (min len (n-i)) := by
  apply List.ext_getElem
  · simp [bytes]
  intro j h k
  simp [bytes, Nat.add_assoc]

theorem extract_text (o : Disk) (i j : Nat) :
    (o.text.extract i j).data.toList = o.bytes (64+i) (min (j-i) (o.length 1-i)) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    text, List.toList_data_toByteArray, slice]

theorem marked_bits (n bits i : Nat) :
    marked (bitsOf n bits) i = (decide (i < n) && bits.testBit i) := by
  unfold marked bitsOf
  by_cases h : i < n
  · rw [Array.getElem?_eq_getElem (by simp [h])]
    simp [h]
  · rw [Array.getElem?_eq_none (by simp; omega)]
    simp [h]

#print axioms at_text
#print axioms extract_text
#print axioms marked_bits

end LeanExe.X86.Link.Disk
