module

public import DirectX86.ObjectProof

@[expose] public section

/-! What a successful compiler run places in the actual ELF byte array. -/

namespace LeanExe.X86.Native.Object

theorem pad_contents (b : ByteArray) :
    (pad b).data.toList = b.data.toList ++ List.replicate ((8 - b.size % 8) % 8) 0 := by
  have h (xs : List UInt8) (a : ByteArray) :
      (append a xs).data.toList = a.data.toList ++ xs := by
    unfold append
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons, ih]; simp
  exact h _ b

/-- The first 64 bytes are the ELF header. The text, alignment padding and
instance descriptor follow in that order, with no rewriting of the text. -/
theorem elf_payload (code info : ByteArray) :
    ∃ head tail : List UInt8, head.length = 64 ∧ (elf code info).data.toList =
      head ++ code.data.toList ++ List.replicate ((8 - code.size % 8) % 8) 0 ++
        info.data.toList ++ tail := by
  have layout (hdr : List UInt8) (symbols names sections table : ByteArray)
      (len : hdr.length = 64) :
      ∃ head tail : List UInt8, head.length = 64 ∧
        (hdr.toByteArray ++ code ++ pack [
          (List.replicate ((8 - code.size % 8) % 8) (0 : UInt8)).toByteArray,
          pad (pack [info, symbols, names, sections]), table]).data.toList = head ++ code.data.toList ++
            List.replicate ((8 - code.size % 8) % 8) 0 ++ info.data.toList ++ tail := by
    refine ⟨hdr, ?_, len, ?_⟩
    rotate_left
    simp only [ByteArray.toList_data_append, List.toList_data_toByteArray,
      pack_contents, List.flatMap_cons, List.flatMap_nil, pad_contents, List.append_assoc]
    rfl
  unfold elf envelope
  apply layout
  simp [shorts, longs, q, word, le]

/-- Every byte that Rattle decoded is in the object's text at offset 64.
The claim is about the returned object, including all patched branches. -/
theorem compiled_payload {src obj : ByteArray} {m : Wasm.Module}
    (hd : Wasm.Encoding.decode src = .ok m) (hc : compileObject src = .ok obj) :
    ∃ image info, compile m = .ok image ∧ describe m image = .ok info ∧
      obj = elf image.code info ∧
      (obj.data.toList.drop 64).take image.code.size = image.code.data.toList ∧
      Decoded (((obj.data.toList.drop 64).take image.code.size).map UInt8.toBitVec) := by
  obtain ⟨parsed, image, info, hp, hi, hs, rfl, decoded⟩ := compileObject_decoded hc
  have eq := Except.ok.inj (hd.symm.trans hp)
  subst parsed
  refine ⟨image, info, hi, hs, rfl, ?_⟩
  obtain ⟨head, tail, len, he⟩ := elf_payload image.code info
  rw [he, ← len]
  simp only [List.append_assoc, List.drop_left]
  rw [← show image.code.data.toList.length = image.code.size by simp, List.take_left]
  exact ⟨rfl, decoded⟩

#print axioms compiled_payload

/-- The properties checked by the linker also hold of the corresponding
slice of the returned ELF, with offsets relative to its text section. -/
theorem compiled_control {src obj : ByteArray} {m : Wasm.Module}
    (hd : Wasm.Encoding.decode src = .ok m) (hc : compileObject src = .ok obj) :
    ∃ image b, compile m = .ok image ∧
      (generate m 4096).run
        { labels := Array.replicate (m.imports.length + m.funcs.length) none } = .ok ((), b) ∧
      let text := (obj.data.toList.drop 64).take image.code.size
      Decoded (text.map UInt8.toBitVec) ∧ Fixups b text.toByteArray ∧
      ∀ pos ∈ image.entries, Starts (text.map UInt8.toBitVec) pos := by
  obtain ⟨image, _, hi, _, _, eq, decoded⟩ := compiled_payload hd hc
  obtain ⟨b, gen, _, _, fixes, entries⟩ := compile_control hi
  refine ⟨image, b, hi, gen, decoded, ?_, ?_⟩
  · rw [eq, show image.code.data.toList.toByteArray = image.code from
      ByteArray.ext (by simp)]
    exact fixes
  · rw [eq]
    exact entries

#print axioms compiled_control

end LeanExe.X86.Native.Object
