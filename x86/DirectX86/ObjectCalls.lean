module

public import DirectX86.VerifiedProof

/-! Specialize the installation rule to the actual ELF output.
This requires neither a linker certificate nor an external disk witness. -/

@[expose] public section

namespace LeanExe.X86.Link
open LeanExe.FileNat

def Disk.ofBytes (b : ByteArray) : Disk :=
  ⟨natOfBytesPaired b.data.toList, b.size⟩

theorem Disk.bytes_ofBytes (b : ByteArray) :
    (Disk.ofBytes b).bytes 0 b.size = b.data.toList := by
  apply List.ext_getElem
  · simp [Disk.bytes]
  intro i hi hj
  simp only [Disk.bytes, List.getElem_map, List.getElem_range, Nat.zero_add, ofBytes,
    natOfBytesPaired_eq]
  exact byteAt_natOfBytes _ _ hj

theorem Disk.contents_ofBytes (b : ByteArray) : (Disk.ofBytes b).contents = b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [contents, List.toList_data_toByteArray]
  exact bytes_ofBytes b

#print axioms Disk.contents_ofBytes

end LeanExe.X86.Link

namespace LeanExe.X86.Native.Object
open LeanExe.X86.Link

theorem elf_text_fits (code info : ByteArray) : 64 + code.size ≤ (elf code info).size := by
  obtain ⟨head, tail, len, eq⟩ := elf_payload code info
  have size := congrArg List.length eq
  simp only [List.length_append, Array.length_toList, ByteArray.size_data, len] at size
  omega

/-- Use an existing file certificate without reconstructing a new disk or
assuming anything about a linked executable. -/
theorem verified_disk_calls {src : ByteArray} {obj : Disk}
    (ok : compileVerified src = .ok obj.contents) :
    ∃ m im, Wasm.Encoding.decode src = .ok m ∧ m.imports = [] ∧ compile m = .ok im ∧
      64 + im.code.size ≤ obj.size ∧
      ∀ i fn, m.funcs[i]? = some fn → ImageCall m im.code im.entries obj 64 i fn := by
  obtain ⟨_, m, im, info, decoded, empty, image, _, file, _, calls⟩ := compileVerified_correct ok
  have fit : 64 + im.code.size ≤ obj.size := by
    have bound := elf_text_fits im.code info
    rw [← file] at bound
    simpa [Disk.contents, Disk.bytes] using bound
  refine ⟨m, im, decoded, empty, image, fit, calls _ 64 ?_⟩
  rw [Disk.contents, List.toList_data_toByteArray, Disk.sliceBytes _ _ _ _ _ fit, Nat.zero_add]

/-- All definitions, including private ones, have call rules on the returned
object's own bytes at the start of its text section. -/
theorem verified_object_calls {src obj : ByteArray} (ok : compileVerified src = .ok obj) :
    ∃ m im, Wasm.Encoding.decode src = .ok m ∧ m.imports = [] ∧ compile m = .ok im ∧
      64 + im.code.size ≤ obj.size ∧
      ∀ i fn, m.funcs[i]? = some fn → ImageCall m im.code im.entries (Disk.ofBytes obj) 64 i fn :=
  verified_disk_calls (src := src) (obj := Disk.ofBytes obj) (by rw [Disk.contents_ofBytes, ok])

#print axioms elf_text_fits
#print axioms verified_disk_calls
#print axioms verified_object_calls

end LeanExe.X86.Native.Object
