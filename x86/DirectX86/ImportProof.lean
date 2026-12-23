module

public import DirectX86.Artifact
public import DirectX86.Dispatch

/-! Compose a successful direct compilation with the Rattle proof for
each import. Offsets in the conclusion are relative to the actual .text
slice of the ELF returned by compileObject. -/

@[expose] public section

namespace LeanExe.X86.Native

theorem Image.import_dispatch {image : Image} {i : Nat} (ok : image.importOK i = true) :
    image.entries[i]? = some (22 * i) ∧
    Dispatch.Handles i (((image.code.data.toList.drop (22 * i)).take 22).map UInt8.toBitVec) := by
  simp only [Image.importOK, Bool.and_eq_true, beq_iff_eq, ByteArray.data_extract,
    Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left] at ok
  exact ⟨ok.1, Dispatch.handles ok.2⟩

theorem Object.compiled_imports {src obj : ByteArray} {m : Wasm.Module}
    (hd : Wasm.Encoding.decode src = .ok m) (hc : compileObject src = .ok obj) :
    ∃ image info, compile m = .ok image ∧ describe m image = .ok info ∧
      obj = elf image.code info ∧
      let text := (obj.data.toList.drop 64).take image.code.size
      ∀ i, i < m.imports.length →
        image.entries[i]? = some (22 * i) ∧
        Dispatch.Handles i (((text.drop (22 * i)).take 22).map UInt8.toBitVec) := by
  obtain ⟨image, info, hi, desc, elfEq, textEq, _⟩ := compiled_payload hd hc
  refine ⟨image, info, hi, desc, elfEq, ?_⟩
  rw [textEq]
  exact fun i bound => Image.import_dispatch (compile_imports hi i bound)

#print axioms Object.compiled_imports

end LeanExe.X86.Native
