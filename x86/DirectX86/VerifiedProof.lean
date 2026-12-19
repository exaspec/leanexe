module

public import DirectX86.Verified

/-! Compiler success is sufficient. The only installation premise is
preservation of the ELF text at the chosen position. -/

@[expose] public section

namespace LeanExe.X86.Native.Object
open LeanExe.X86.Link

theorem compileVerified_iff {src obj : ByteArray} :
    compileVerified src = .ok obj ↔ compileObject src = .ok obj ∧
      ∀ m im, Wasm.Encoding.decode src = .ok m → compile m = .ok im →
        im.verifyCalls m = true := by
  have parsed_ok {m : Wasm.Module} {im : Image} (hd : Wasm.Encoding.decode src = .ok m)
      (hi : compile m = .ok im) : fromWasm src = .ok (m, im) := by
    unfold fromWasm
    rw [hd]
    change (do return (m, ← compile m)) = _
    rw [hi]
    rfl
  cases parsed : fromWasm src with
  | error msg =>
    unfold compileVerified compileObject
    rw [parsed]
    exact iff_of_false (by intro h; contradiction) (by intro h; have := h.1; contradiction)
  | ok pair =>
    obtain ⟨m, im⟩ := pair
    have equation : compileVerified src =
        if im.verifyCalls m then compileObject src
        else .error "expected an import-free module with verified calls for all definitions" := by
      unfold compileVerified compileObject
      rw [parsed]
      rfl
    rw [equation]
    constructor
    · intro h
      split at h
      next yes =>
        refine ⟨h, ?_⟩
        intro m' im' hd hi
        cases Except.ok.inj (parsed.symm.trans (parsed_ok hd hi))
        exact yes
      next => contradiction
    · rintro ⟨ordinary, all⟩
      obtain ⟨m', im', _, hd, hi, _⟩ := compileObject_decoded ordinary
      have yes := all m' im' hd hi
      cases Except.ok.inj ((parsed_ok hd hi).symm.trans parsed)
      rw [ite_eq_left yes]
      exact ordinary

theorem compileVerified_correct {src obj : ByteArray} (result : compileVerified src = .ok obj) :
    compileObject src = .ok obj ∧
    ∃ m im info, Wasm.Encoding.decode src = .ok m ∧ m.imports = [] ∧ compile m = .ok im ∧
      describe m im = .ok info ∧ obj = elf im.code info ∧
      let text := (obj.data.toList.drop 64).take im.code.size
      text = im.code.data.toList ∧
      ∀ e : Disk, ∀ code, e.bytes code im.code.size = text →
        ∀ i fn, m.funcs[i]? = some fn → ImageCall m im.code im.entries e code i fn := by
  obtain ⟨ordinary, all⟩ := compileVerified_iff.mp result
  obtain ⟨m, _, _, decoded, _⟩ := compileObject_decoded ordinary
  obtain ⟨im, info, image, desc, file, bytes, _⟩ := compiled_payload decoded ordinary
  have ok := all m im decoded image
  have empty := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp ok).1
  exact ⟨ordinary, m, im, info, decoded, empty, image, desc, file, bytes,
    fun _ _ installed => Image.all_calls image ok (bytes.symm.trans installed.symm)⟩

#print axioms compileVerified_iff
#print axioms compileVerified_correct

end LeanExe.X86.Native.Object

namespace LeanExe.X86.Link
open LeanExe.X86.Native

theorem Artifacts.verified_calls {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (compiled : Object.compileVerified src = .ok o.contents) :
    m.imports = [] ∧ Calls m o e true := by
  obtain ⟨ordinary, all⟩ := Object.compileVerified_iff.mp compiled
  obtain ⟨entries, table, image⟩ := (files.compile_iff fits).mp ordinary
  have ok := all m _ files.decoded image
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← len] at same
  exact ⟨List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp ok).1, entries, code, table, loc,
    fun i fn lookup _ => (Image.all_calls image ok same i fn lookup).correct⟩

#print axioms Artifacts.verified_calls

end LeanExe.X86.Link
