module

public import DirectX86.LinearProgram

/-! Use the existing compiler and ELF writer. For each definition use
the compiler's expression proof if available, then try the all-input
straight-line proof on the actual image. -/

@[expose] public section

namespace LeanExe.X86.Native
open LeanExe.X86.Link LeanExe.X86.Slot

def Image.slotsAt (im : Image) (idx : Nat) : Nat :=
  readWord im.code ((im.entries[idx]?.getD 0) + 34) / 8

def Image.verifyCall (im : Image) (m : Wasm.Module) (i : Nat) (fn : Wasm.Function) : Bool :=
  hasCallProof m i fn ||
    let idx := m.imports.length+i
    let n := im.slotsAt idx
    match Linear.validate fn n with
    | none => false
    | some a => checkFlow im.code im.entries idx fn.params.length n a.code

def Image.verifyCalls (im : Image) (m : Wasm.Module) : Bool :=
  m.imports.isEmpty && m.funcs.zipIdx.all fun (fn, i) => im.verifyCall m i fn

/-- Every definition is checked, independently of the export table. -/
theorem Image.verifyCalls_iff {m : Wasm.Module} {im : Image} :
    im.verifyCalls m = true ↔ m.imports = [] ∧
      ∀ i fn, m.funcs[i]? = some fn → im.verifyCall m i fn = true := by
  rw [verifyCalls, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun all i fn h => ?_, ?_⟩
  · exact all (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr h)
  · rintro each ⟨fn, i⟩ mem
    exact each i fn (List.mk_mem_zipIdx_iff_getElem?.mp mem)

#print axioms Image.verifyCalls_iff

def Object.compileVerified (src : ByteArray) : Except String ByteArray := do
  let (m, im) ← fromWasm src
  if im.verifyCalls m then
    return elf im.code (← describe m im)
  else
    throw "expected an import-free module with verified calls for all definitions"

theorem Image.call {m : Wasm.Module} {im : Image} {exe : Disk} {code i : Nat}
    {fn : Wasm.Function} (image : compile m = .ok im)
    (same : im.code.data.toList = exe.bytes code im.code.size)
    (lookup : m.funcs[i]? = some fn) (ok : im.verifyCall m i fn = true) :
    ImageCall m im.code im.entries exe code i fn := by
  by_cases known : hasCallProof m i fn = true
  · obtain ⟨off, entry, room, fit, _, reject, run⟩ := function_contract image same lookup
    exact ⟨off, entry, room, fit, reject, execute image lookup (run known)⟩
  · have stack : selected m (m.imports.length+i) fn.numParams = none := by
      cases h : selected m (m.imports.length+i) fn.numParams with
      | none => rfl
      | some t => simp [hasCallProof, h] at known
    simp only [verifyCall, known, Bool.false_or] at ok
    split at ok
    · contradiction
    · rename_i a valid
      exact image_flow image same lookup stack (Linear.validate_ok m valid) ok

theorem Image.all_calls {m : Wasm.Module} {im : Image} {exe : Disk} {code : Nat}
    (image : compile m = .ok im) (ok : im.verifyCalls m = true)
    (same : im.code.data.toList = exe.bytes code im.code.size) :
    ∀ i fn, m.funcs[i]? = some fn → ImageCall m im.code im.entries exe code i fn := by
  intro i fn lookup
  exact Image.call image same lookup
    ((Image.verifyCalls_iff.mp ok).2 i fn lookup)

#print axioms Image.call
#print axioms Image.all_calls

end LeanExe.X86.Native
