module

public import DirectX86.ControlChecked

/-! Lift execution from an image to a compiler result and a linked ELF.
The input to the driver consists of the Wasm bytes alone. -/

@[expose] public section

namespace LeanExe.X86.Native.Object
open LeanExe.X86.Link

def compileChecked (src : ByteArray) : Except String ByteArray := do
  let (m, im) ← fromWasm src
  if im.checkExecution m then
    return elf im.code (← describe m im)
  else
    throw "no execution proof for one or more imports or functions"

variable {src obj : ByteArray} {m : Wasm.Module} {im : Image}

theorem checked_eq (hd : Wasm.Encoding.decode src = .ok m) (hi : compile m = .ok im) :
    compileChecked src = .ok obj ↔ compileObject src = .ok obj ∧ im.checkExecution m = true := by
  have parsed : fromWasm src = .ok (m, im) := by
    unfold fromWasm
    rw [hd]
    change (do return (m, ← compile m)) = _
    rw [hi]
    rfl
  have eq : compileChecked src =
      if im.checkExecution m then compileObject src
      else .error "no execution proof for one or more imports or functions" := by
    unfold compileChecked compileObject
    rw [parsed]
    rfl
  rw [eq]
  by_cases h : im.checkExecution m = true <;> simp [h]

theorem checked_ordinary (ok : compileChecked src = .ok obj) : compileObject src = .ok obj := by
  cases parsed : fromWasm src with
  | error err => unfold compileChecked at ok; rw [parsed] at ok; contradiction
  | ok pair =>
    obtain ⟨mod, image⟩ := pair
    have eq : compileChecked src =
        if image.checkExecution mod then compileObject src
        else .error "no execution proof for one or more imports or functions" := by
      unfold compileChecked compileObject
      rw [parsed]
      rfl
    rw [eq] at ok
    split at ok <;> first | exact ok | contradiction

theorem checked_of_verified (ok : compileVerified src = .ok obj) : compileChecked src = .ok obj := by
  obtain ⟨ordinary, all⟩ := compileVerified_iff.mp ok
  obtain ⟨m, im, _, hd, hi, _⟩ := compileObject_decoded ordinary
  obtain ⟨empty, each⟩ := Image.verifyCalls_iff.mp (all m im hd hi)
  exact (checked_eq hd hi).mpr ⟨ordinary, Image.checkExecution_iff.mpr
    ⟨empty, fun i fn lookup => .inl (each i fn lookup)⟩⟩

theorem compileChecked_correct (ok : compileChecked src = .ok obj) :
    compileObject src = .ok obj ∧
    ∃ m im info, Wasm.Encoding.decode src = .ok m ∧ m.imports = [] ∧ compile m = .ok im ∧
      describe m im = .ok info ∧ obj = elf im.code info ∧
      let text := (obj.data.toList.drop 64).take im.code.size
      text = im.code.data.toList ∧
      ∀ e : Disk, ∀ code, e.bytes code im.code.size = text →
        ∀ i fn, m.funcs[i]? = some fn → im.contract m e code i fn := by
  have ordinary := checked_ordinary ok
  obtain ⟨m, _, _, hd, _⟩ := compileObject_decoded ordinary
  obtain ⟨im, info, hi, desc, file, bytes, _⟩ := compiled_payload hd ordinary
  have checks := ((checked_eq hd hi).mp ok).2
  exact ⟨ordinary, m, im, info, hd, (Image.checkExecution_iff.mp checks).1, hi, desc, file, bytes,
    fun _ _ installed => Image.executions hi checks (bytes.symm.trans installed.symm)⟩

#print axioms checked_eq
#print axioms checked_ordinary
#print axioms checked_of_verified
#print axioms compileChecked_correct

end LeanExe.X86.Native.Object

namespace LeanExe.X86.Link
open LeanExe.X86.Native

theorem Artifacts.checked_executions {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    (files : Artifacts src m o e) (fits : o.size < 2^64)
    (ok : Object.compileChecked src = .ok o.contents) :
    m.imports = [] ∧ ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
      ∀ i fn, m.funcs[i]? = some fn →
        (Image.mk o.text entries).contract m e code i fn := by
  obtain ⟨entries, table, image⟩ := (files.compile_iff fits).mp (Object.checked_ordinary ok)
  have checks := ((Object.checked_eq files.decoded image).mp ok).2
  obtain ⟨_, _, code, _, _, _, _, loc, _, same, _⟩ := files.installed
  have len : o.text.size = o.length 1 := by simp [Disk.text, Disk.bytes]
  rw [← len] at same
  exact ⟨(Image.checkExecution_iff.mp checks).1, entries, code, table, loc,
    Image.executions image checks same⟩

#print axioms Artifacts.checked_executions

end LeanExe.X86.Link

namespace LeanExe.X86.Link
open LeanExe.X86.Native

theorem Execution.stack {m : Wasm.Module} {text : ByteArray} {entries : Array Nat}
    {e : Disk} {code i : Nat} {fn : Wasm.Function}
    (h : Execution m text entries e code i fn)
    (ordinary : selected m (m.imports.length+i) fn.numParams = none) :
    PathCall m text entries e code i fn := by
  obtain ⟨off, entry, room, fit, reject, execute⟩ := h
  refine ⟨off, entry, room, fit, reject, ?_⟩
  intro α st host fuel y X a v start count sp base p q balance caller args scratch
    source init policy paid params enough
  refine execute (tmp := scratch) source init ?_ policy paid params enough
  simp only [extraWords, ordinary]
  exact ⟨init.frame.empty, rfl, init.fieldStack, init.vectorStack⟩

#print axioms Execution.stack

end LeanExe.X86.Link
