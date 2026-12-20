import DirectX86.ControlCompiler
import DirectX86.DoubleDetObject

/-! The generic compiler rule handles the unmodified two-function file.
This proof does not import the example-specific native body proof. -/

set_option Elab.async false

namespace LeanExe.X86.DoubleDet
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

private def compiled : Image := ⟨obj.text, #[0,305]⟩

-- Check the section witness independently against the object. Literal
-- bytes avoid reconstructing the entire section during each read.
private def text := binary_file% "../../build/x86/double-det/text.bin"
private def candidate : Image := ⟨text, #[0,305]⟩

private theorem same : compiled = candidate := by
  have eq : obj.text = text := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change ((obj.bytes 64 (obj.length 1)).toByteArray).data.toList = _
    rw [List.toList_data_toByteArray]
    decide +kernel
  unfold compiled candidate
  rw [eq]

private theorem child : candidate.verifyCall source 0 Det.fn = true := by decide +kernel

private def payload := (text.data.toList.drop 403).take 248

private theorem recovered :
    Dynamic.recover candidate.code candidate.entries (source.imports.length+1) wrapper.numParams =
      (11, payload) := by
  simp only [Dynamic.recover, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop]
  decide +kernel

private theorem frame :
    checkFlow candidate.code candidate.entries (source.imports.length+1)
      wrapper.numParams 11 payload = true := by
  simp only [checkFlow, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  decide +kernel

private theorem direct : (Control.batch source candidate 1 wrapper).isSome = true := by
  simp only [Control.batch, recovered, frame]
  decide +kernel

private theorem deps : Control.dependencies source
    (Control.graph source candidate source.funcs.length) wrapper.body = true := by
  have first : (Control.graph source candidate source.funcs.length)[0]? = some true := by
    change (Control.graph source candidate (1+1))[0]? = some true
    have lookup : source.funcs[0]? = some Det.fn := rfl
    rw [Control.graph, List.getElem?_map, List.getElem?_zipIdx, lookup]
    simp only [Option.map_some, Nat.zero_add, child, Bool.true_or]
  change ((Control.graph source candidate source.funcs.length)[0]?.getD false &&
    ((Control.graph source candidate source.funcs.length)[0]?.getD false && true)) = true
  rw [first]
  rfl

private theorem caller : candidate.fallback source 1 wrapper = true := by
  have h : (Control.callParts wrapper.body).isSome = true := by decide +kernel
  have series : needsSeries source wrapper = true := by decide +kernel
  have simple : Control.usesRoute source wrapper ≠ true := by decide +kernel
  have directGraph : Control.recursive source wrapper = false := by decide +kernel
  rw [Image.fallback, ite_eq_right (show Typed.useScalar source wrapper ≠ true by decide),
    directGraph, ite_eq_right Bool.false_ne_true,
    ite_eq_right simple, ite_eq_left h, ite_eq_left series, Control.linked, direct, deps]
  rfl

theorem certified_wrapper : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  change compiled.checkExecution source = true
  rw [same, Image.checkExecution]
  change (true && [(Det.fn, 0), (wrapper, 1)].all
    (fun (fn, i) => candidate.verifyCall source i fn || candidate.fallback source i fn)) = true
  simp only [List.all_cons, child, caller, Bool.true_or, Bool.or_true, List.all_nil, Bool.and_self]

theorem installed_wrapper :
    ∃ pos, locate obj exe .code = some pos ∧ ManyCalls source compiled exe pos 1 wrapper := by
  obtain ⟨_, entries, pos, tab, loc, calls⟩ :=
    files.checked_executions (by decide +kernel) certified_wrapper
  have table : obj.entries = some #[0,305] := by decide +kernel
  rw [table] at tab
  cases tab
  have usesCall : compiled.nested source 1 wrapper = true := by decide +kernel
  have call : compiled.contract source exe pos 1 wrapper := calls 1 wrapper rfl
  have more : needsSeries source wrapper = true := by decide +kernel
  have simple : Control.usesRoute source wrapper = false := by decide +kernel
  have directGraph : Control.recursive source wrapper = false := by decide +kernel
  rw [Image.contract, show Typed.useScalar source wrapper = false by decide, Bool.false_and,
    ite_eq_right Bool.false_ne_true, directGraph, Bool.false_and, ite_eq_right Bool.false_ne_true,
    simple, Bool.false_and, ite_eq_right Bool.false_ne_true,
    ite_eq_left usesCall, ite_eq_left more] at call
  exact ⟨pos, loc, call⟩

theorem computed_value (ws : Words) {y : UInt64} (h : WordResult source 1 4 ws y) :
    y = answer (ws 0) (ws 1) (ws 2) (ws 3) := by
  refine h.unique ⟨1, ?_⟩
  intro α fuel st env
  exact DoubleDet.run (ws 0) (ws 1) (ws 2) (ws 3) fuel st env

#print axioms certified_wrapper
#print axioms installed_wrapper
#print axioms computed_value

end LeanExe.X86.DoubleDet
