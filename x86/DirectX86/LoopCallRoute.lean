import DirectX86.ControlCompiler
import DirectX86.LoopCallObject

/-! The generic compiler rule handles the unmodified two-function file.
This proof does not import the example-specific native body proof. -/

set_option Elab.async false

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.LoopCall
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop
open LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

def compiled : Image := ⟨obj.text, #[0,185]⟩

-- Check the section witness independently against the object. Literal
-- bytes avoid reconstructing the entire section during each read.
private def text := binary_file% "../../build/x86/loop-call/text.bin"
private def candidate : Image := ⟨text, #[0,185]⟩

private theorem same : compiled = candidate := by
  have eq : obj.text = text := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change ((obj.bytes 64 (obj.length 1)).toByteArray).data.toList = _
    rw [List.toList_data_toByteArray]
    decide +kernel
  unfold compiled candidate
  rw [eq]

private theorem child : candidate.verifyCall source 0 Madd.fn = true := by decide +kernel

private def payload := (text.data.toList.drop 268).take 276

private theorem recovered :
    Dynamic.recover candidate.code candidate.entries (source.imports.length+1) fn.numParams =
      (7, payload) := by
  simp only [Dynamic.recover, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop]
  decide +kernel

private theorem frame :
    checkFlow candidate.code candidate.entries (source.imports.length+1)
      fn.numParams 7 payload (fn.numParams + fn.locals.length) = true := by
  simp only [checkFlow, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  decide +kernel

theorem combined : Control.usesRoute source fn = true := by decide +kernel

private theorem available : Control.dependencies source
    (Control.rounds source candidate source.funcs.length) (Control.sites fn) = true := by
  have first : (Control.rounds source candidate source.funcs.length)[0]? = some true := by
    change (Control.rounds source candidate (1+1))[0]? = some true
    have lookup : source.funcs[0]? = some Madd.fn := rfl
    rw [Control.rounds, List.getElem?_map, List.getElem?_zipIdx, lookup]
    simp only [Option.map_some, Nat.zero_add, child, Bool.true_or]
  change ((Control.rounds source candidate source.funcs.length)[0]?.getD false && true) = true
  rw [first]
  rfl

private theorem caller : candidate.fallback source 1 fn = true := by
  have directGraph : Control.recursive source fn = false := by decide +kernel
  rw [Image.fallback, ite_eq_right (show Typed.useScalar source fn ≠ true by decide),
    directGraph, ite_eq_right Bool.false_ne_true,
    ite_eq_left combined, Control.routed, ite_eq_left available]
  simp only [Control.inspectRoute, recovered, frame]
  decide +kernel

theorem certified : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  change compiled.checkExecution source = true
  rw [same, Image.checkExecution]
  change (true && [(Madd.fn, 0), (fn, 1)].all
    (fun (fn, i) => candidate.verifyCall source i fn || candidate.fallback source i fn)) = true
  simp only [List.all_cons, child, caller, Bool.true_or, Bool.or_true, List.all_nil, Bool.and_self]

theorem routed : compiled.verifyCall source 1 fn = false := by
  rw [same]
  decide +kernel

#print axioms certified
#print axioms routed

end LeanExe.X86.LoopCall
