import DirectX86.DetBody
import DirectX86.DetPlus
import DirectX86.ImageProof
import DirectX86.CompileStages
import DirectX86.CompiledCall
import LeanExe.Pipeline.FileBytes

/-! Exact equality for the full two-function object, including the
call displacement and the branch to the wrapper's exit. -/

set_option Elab.async false

namespace LeanExe.X86.DetPlus
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512

def wasm := binary_file% "../../build/x86/det-plus/plus.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/det-plus/plus.o", file_size% "build/x86/det-plus/plus.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/det-plus/plus", file_size% "build/x86/det-plus/plus"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    change f ∈ [Det.fn, wrapper] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

private def labels : Array (Option Nat) :=
  #[some 0, some 305, some 245, some 284, some 264, some 274, some 536, some 575, some 555, some 565]

private def links : Array (Nat × Label) :=
  #[(260, 3), (270, 3), (280, 3), (497, 0), (505, 7), (551, 7), (561, 7), (571, 7)]

/-- Bit i records whether byte i starts an instruction. The scan equality
below requires every one of these bits to agree with the Rattle decoder. -/
private def marks : Array Bool :=
  let bits : Nat := 0xa8100842108510101202020a101202020202020202020200808101020204040812546144350201084210a2020240404044040404040404044040404040404040808101020204092a30a21
  ((List.range 596).map bits.testBit).toArray

private theorem draft : generated source =
    some (obj.text.data.toList, [0,305], labels.toList, links.toList) := by
  apply eq_of_beq
  decide +kernel

private theorem scan : (boundaries obj.text).toOption.map Array.toList = some marks.toList := by
  decide +kernel

private theorem patches : patchesOK obj.text #[0,305] marks labels links = true := by
  decide +kernel

private theorem calls : directCallsOK obj.text marks #[0,305] = true := by
  exact directCalls_of_candidates (xs := [496]) (by decide +kernel) (by decide +kernel)

private theorem valid : (checkImage source ⟨obj.text, #[0,305]⟩).isOk = true := by
  decide +kernel

theorem image : compile source = .ok ⟨obj.text, #[0,305]⟩ :=
  compile_stages draft scan patches calls valid

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms decoded
#print axioms exact_object
#print axioms image

end LeanExe.X86.DetPlus
