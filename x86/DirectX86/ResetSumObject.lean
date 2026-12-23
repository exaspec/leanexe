import DirectX86.ScanSlices
import DirectX86.ResetSum
import DirectX86.ImageProof
import DirectX86.CompileStages
import DirectX86.CompiledCall
import LeanExe.Pipeline.FileBytes

/-! Exact equality for the full two-function object, including the
two conditional calls to the private accumulator. -/

set_option Elab.async false

namespace LeanExe.X86.ResetSum
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512

def wasm := binary_file% "../../build/x86/reset-sum/step.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/reset-sum/step.o", file_size% "build/x86/reset-sum/step.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/reset-sum/reset", file_size% "build/x86/reset-sum/reset"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    change f ∈ [add, fn] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

private def labels : Array (Option Nat) :=
  #[some 0, some 206, some 146, some 185, some 165, some 175,
    some 444, some 483, some 463, some 473, some 386, some 444]

private def links : Array (Nat × Label) :=
  #[(161, 3), (171, 3), (181, 3), (319, 10), (369, 0), (377, 7),
    (382, 11), (432, 0), (440, 7), (459, 7), (469, 7), (479, 7)]

/-- Bit i records whether byte i starts an instruction. The scan equality
below requires every one of these bits to agree with the Rattle decoder. -/
private def marks : Array Bool :=
  let bits : Nat := 0xa8100842108510105080901010140420a101202020200828080a0202040408081024a8c2886a04021084214404050101014040404050101020204092a30a21
  ((List.range 504).map bits.testBit).toArray

private theorem draft : generated source =
    some (obj.text.data.toList, [0,206], labels.toList, links.toList) := by
  apply eq_of_beq
  decide +kernel

private theorem piece0 : ScanPart obj.text 0 170
    [0, 5, 9, 11, 16, 17, 21, 23, 25, 28, 31,
      38, 45, 53, 60, 68, 76, 78, 86, 94, 102, 110,
      112, 120, 128, 136, 138, 146, 154, 158, 160, 165] :=
  checkSlices_ok (by decide +kernel)

private theorem piece1 : ScanPart obj.text 170 333
    [170, 175, 180, 185, 194, 201, 203, 205, 206, 211, 215,
      217, 222, 223, 227, 229, 231, 234, 237, 244, 251, 259,
      266, 274, 281, 289, 297, 299, 307, 315, 317, 323] :=
  checkSlices_ok (by decide +kernel)

private theorem piece2 : ScanPart obj.text 333 504
    [333, 341, 349, 357, 360, 368, 373, 375, 381, 386, 394,
      396, 404, 412, 420, 423, 431, 436, 438, 444, 452, 456,
      458, 463, 468, 473, 478, 483, 492, 499, 501, 503] :=
  checkSlices_ok (by decide +kernel)

private theorem scan : (boundaries obj.text).toOption.map Array.toList = some marks.toList := by
  have all := piece0.append (piece1.append (piece2))
  rw [all.boundaries (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem patches : patchesOK obj.text #[0,206] marks labels links = true := by
  decide +kernel

private theorem calls : directCallsOK obj.text marks #[0,206] = true := by
  exact directCalls_of_candidates (xs := [368, 431]) (by decide +kernel) (by decide +kernel)

private theorem valid : (checkImage source ⟨obj.text, #[0,206]⟩).isOk = true := by
  decide +kernel

theorem image : compile source = .ok ⟨obj.text, #[0,206]⟩ :=
  compile_stages draft scan patches calls valid

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms decoded
#print axioms exact_object
#print axioms image

end LeanExe.X86.ResetSum
