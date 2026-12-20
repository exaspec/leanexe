import DirectX86.ScanSlices
import DirectX86.LoopCall
import DirectX86.ImageProof
import DirectX86.CompileStages
import DirectX86.CompiledCall
import LeanExe.Pipeline.FileBytes

/-! Exact equality for the full two-function object, including the
call to multiply-add and the loop back edge. -/

set_option Elab.async false

namespace LeanExe.X86.LoopCall
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512

def wasm := binary_file% "../../build/x86/loop-call/loop.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/loop-call/loop.o", file_size% "build/x86/loop-call/loop.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/loop-call/loop", file_size% "build/x86/loop-call/loop"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    change f ∈ [Madd.fn, fn] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

private def labels : Array (Option Nat) :=
  #[some 0, some 185, some 125, some 164, some 144, some 154, some 544, some 583,
    some 563, some 573, some 528, some 268, some 356]

private def links : Array (Nat × Label) :=
  #[(140, 3), (150, 3), (160, 3), (347, 12), (352, 10), (418, 0), (426, 7),
    (524, 11), (559, 7), (569, 7), (579, 7)]

/-- Bit i records whether byte i starts an instruction. The scan equality
below requires every one of these bits to agree with the Rattle decoder. -/
private def marks : Array Bool :=
  let bits : Nat := 0xa8100842108510101010808080901010100404040404142024040404010101082808092404040404040101020204040812546144350201084210a2020263332108808101020204092a30a21
  ((List.range 604).map bits.testBit).toArray

private theorem draft : generated source =
    some (obj.text.data.toList, [0,185], labels.toList, links.toList) := by
  apply eq_of_beq
  decide +kernel

private theorem piece0 : ScanPart obj.text 0 202
    [0, 5, 9, 11, 16, 17, 21, 23, 25, 28, 31, 38,
      45, 53, 60, 68, 75, 83, 87, 92, 97, 100, 101, 104,
      105, 108, 109, 113, 114, 117, 125, 133, 137, 139, 144, 149,
      154, 159, 164, 173, 180, 182, 184, 185, 190, 194, 196, 201] :=
  checkSlices_ok (by decide +kernel)

private theorem piece1 : ScanPart obj.text 202 515
    [202, 206, 208, 210, 213, 216, 223, 230, 238, 245, 253, 260,
      268, 278, 286, 294, 302, 310, 318, 321, 324, 327, 335, 343,
      345, 351, 356, 364, 372, 382, 390, 398, 406, 409, 417, 422,
      424, 430, 438, 446, 454, 462, 472, 480, 488, 496, 499, 507] :=
  checkSlices_ok (by decide +kernel)

private theorem piece2 : ScanPart obj.text 515 604
    [515, 523, 528, 536, 544, 552, 556, 558, 563, 568, 573, 578,
      583, 592, 599, 601, 603] :=
  checkSlices_ok (by decide +kernel)

private theorem scan : (boundaries obj.text).toOption.map Array.toList = some marks.toList := by
  have all := piece0.append (piece1.append (piece2))
  rw [all.boundaries (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem patches : patchesOK obj.text #[0,185] marks labels links = true := by
  decide +kernel

private theorem calls : directCallsOK obj.text marks #[0,185] = true := by
  exact directCalls_of_candidates (xs := [417]) (by decide +kernel) (by decide +kernel)

private theorem valid : (checkImage source ⟨obj.text, #[0,185]⟩).isOk = true := by
  decide +kernel

theorem image : compile source = .ok ⟨obj.text, #[0,185]⟩ :=
  compile_stages draft scan patches calls valid

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms decoded
#print axioms exact_object
#print axioms image

end LeanExe.X86.LoopCall
