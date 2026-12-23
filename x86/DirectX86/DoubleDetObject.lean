import DirectX86.ScanSlices
import DirectX86.DoubleDet
import DirectX86.ImageProof
import DirectX86.CompileStages
import DirectX86.CompiledCall
import LeanExe.Pipeline.FileBytes

/-! Exact equality for the full two-function object, including the
two call displacements and the branches to the wrapper's exit. -/

set_option Elab.async false

namespace LeanExe.X86.DoubleDet
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512

def wasm := binary_file% "../../build/x86/double-det/double.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/double-det/double.o", file_size% "build/x86/double-det/double.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/double-det/double", file_size% "build/x86/double-det/double"⟩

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
  #[some 0, some 305, some 245, some 284, some 264, some 274, some 651, some 690, some 670, some 680]

private def links : Array (Nat × Label) :=
  #[(260, 3), (270, 3), (280, 3), (497, 0), (505, 7), (585, 0), (593, 7), (666, 7), (676, 7), (686, 7)]

/-- Bit i records whether byte i starts an instruction. The scan equality
below requires every one of these bits to agree with the Rattle decoder. -/
private def marks : Array Bool :=
  let bits : Nat := 0x540804210842880809010101202020a101202020202020202020a101202020202020202020200808101020204040812546144350201084210a2020240404044040404040404044040404040404040808101020204092a30a21
  ((List.range 711).map bits.testBit).toArray

private theorem draft : generated source =
    some (obj.text.data.toList, [0,305], labels.toList, links.toList) := by
  apply eq_of_beq
  decide +kernel

private theorem piece0 : ScanPart obj.text 0 330
    [0, 5, 9, 11, 16, 17, 21, 23, 25, 28, 31, 38,
      45, 53, 60, 68, 75, 83, 90, 98, 106, 114, 122, 130,
      138, 146, 150, 158, 166, 174, 182, 190, 198, 206, 210, 218,
      226, 234, 237, 245, 253, 257, 259, 264, 269, 274, 279, 284,
      293, 300, 302, 304, 305, 310, 314, 316, 321, 322, 326, 328] :=
  checkSlices_ok (by decide +kernel)

private theorem piece1 : ScanPart obj.text 330 711
    [330, 333, 336, 343, 350, 358, 365, 373, 380, 388, 395, 403,
      413, 421, 429, 437, 445, 453, 461, 469, 477, 485, 488, 496,
      501, 503, 509, 517, 525, 533, 541, 549, 557, 565, 573, 576,
      584, 589, 591, 597, 605, 613, 616, 624, 632, 640, 643, 651,
      659, 663, 665, 670, 675, 680, 685, 690, 699, 706, 708, 710] :=
  checkSlices_ok (by decide +kernel)

private theorem scan : (boundaries obj.text).toOption.map Array.toList = some marks.toList := by
  have all := piece0.append (piece1)
  rw [all.boundaries (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem patches : patchesOK obj.text #[0,305] marks labels links = true := by
  decide +kernel

private theorem calls : directCallsOK obj.text marks #[0,305] = true := by
  exact directCalls_of_candidates (xs := [496, 584]) (by decide +kernel) (by decide +kernel)

private theorem valid : (checkImage source ⟨obj.text, #[0,305]⟩).isOk = true := by
  decide +kernel

theorem image : compile source = .ok ⟨obj.text, #[0,305]⟩ :=
  compile_stages draft scan patches calls valid

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms decoded
#print axioms exact_object
#print axioms image

end LeanExe.X86.DoubleDet
