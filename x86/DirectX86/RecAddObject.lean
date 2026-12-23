import DirectX86.ScanSlices
import DirectX86.RecAdd
import DirectX86.ImageProof
import DirectX86.CompileStages
import DirectX86.CompiledCall
import LeanExe.Pipeline.FileBytes


/-! Inspect all emitted instructions including the recursive call
displacement and both continuations of the status check. -/

set_option Elab.async false

namespace LeanExe.X86.RecAdd
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000

def wasm := binary_file% "../../build/x86/rec-add/rec.wasm"
def obj : Disk :=
  ⟨file_nat% "build/x86/rec-add/rec.o", file_size% "build/x86/rec-add/rec.o"⟩
def exe : Disk :=
  ⟨file_nat% "build/x86/rec-add/rec", file_size% "build/x86/rec-add/rec"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    have eq : f = fn := List.mem_singleton.mp mem
    subst f
    decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

private def labels : Array (Option Nat) :=
  #[some 0, some 363, some 402, some 382, some 392, some 171, some 347]

private def links : Array (Nat × Label) :=
  #[(162, 5), (167, 6), (292, 0), (300, 2), (378, 2), (388, 2), (398, 2)]

private def marks : Array Bool :=
  let bits : Nat := 0x5408042108428808080808080901010508090101010101202020200808080808414040492020202020200808101020204092a30a21
  ((List.range 423).map bits.testBit).toArray

private theorem draft : generated source =
    some (obj.text.data.toList, [0], labels.toList, links.toList) := by
  apply eq_of_beq
  decide +kernel

private theorem piece0 : ScanPart obj.text 0 213
    [0, 5, 9, 11, 16, 17, 21, 23, 25, 28, 31, 38,
      45, 53, 60, 68, 75, 83, 93, 101, 109, 117, 125, 133,
      136, 139, 142, 150, 158, 160, 166, 171, 179, 187, 195, 203] :=
  checkSlices_ok (by decide +kernel)

private theorem piece1 : ScanPart obj.text 213 423
    [213, 221, 229, 237, 240, 248, 256, 264, 272, 280, 283, 291,
      296, 298, 304, 312, 320, 323, 331, 339, 347, 355, 363, 371,
      375, 377, 382, 387, 392, 397, 402, 411, 418, 420, 422] :=
  checkSlices_ok (by decide +kernel)

private theorem scan : (boundaries obj.text).toOption.map Array.toList = some marks.toList := by
  have all := piece0.append (piece1)
  rw [all.boundaries (by decide +kernel) (by decide +kernel)]
  decide +kernel

private theorem patches : patchesOK obj.text #[0] marks labels links = true := by
  decide +kernel

private theorem calls : directCallsOK obj.text marks #[0] = true := by
  exact directCalls_of_candidates (xs := [291]) (by decide +kernel) (by decide +kernel)

private theorem valid : (checkImage source ⟨obj.text, #[0]⟩).isOk = true := by
  decide +kernel

theorem image : compile source = .ok ⟨obj.text, #[0]⟩ :=
  compile_stages draft scan patches calls valid

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms decoded
#print axioms exact_object
#print axioms image

end LeanExe.X86.RecAdd
