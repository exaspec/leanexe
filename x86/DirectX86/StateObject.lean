import DirectX86.StateModule
import DirectX86.ImageProof
import DirectX86.ImageCheck
import LeanExe.Pipeline.FileBytes

set_option Elab.async false

namespace LeanExe.X86.StateModule
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def wasm := binary_file% "../../build/x86/state.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/state.o", file_size% "build/x86/state.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/state", file_size% "build/x86/state"⟩

theorem decoded : Encoding.decode wasm = .ok sample := by
  apply Encoding.decode_encode
  · intro f mem
    have fits : sample.funcs.all (fun f => decide (f.locals.length ≤ Encoding.Decoder.maxLocals)) =
        true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp fits f mem)
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm sample obj exe :=
  artifacts decoded linked (by decide +kernel)

run_cmd checkDecoder (Lean.mkIdent `image) (Lean.mkIdent `obj) obj.text (obj.entries.getD #[])

#print axioms image_scan
#print axioms image_text_eq
#print axioms files

end LeanExe.X86.StateModule
