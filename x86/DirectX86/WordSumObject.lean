import DirectX86.WordSum
import DirectX86.Backend
import DirectX86.ImageProof
import LeanExe.Pipeline.FileBytes

/-! Identify the three files independently of the stream proof. -/

set_option Elab.async false

namespace LeanExe.X86.WordSum
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Runtime Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000

def wasm := binary_file% "../../build/x86/word-sum/step.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/word-sum/step.o", file_size% "build/x86/word-sum/step.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/word-sum/sum", file_size% "build/x86/word-sum/sum"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    have eq : f = fn := List.mem_singleton.mp mem
    subst f
    decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

#print axioms decoded

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

#print axioms files

theorem image : compile source = .ok ⟨obj.text, #[0]⟩ :=
  exact_image (by decide +kernel)

#print axioms image

theorem exact_object : Object.compileObject wasm = .ok obj.contents :=
  files.exact (by decide +kernel) image

#print axioms exact_object

theorem certified : Object.compilePure wasm = .ok obj.contents := by
  refine Object.compilePure_iff.mpr ⟨exact_object, ?_⟩
  intro m parse
  rw [decoded] at parse
  cases parse
  exact ⟨rfl, by decide +kernel⟩

#print axioms certified

end LeanExe.X86.WordSum
