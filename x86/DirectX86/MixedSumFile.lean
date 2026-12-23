import DirectX86.MixedSum
import DirectX86.TypedArtifact
import DirectX86.ImageProof
import LeanExe.Pipeline.FileBytes

/-! Identify the three files and prove the result for every pair of input words. -/

set_option Elab.async false

open X86 X86.Demo
open X86.User hiding Image
namespace LeanExe.X86.MixedSum
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Slot LeanExe.X86.Loop LeanExe.X86.Dispatch Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000

def wasm := binary_file% "../../build/x86/mixed-sum/step.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/mixed-sum/step.o", file_size% "build/x86/mixed-sum/step.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/mixed-sum/sum", file_size% "build/x86/mixed-sum/sum"⟩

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

def compiled : Native.Image := ⟨obj.text, #[0]⟩

theorem certified : Object.compileChecked wasm = .ok obj.contents := by
  refine (Object.checked_eq decoded image).mpr ⟨exact_object, ?_⟩
  decide +kernel

theorem installed :
    ∃ pos, locate obj exe .code = some pos ∧
      Implements source compiled exe pos 0 fn .scalar .typed := by
  exact files.scalar (by decide +kernel) certified (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem correct : ScalarExport wasm source obj exe "sum32" fn 0
    (fun args => .i32 (answer args)) :=
  files.scalarExport certified rfl rfl installed eval

#print axioms certified
#print axioms installed
#print axioms correct

end LeanExe.X86.MixedSum
