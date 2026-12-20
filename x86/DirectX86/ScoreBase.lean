import DirectX86.Score
import DirectX86.CompileStages
import DirectX86.ImageProof
import LeanExe.Pipeline.FileBytes

/-! Recover the Wasm module and the two ELF sections from the files. -/

set_option Elab.async false

namespace LeanExe.X86.Score
open LeanExe.X86.Link LeanExe.X86.Native Wasm

set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 8000000

def wasm := binary_file% "../../build/x86/score/score.wasm"

def obj : Disk :=
  ⟨file_nat% "build/x86/score/score.o", file_size% "build/x86/score/score.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/score/score", file_size% "build/x86/score/score"⟩

theorem decoded : Encoding.decode wasm = .ok source := by
  apply Encoding.decode_encode
  · intro f mem
    change f ∈ [distance, increment, score] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide +kernel
  · exact LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem linked : Preserved obj exe .code ∧ Preserved obj exe .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem files : Artifacts wasm source obj exe :=
  artifacts decoded linked (by decide +kernel)

def table : Array Nat := #[0, 249, 522]

def labels : Array (Option Nat) :=
  #[some 0, some 249, some 522, some 189, some 228, some 208, some 218,
    some 462, some 501, some 481, some 491, some 871, some 910, some 890, some 900]

def links : Array (Nat × Label) :=
  #[(204, 4), (214, 4), (224, 4), (477, 8), (487, 8), (497, 8), (886, 12), (896, 12), (906, 12)]

def marks : Array Bool :=
  let bits : Nat := 0x5408042108428808094e4cccc0ccccccc0ccccccc0cc0ccccc0ccccc0ccccccc0cc0ccccc0ccccc0ccc8440408081024a8c2886a0402108421440404a7266660666666606666606666606664220204040812546144350201084210a20202539333303333333033333333321101020204092a30a21
  ((List.range 931).map bits.testBit).toArray

#print axioms files
end LeanExe.X86.Score
