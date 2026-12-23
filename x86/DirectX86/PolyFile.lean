import DirectX86.PolyProof
import DirectX86.DriverProof
import DirectX86.File
import LeanExe.Pipeline.FileBytes

/-! Link the Wasm input and ELF output written by the x86 target. -/

open X86 X86.Demo X86.User

namespace LeanExe.X86.Poly
open Verified.Examples.Poly

file_theorems input compiled "../../build/x86/poly.wasm" from compiled.bytes

def fileNumber := file_nat% "build/x86/poly.elf"
def fileLength := file_size% "build/x86/poly.elf"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem emitted : elf 0 0 0 = some (fileBytes fileNumber fileLength) := by
  apply of_fileOk
  decide +kernel

private theorem translate_poly {src : ByteArray} {bytes : List Byte} (a b c : UInt64)
    (hd : Wasm.Encoding.decode src = .ok compiled.module) (he : elf a b c = some bytes) :
    fromWasm src "poly" #[a, b, c] = .ok bytes := by
  have eq : (fun i : Fin (#[a, b, c] : Array UInt64).size => #[a, b, c][i]) = inputs a b c := by
    funext i
    change Fin 3 at i
    match i with
    | 0 | 1 | 2 => rfl
  unfold elf at he
  simp only [fromWasm, hd, exported, translate, eq, he]

/-- The command's pure translation on the actual input yields the actual output. -/
theorem translated :
    fromWasm (binary_file% "../../build/x86/poly.wasm") "poly" #[0, 0, 0] =
      .ok (fileBytes fileNumber fileLength) := by
  exact translate_poly 0 0 0 input_file_decode emitted

theorem file_prints :
    PrintsWhenRun (File.ofList (fileBytes fileNumber fileLength)) "-7\n" := by
  rw [← show output (poly 0 0 0) = "-7\n" by decide +kernel]
  exact fromWasm_of_pure translated input_file_decode exported fun env st =>
    compiled.poly.pure env st (0, 0, 0)

#print axioms translated
#print axioms file_prints

end LeanExe.X86.Poly
