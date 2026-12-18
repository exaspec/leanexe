import DirectX86.PolyProof
import DirectX86.File

/-! Check the bytes written by Run.lean in the x86 workspace. -/

open X86 X86.Demo X86.User

namespace LeanExe.X86.Poly

def fileNumber := file_nat% "build/x86/poly.elf"
def fileLength := file_size% "build/x86/poly.elf"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem emitted : elf 0 0 0 = some (fileBytes fileNumber fileLength) := by
  apply of_fileOk
  decide +kernel

theorem file_prints :
    PrintsWhenRun (File.ofList (fileBytes fileNumber fileLength)) "-7\n" := by
  have h := (correct 0 0 0 emitted).2
  rw [show output (Verified.Examples.Poly.poly 0 0 0) = "-7\n" by decide +kernel] at h
  exact h

#print axioms file_prints

end LeanExe.X86.Poly
