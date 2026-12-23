import DirectX86.Square
import DirectX86.SumSq
import DirectX86.Clamp
import DirectX86.DriverProof
import DirectX86.File
import LeanExe.Pipeline.FileBytes

/-! These theorems name both files written by the example driver. -/

open X86 X86.Demo X86.User
namespace LeanExe.X86

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000


namespace Square
open Verified.Examples.Calls

file_theorems fixed compiled "../../build/x86/sq.wasm" from compiled.bytes

def executable := fileBytes (file_nat% "build/x86/sq.elf") (file_size% "build/x86/sq.elf")

theorem translated :
    fromWasm (binary_file% "../../build/x86/sq.wasm") "sq" #[7] =
      .ok executable := by
  let args : Array UInt64 := #[7]
  have h : translate compiled.module 2 (fun i : Fin args.size => args[i]) = some executable := by
    unfold executable
    apply of_fileOk
    decide +kernel
  dsimp only [args] at h
  simp only [fromWasm, fixed_file_decode, exported, h]

theorem file_prints : PrintsWhenRun (File.ofList executable) "49\n" := by
  have h : elf 7 = some executable := by
    unfold executable
    apply of_fileOk
    decide +kernel
  rw [← show output (sq 7) = "49\n" by decide +kernel]
  exact correct 7 h

#print axioms translated
#print axioms file_prints

end Square

namespace SumSq
open Verified.Examples.Calls

file_theorems fixed compiled "../../build/x86/sumSq.wasm" from compiled.bytes

def executable := fileBytes (file_nat% "build/x86/sumSq.elf") (file_size% "build/x86/sumSq.elf")

theorem translated :
    fromWasm (binary_file% "../../build/x86/sumSq.wasm") "sumSq" #[3, 4] =
      .ok executable := by
  let args : Array UInt64 := #[3, 4]
  have h : translate compiled.module 3 (fun i : Fin args.size => args[i]) = some executable := by
    unfold executable
    apply of_fileOk
    decide +kernel
  dsimp only [args] at h
  simp only [fromWasm, fixed_file_decode, exported, h]

theorem file_prints : PrintsWhenRun (File.ofList executable) "25\n" := by
  have h : elf 3 4 = some executable := by
    unfold executable
    apply of_fileOk
    decide +kernel
  rw [← show output (sumSq 3 4) = "25\n" by decide +kernel]
  exact correct 3 4 h

#print axioms translated
#print axioms file_prints

end SumSq

namespace Clamp
open Verified.Examples.Select

file_theorems fixed compiled "../../build/x86/clamp.wasm" from compiled.bytes

def executable := fileBytes (file_nat% "build/x86/clamp.elf") (file_size% "build/x86/clamp.elf")

theorem translated :
    fromWasm (binary_file% "../../build/x86/clamp.wasm") "clamp" #[7, 2, 6] =
      .ok executable := by
  let args : Array UInt64 := #[7, 2, 6]
  have h : translate compiled.module 4 (fun i : Fin args.size => args[i]) = some executable := by
    unfold executable
    apply of_fileOk
    decide +kernel
  dsimp only [args] at h
  simp only [fromWasm, fixed_file_decode, exported, h]

theorem file_prints : PrintsWhenRun (File.ofList executable) "6\n" := by
  have h : elf 7 2 6 = some executable := by
    unfold executable
    apply of_fileOk
    decide +kernel
  rw [← show output (clamp 7 2 6) = "6\n" by decide +kernel]
  exact correct 7 2 6 h

#print axioms translated
#print axioms file_prints

end Clamp

end LeanExe.X86
