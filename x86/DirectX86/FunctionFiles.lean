import DirectX86.RuntimeExamples
import DirectX86.File
import DirectX86.LinkProof
import LeanExe.Pipeline.FileBytes

/-! Each theorem fixes the bytes read from disk before quantifying over
all register arguments. Its return rule includes the trailing RET. -/

open X86 X86.Demo
namespace LeanExe.X86
open LeanExe.X86.Runtime

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def functionHost : Link.Disk :=
  ⟨file_nat% "build/x86/functions", file_size% "build/x86/functions"⟩

/-- The entire ELF function symbol, including RET, must lie in a
file-backed read/execute segment of the linked Linux executable. -/
def linkedFunction (name : String) (len : Nat) : Option (List Byte) := do
  let f := functionHost
  guard (f.header && (f.read 16 2 == 2 || f.read 16 2 == 3))
  let addr ← f.symbol name 0x12 len
  let off ← f.mapped addr len 5
  return fileBytes (f.read off len) len

namespace Poly
open Verified.Examples.Poly

file_theorems source compiled "../../build/x86/poly.wasm" from compiled.bytes

def binary := fileBytes (file_nat% "build/x86/poly.bin") (file_size% "build/x86/poly.bin")

theorem binary_returns :
    Runtime.fromWasm (binary_file% "../../build/x86/poly.wasm") "poly" = .ok binary ∧
      ∃ t : Tree 3, functionBytes t = binary ∧
        linkedFunction "x86_poly" (functionBytes t).length = some (functionBytes t) ∧
        ∀ a b c, Returns t.code (Poly.inputs a b c) (poly a b c) := by
  have h : (Native.selected compiled.module 2 3).map functionBytes = some binary := by
    unfold binary
    apply of_fileOk
    decide +kernel
  obtain ⟨t, emitted, selected, correct⟩ := Poly.runtime
  rw [selected, Option.map_some, Option.some.injEq] at h
  refine ⟨(emitted _ source_file_decode).trans (congrArg Except.ok h), t, h, ?_, correct⟩
  rw [h]
  decide +kernel

#print axioms binary_returns

end Poly

namespace Square
open Verified.Examples.Calls

file_theorems source compiled "../../build/x86/sq.wasm" from compiled.bytes

def binary := fileBytes (file_nat% "build/x86/sq.bin") (file_size% "build/x86/sq.bin")

theorem binary_returns :
    Runtime.fromWasm (binary_file% "../../build/x86/sq.wasm") "sq" = .ok binary ∧
      ∃ t : Tree 1, functionBytes t = binary ∧
        linkedFunction "x86_sq" (functionBytes t).length = some (functionBytes t) ∧
        ∀ x, Returns t.code (fun _ : Fin 1 => x) (sq x) := by
  have h : (Native.selected compiled.module 2 1).map functionBytes = some binary := by
    unfold binary
    apply of_fileOk
    decide +kernel
  obtain ⟨t, emitted, selected, correct⟩ := Square.runtime
  rw [selected, Option.map_some, Option.some.injEq] at h
  refine ⟨(emitted _ source_file_decode).trans (congrArg Except.ok h), t, h, ?_, correct⟩
  rw [h]
  decide +kernel

#print axioms binary_returns

end Square

namespace SumSq
open Verified.Examples.Calls

file_theorems source compiled "../../build/x86/sumSq.wasm" from compiled.bytes

def binary := fileBytes (file_nat% "build/x86/sumSq.bin") (file_size% "build/x86/sumSq.bin")

theorem binary_returns :
    Runtime.fromWasm (binary_file% "../../build/x86/sumSq.wasm") "sumSq" = .ok binary ∧
      ∃ t : Tree 2, functionBytes t = binary ∧
        linkedFunction "x86_sumSq" (functionBytes t).length = some (functionBytes t) ∧
        ∀ x y, Returns t.code (SumSq.inputs x y) (sumSq x y) := by
  have h : (Native.selected compiled.module 3 2).map functionBytes = some binary := by
    unfold binary
    apply of_fileOk
    decide +kernel
  obtain ⟨t, emitted, selected, correct⟩ := SumSq.runtime
  rw [selected, Option.map_some, Option.some.injEq] at h
  refine ⟨(emitted _ source_file_decode).trans (congrArg Except.ok h), t, h, ?_, correct⟩
  rw [h]
  decide +kernel

#print axioms binary_returns

end SumSq

namespace Clamp
open Verified.Examples.Select

file_theorems source compiled "../../build/x86/clamp.wasm" from compiled.bytes

def binary := fileBytes (file_nat% "build/x86/clamp.bin") (file_size% "build/x86/clamp.bin")

theorem binary_returns :
    Runtime.fromWasm (binary_file% "../../build/x86/clamp.wasm") "clamp" = .ok binary ∧
      ∃ t : Tree 3, functionBytes t = binary ∧
        linkedFunction "x86_clamp" (functionBytes t).length = some (functionBytes t) ∧
        ∀ x lo hi, Returns t.code (Clamp.inputs x lo hi) (clamp x lo hi) := by
  have h : (Native.selected compiled.module 4 3).map functionBytes = some binary := by
    unfold binary
    apply of_fileOk
    decide +kernel
  obtain ⟨t, emitted, selected, correct⟩ := Clamp.runtime
  rw [selected, Option.map_some, Option.some.injEq] at h
  refine ⟨(emitted _ source_file_decode).trans (congrArg Except.ok h), t, h, ?_, correct⟩
  rw [h]
  decide +kernel

#print axioms binary_returns

end Clamp

end LeanExe.X86
