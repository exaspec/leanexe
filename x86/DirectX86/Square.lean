module

public import DirectX86.Composition
public import DirectX86.Size
public import Verified.Examples.Calls

@[expose] public section

open X86 X86.User X86.Demo Wasm

namespace LeanExe.X86.Square
open Verified.Examples.Calls

theorem exported : compiled.module.findExport "sq" = some 2 := by decide +kernel

def elf (x : UInt64) := emit compiled.module 2 (fun _ : Fin 1 => x)

/-- The other functions in the same module contain calls. The proof
needs only the code and source theorem of the selected export. -/
theorem total (x : UInt64) : ∃ bytes, elf x = some bytes := by
  have lowered : lower compiled.module 2 1 = some (.mul (.param 0) (.param 0)) := by
    decide +kernel
  refine ⟨_, emit_some (fun _ : Fin 1 => x) lowered ?_⟩
  simp only [program, Term.close, Expr.code, List.length_append,
    List.length_cons, List.length_nil]
  decide +kernel

theorem correct (x : UInt64) {bytes : List Byte} (h : elf x = some bytes) :
    PrintsWhenRun (File.ofList bytes) (output (sq x)) :=
  (emit_of_pure (y := sq x) h fun env st => compiled.sq.pure env st x).2

#print axioms total
#print axioms correct

end LeanExe.X86.Square
