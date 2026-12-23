module

public import DirectX86.BranchProof
public import Verified.Examples.Select

@[expose] public section

open X86 X86.User X86.Demo Wasm

namespace LeanExe.X86.Clamp
open Verified.Examples.Select

def inputs (x lo hi : UInt64) : Fin 3 → UInt64
  | 0 => x
  | 1 => lo
  | 2 => hi

theorem exported : compiled.module.findExport "clamp" = some 4 := by decide +kernel

def elf (x lo hi : UInt64) := emitBranch compiled.module 4 (inputs x lo hi)

theorem lowered : lowerBranch compiled.module 4 3 =
    some (.lt 0 1 (.arg 1) (.lt 2 0 (.arg 2) (.arg 0))) := by
  decide +kernel

theorem total (x lo hi : UInt64) : ∃ bytes, elf x lo hi = some bytes := by
  refine ⟨_, emitBranch_some (inputs x lo hi) lowered ?_⟩
  simp only [program, Decision.close, chooseLT, Expr.code, List.length_append,
    List.length_cons, List.length_nil]
  decide +kernel

theorem correct (x lo hi : UInt64) {bytes : List Byte} (h : elf x lo hi = some bytes) :
    PrintsWhenRun (File.ofList bytes) (output (clamp x lo hi)) :=
  emitBranch_of_pure (y := clamp x lo hi) h fun env st => compiled.clamp.pure env st (x, lo, hi)

#print axioms total
#print axioms correct

end LeanExe.X86.Clamp
