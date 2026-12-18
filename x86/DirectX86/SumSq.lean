module

public import DirectX86.InlineProof
public import Verified.Examples.Calls

@[expose] public section

open X86 X86.User X86.Demo Wasm

namespace LeanExe.X86.SumSq
open Verified.Examples.Calls

def inputs (x y : UInt64) : Fin 2 → UInt64
  | 0 => x
  | 1 => y

theorem exported : compiled.module.findExport "sumSq" = some 3 := by decide +kernel

def elf (x y : UInt64) := emitCalls compiled.module 3 (inputs x y)

theorem lowered : lowerCalls compiled.module 3 2 =
    some (.add (.mul (.param 0) (.param 0)) (.mul (.param 1) (.param 1))) := by
  decide +kernel

theorem total (x y : UInt64) : ∃ bytes, elf x y = some bytes := by
  refine ⟨_, emitCalls_some (inputs x y) lowered ?_⟩
  simp only [program, Term.close, Expr.code, List.length_append,
    List.length_cons, List.length_nil]
  decide +kernel

theorem correct (x y : UInt64) {bytes : List Byte} (h : elf x y = some bytes) :
    PrintsWhenRun (File.ofList bytes) (output (sumSq x y)) :=
  emitCalls_of_pure (y := sumSq x y) h fun env st => compiled.sumSq.pure env st (x, y)

#print axioms total
#print axioms correct

end LeanExe.X86.SumSq
