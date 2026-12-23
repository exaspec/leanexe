module

public import DirectX86.Emit
public import Verified.Examples.Poly

@[expose] public section

namespace LeanExe.X86.Poly

open Verified.Examples.Poly

def inputs (a b c : UInt64) : Fin 3 → UInt64
  | 0 => a
  | 1 => b
  | 2 => c

/-- The allocator and release function precede the exported function. -/
theorem exported : compiled.module.findExport "poly" = some 2 := by
  decide +kernel

def elf (a b c : UInt64) := emit compiled.module 2 (inputs a b c)

end LeanExe.X86.Poly
