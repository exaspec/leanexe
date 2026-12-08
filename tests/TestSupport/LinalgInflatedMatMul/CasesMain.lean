module

public import TestSupport.Modules.LinalgInflatedMatMul

@[expose] public section

/-! The cases of the module `liblinalginflatedmatmul`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Inflated.MatMul.Cases.lines
