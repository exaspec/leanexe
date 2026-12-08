module

public import TestSupport.Modules.LinalgInflated

@[expose] public section

/-! The cases of the module `liblinalginflated`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Inflated.Cases.lines
