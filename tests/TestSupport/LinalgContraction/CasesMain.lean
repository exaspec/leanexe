module

public import TestSupport.Modules.LinalgContraction

@[expose] public section

/-! The cases of the module `liblinalgcontraction`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Interval.Contraction.Cases.lines
