module

public import TestSupport.Modules.LinalgAffine

@[expose] public section

/-! The cases of the module `liblinalgaffine`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Interval.Affine.Cases.lines
