module

public import TestSupport.Modules.LinalgInflatedAffine

@[expose] public section

/-! The cases of the module `liblinalginflatedaffine`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Inflated.Affine.Cases.lines
