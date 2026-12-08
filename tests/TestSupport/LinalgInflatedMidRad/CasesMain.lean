module

public import TestSupport.Modules.LinalgInflatedMidRad

@[expose] public section

/-! The cases of the module `liblinalginflatedmidrad`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Inflated.MidRad.Cases.lines
