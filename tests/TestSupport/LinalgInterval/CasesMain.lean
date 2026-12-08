module

public import TestSupport.Modules.LinalgInterval

@[expose] public section

/-! The cases of the module `liblinalginterval`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Interval.Cases.lines
