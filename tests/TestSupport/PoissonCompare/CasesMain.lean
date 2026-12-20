module

public import TestSupport.Modules.PoissonCompare

@[expose] public section

/-! The cases of the module `libpoissoncmp`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Poisson.Comparison.Cases.lines
