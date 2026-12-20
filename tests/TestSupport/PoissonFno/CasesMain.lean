module

public import TestSupport.Modules.PoissonFno

@[expose] public section

/-! The cases of the module `libpoissonfno`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Poisson.Fno.Cases.lines
