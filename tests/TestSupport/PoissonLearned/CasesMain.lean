module

public import TestSupport.Modules.PoissonLearned

@[expose] public section

/-! The cases of the module `libpoissonlearned`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Poisson.Learned.Cases.lines
