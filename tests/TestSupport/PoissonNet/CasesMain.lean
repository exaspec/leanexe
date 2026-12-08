module

public import TestSupport.Modules.PoissonNet

@[expose] public section

/-! The cases of the module `libpoissonnet`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Poisson.Network.Cases.lines
