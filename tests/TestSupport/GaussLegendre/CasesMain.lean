module

public import TestSupport.Modules.GaussLegendre

@[expose] public section

/-! The cases of the module `libgausslegendre`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Integration.Gauss.Cases.lines
