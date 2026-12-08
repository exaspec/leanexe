module

public import TestSupport.Modules.Poisson

@[expose] public section

/-! The cases of the module `libpoisson`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Poisson.Checker.Cases.lines
