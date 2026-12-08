module

public import TestSupport.Modules.Poisson2

@[expose] public section

/-! The cases of the module `libpoisson2`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Poisson.Rectangle.Checker.Cases.lines
