module

public import TestSupport.Modules.Positivity

@[expose] public section

/-! The cases of the module `positivity`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Positivity.Cases.lines
