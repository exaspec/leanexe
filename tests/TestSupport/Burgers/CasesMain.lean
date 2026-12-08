module

public import TestSupport.Burgers.Cases

@[expose] public section

/-! The cases of the module `burgers`, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Burgers.Cases.lines
