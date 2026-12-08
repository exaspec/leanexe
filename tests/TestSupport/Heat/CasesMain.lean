module

public import TestSupport.Heat.Cases

@[expose] public section

/-! The cases of the module `heat`, which `make case-lines` collects. -/

def main : IO Unit := TestSupport.Heat.Cases.lines
