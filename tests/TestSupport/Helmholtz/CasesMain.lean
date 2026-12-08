module

public import TestSupport.Modules.Helmholtz

@[expose] public section

/-! The cases of the module `libhelmholtz`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Helmholtz.Checker.Cases.lines
