module

public import TestSupport.Modules.Simpson

@[expose] public section

/-! The cases of the module `libsimpson`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Integration.Simpson.Cases.lines
