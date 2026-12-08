module

public import TestSupport.Modules.Integration

@[expose] public section

/-! The cases of the module `libintegration`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Integration.Cases.lines
