module

public import TestSupport.Modules.Adaptive

@[expose] public section

/-! The cases of the module `libadaptive`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Integration.Adaptive.Cases.lines
