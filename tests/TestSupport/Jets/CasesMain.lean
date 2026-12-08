module

public import TestSupport.Modules.Jets

@[expose] public section

/-! The cases of the module `libjets`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Interval.Jets.Cases.lines
