module

public import TestSupport.Modules.Crown

@[expose] public section

/-! The cases of the module `libcrown`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Interval.Crown.Cases.lines
