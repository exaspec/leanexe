module

public import TestSupport.Modules.Cells

@[expose] public section

/-! The cases of the module `libcells`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Interval.Cells.Cases.lines
