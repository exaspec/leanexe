module

public import TestSupport.Modules.Relax

@[expose] public section

/-! The cases of the module `librelax`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Interval.Relaxation.Cases.lines
