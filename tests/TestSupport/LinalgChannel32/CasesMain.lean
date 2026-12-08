module

public import TestSupport.Modules.LinalgChannel32

@[expose] public section

/-! The cases of the module `liblinalgchannel32`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Interval.Channel32.Cases.lines
