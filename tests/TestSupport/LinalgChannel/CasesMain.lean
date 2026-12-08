module

public import TestSupport.Modules.LinalgChannel

@[expose] public section

/-! The cases of the module `liblinalgchannel`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Interval.Channel.Cases.lines
