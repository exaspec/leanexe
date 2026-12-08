module

public import TestSupport.Modules.LinalgChannel32Host

@[expose] public section

/-! The cases of the module `liblinalgchannel32host`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Interval.Channel32Host.Cases.lines
