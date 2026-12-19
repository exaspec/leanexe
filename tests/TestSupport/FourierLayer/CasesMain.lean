module

public import TestSupport.Modules.FourierLayer

@[expose] public section

/-! The cases of the module `fourierlayer`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Fourier.Layer.Cases.lines
