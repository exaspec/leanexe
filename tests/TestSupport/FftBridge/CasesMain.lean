module

public import TestSupport.Modules.FftBridge

@[expose] public section

/-! The cases of the module `fftbridge`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Fourier.Bridge.Cases.lines
