module

public import TestSupport.Modules.Fft

@[expose] public section

/-! The cases of the module `fft`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Fourier.Fft.Cases.lines
