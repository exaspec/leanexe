module

public import TestSupport.Modules.Spectral

@[expose] public section

/-! The cases of the module `spectral`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Fourier.Spectral.Cases.lines
