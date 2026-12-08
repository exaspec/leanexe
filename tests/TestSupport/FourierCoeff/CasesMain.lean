module

public import TestSupport.Modules.FourierCoeff

@[expose] public section

/-! The cases of the module `libfouriercoeff`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Integration.Fourier.Cases.lines
