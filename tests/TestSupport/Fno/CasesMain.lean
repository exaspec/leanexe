module

public import TestSupport.Modules.Fno

@[expose] public section

/-! The cases of the module `fno`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Fourier.Fno.Cases.lines
