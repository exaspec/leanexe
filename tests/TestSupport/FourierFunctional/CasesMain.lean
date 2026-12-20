module

public import TestSupport.Modules.FourierFunctional

@[expose] public section

/-! The cases of the module `fourierfunctional`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Fourier.Functional.Cases.lines
