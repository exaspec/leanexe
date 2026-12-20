module

public import TestSupport.Modules.FourierLift

@[expose] public section

/-! The cases of the module `fourierlift`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.Fourier.Lift.Cases.lines
