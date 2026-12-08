module

public import TestSupport.Modules.LinalgTanhNet

@[expose] public section

/-! The cases of the module `liblinalgtanhnet`, which `make case-lines` collects. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.TanhNet.Cases.lines
