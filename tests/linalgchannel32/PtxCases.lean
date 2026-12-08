import TestSupport.Modules.LinalgChannel32

/-! The PTX case lines of the binary32 channel contraction, in the format of
`tests/ptx/Cases.lean`, for `make linalgchannel32`.  Run with `lake env lean --run`. -/

def main : IO Unit := Library.Numerics.LinearAlgebra.Interval.Channel32.Cases.ptxLines
