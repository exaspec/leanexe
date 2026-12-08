module

public import Library.Numerics.LinearAlgebra.Inflated.Affine.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Inflated.Affine

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Inflated
  Library.Numerics.LinearAlgebra.Interval.Affine in
verified_compile (exports := [intervalAffineInflated])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmax, join, add, point, allFinite, validBox, validMatVec, validAffine, collect, selEnd,
    selDotAt, magTerm, magBoundAt, budget, rowEnclosure, intervalAffineInflated]

end Library.Numerics.LinearAlgebra.Inflated.Affine
