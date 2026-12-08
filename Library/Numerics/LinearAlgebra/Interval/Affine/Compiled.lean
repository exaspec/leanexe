module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Interval.Affine

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval in
verified_compile (exports := [intervalMatVec, intervalAffine, intervalAffineBatch])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outMul, join, add, point,
    dotTerm, rowDot, allFinite, validBox, validMatVec, validAffine, collect, intervalMatVec,
    intervalAffine, validBatch, intervalAffineBatch]

end Library.Numerics.LinearAlgebra.Interval.Affine
