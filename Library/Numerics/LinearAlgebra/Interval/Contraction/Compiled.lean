module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [weightedSum, complexWeightedSum])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin, fmax,
    join, add, sub, extreme, mulEnd, mul, validSum, sumLoop, widen, weightedSum, cmul, validComplex,
    complexLoop, complexWeightedSum]

end Library.Numerics.LinearAlgebra.Interval.Contraction
