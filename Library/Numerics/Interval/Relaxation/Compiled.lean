module

public import Library.Numerics.Interval.Relaxation.Program
public import Library.Numerics.Interval.Relaxation.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Interval.Relaxation

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
  Library.Numerics.LinearAlgebra.Interval.Affine in
verified_compile (exports := [tanhRelax, tanhCheck])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, Library.Numerics.Interval.abs, clamp,
    Library.Numerics.Interval.sq, outward2, outward4, Library.Numerics.Float64.Tanh.expm1Kernel,
    Library.Numerics.Float64.Tanh.expm1, Library.Numerics.Float64.Tanh.tanh, increasing4, tanhI,
    tanhVal, tanhSlope, allFinite, slopeOn, gapAt, gapMV, relaxOf, tanhRelax, atLeast, atMost,
    lowerOk, upperOk, validCheck, cellsOk, tanhCheck]

end Library.Numerics.Interval.Relaxation
