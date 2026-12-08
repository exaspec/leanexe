module

public import Demos.LineRatingForecast.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

/-! The forecast gate compiled with the trajectory checker and the interval operations that it
calls. -/

namespace Demos.LineRatingForecast

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.Trajectory Library.Numerics.Float64 in
verified_compile (exports := [gate])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, make, point, join, add, sub, extreme, mulEnd, mul, divEnd, divCore, div,
    Library.Numerics.Interval.abs, outward2, increasing, Tanh.expm1Kernel, Tanh.expm1, expm1I,
    hornerI, hornerDerivI, coeffAt, polyMul, addConst, compose, polySub, pointsI, derivI, evalI,
    Library.Numerics.Trajectory.segment, segmentStep, allFinite, valid, certify, gate]

end Demos.LineRatingForecast
