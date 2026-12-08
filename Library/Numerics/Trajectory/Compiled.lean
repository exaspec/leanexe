module

public import Library.Numerics.Trajectory.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

/-! The trajectory checker compiled with the interval operations, `expm1`, and the interval
Horner rules that it calls. -/

namespace Library.Numerics.Trajectory

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.Float64 in
verified_compile (exports := [certify])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, make, point, join, add, sub, extreme, mulEnd, mul, divEnd, divCore, div,
    Library.Numerics.Interval.abs, outward2, increasing, Tanh.expm1Kernel, Tanh.expm1, expm1I,
    hornerI, hornerDerivI, coeffAt, polyMul, addConst, compose, polySub, pointsI, derivI, evalI,
    segment, segmentStep, allFinite, valid, certify]

end Library.Numerics.Trajectory
