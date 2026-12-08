module

public import Library.Numerics.Poisson.Checker.Program
public import Library.Numerics.Poisson.Checker.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Poisson.Checker

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells in
verified_compile (exports := [poissonCheck])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, make, point, join, add, sub, neg, extreme, mulEnd, mul, cellOk, valid, part, used, merge,
    regionBound, slope, Library.Numerics.Polynomial.hornerI, residualCoeff, residualSize, hornerC,
    nodeI, slopeOn, gap, coeffsOk, meshOk, inputOk, finish, poissonCheck]

end Library.Numerics.Poisson.Checker
