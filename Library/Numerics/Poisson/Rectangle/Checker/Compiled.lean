module

public import Library.Numerics.Poisson.Rectangle.Checker.Program
public import Library.Numerics.Poisson.Checker.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Poisson.Rectangle.Checker

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells
  Library.Numerics.Poisson.Checker in
verified_compile (exports := [poissonCheck2])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, make, point, join, add, sub, neg, extreme, mulEnd, mul, slope, coeffsOk, meshOk, finish,
    coeff2, resCoeff2, diffCoeff2, rowI, horner2, colI, horner2T, interiorBound, edgeBound,
    inputOk2, poissonCheck2]

end Library.Numerics.Poisson.Rectangle.Checker
