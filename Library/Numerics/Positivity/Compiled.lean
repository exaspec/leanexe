module

public import Library.Numerics.Positivity.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

/-! The positivity check compiled with the interval operations and the trajectory checker's test of
finite coefficients. -/

namespace Library.Numerics.Positivity

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.Trajectory in
verified_compile (exports := [check])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outMul, fmin, fmax,
    make, point, join, add, extreme, mulEnd, mul, allFinite, edge, rowI, patchI, cellStep, valid,
    check]

end Library.Numerics.Positivity
