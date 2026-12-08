module

public import Library.Numerics.Integration.Adaptive.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Integration.Adaptive

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.Integration Library.Numerics.Integration.Simpson
  Library.Numerics.LinearAlgebra.Interval.Contraction in
verified_compile (exports := [integrateAdaptive])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, Library.Numerics.Interval.abs, hornerI,
    widen, cellWidth, coeffsFinite, cellValue, cellError, rise4, hornerD4, midI, d4Bound,
    simpsonCell, marchStep, march, validAdaptive, integrateAdaptive]

end Library.Numerics.Integration.Adaptive
