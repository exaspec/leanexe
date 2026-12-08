module

public import Library.Numerics.Integration.Simpson.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Integration.Simpson

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval.Contraction in
verified_compile (exports := [integrateSimpson, simpsonPolynomial])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, Library.Numerics.Interval.abs, hornerI,
    validSum, sumLoop, widen, weightedSum, validNodes, validMesh, cellWidth, widthsOk,
    integratePanels, coeffsFinite, validSimpson, cellValue, valuesOk, cellError, errorSum,
    integrateSimpson, rise4, hornerD4, midI, d4Bound, polyOk, simpsonPolynomial]

end Library.Numerics.Integration.Simpson
