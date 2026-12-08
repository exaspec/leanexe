module

public import Library.Numerics.Integration.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Integration

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.LinearAlgebra.Interval.Contraction in
verified_compile (exports := [integratePanels, integratePolynomial, integrateMidpoint])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, hornerI, validSum, sumLoop, widen,
    weightedSum, validNodes, validMesh, cellWidth, widthsOk, integratePanels, coeffsFinite,
    polyCell, cellsOk, integratePolynomial, cellRemainder, remainderSum, validMidpoint,
    integrateMidpoint]

end Library.Numerics.Integration
