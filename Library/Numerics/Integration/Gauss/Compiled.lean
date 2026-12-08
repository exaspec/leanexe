module

public import Library.Numerics.Integration.Gauss.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval.Contraction in
verified_compile (exports := [gaussNodes, gaussLegendre2, gaussPolynomial])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, hornerI, validSum, sumLoop, widen,
    weightedSum, validNodes, cellWidth, widthsOk, coeffsFinite, gaussNode, allAccepted, gaussNodes,
    average, cellAverage, cellGauss, gaussRemainder, validGauss, gaussLegendre2, gaussPolynomial]

end Library.Numerics.Integration.Gauss
