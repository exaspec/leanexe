module

public import Library.Numerics.Interval.Crown.Program
public import Library.Numerics.Interval.Crown.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Interval.Crown

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
  Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
  Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation in
verified_compile (exports := [crownBound])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, make, point, join, add, sub, extreme, mulEnd, mul, Library.Numerics.Interval.abs, clamp,
    Library.Numerics.Interval.sq, outward2, outward4, Library.Numerics.Float64.Tanh.expm1Kernel,
    Library.Numerics.Float64.Tanh.expm1, Library.Numerics.Float64.Tanh.tanh, increasing4, tanhI,
    tanhVal, tanhSlope, slopeOn, gapAt, gapMV, relaxOf, tanhRelax, atLeast, atMost, lowerOk,
    upperOk, allFinite, validCheck, cellsOk, tanhCheck, validDot, dotTerm, intervalDot, rowDot,
    validBox, validMatVec, validAffine, collect, intervalMatVec, intervalAffine,
    Library.Numerics.Interval.AffineForms.mid, offset, bound,
    mids, offsets, allAccepted, wOffAt, bOffAt, weights, weightsT, biases, tanhBox, actBox, preBox,
    nodes, propose, relaxAt, relaxStatus, advance, mags, backAffine, backTanh, backStep, upper,
    smallDims, validCrown, negs, crownBound]

end Library.Numerics.Interval.Crown
