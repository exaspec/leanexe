module

public import Library.Numerics.Interval.AffineForms.Program
public import Library.Numerics.Interval.AffineForms.Tanh
public import Library.Numerics.Interval.Relaxation.Encoding
public import Library.Numerics.Interval.AffineForms.Encoding
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Interval.AffineForms

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
  Library.Numerics.LinearAlgebra.Interval.Affine Library.Numerics.Interval.Jets
  Library.Numerics.Interval.Relaxation in
verified_compile (exports := [formAffine, formRange, formTanh])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, make, point, join, add, sub, dotTerm, rowDot, allFinite, validBox, validMatVec,
    validAffine, validBatch, collect, intervalMatVec, intervalAffine, intervalAffineBatch,
    allNonneg, validForms, validFormAffine, absF, mid, offset, bound, mids, offsets, allAccepted,
    resWeights, resValues, formAffineOf, zeros, formAffine, rangeWeights, rangeValues, widen,
    formRange, extreme, mulEnd, mul, Library.Numerics.Interval.abs, clamp,
    Library.Numerics.Interval.sq, outward2, outward4, Library.Numerics.Float64.Tanh.expm1Kernel,
    Library.Numerics.Float64.Tanh.expm1, Library.Numerics.Float64.Tanh.tanh, increasing4, tanhI,
    tanhVal, tanhSlope, slopeOn, gapAt, relaxOf, tanhRelax, relaxations, allRelaxed, slopes,
    intercepts, gaps, allChecked, formTanhWith, formTanhOf, formTanh]

end Library.Numerics.Interval.AffineForms
