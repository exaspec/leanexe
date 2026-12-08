module

public import Library.Numerics.Interval.Jets.Program
public import Library.Numerics.Interval.Jets.Layer
public import Library.Numerics.Interval.Jets.Sharp
public import Library.Numerics.Interval.Jets.Encoding
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Interval.Jets

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
  Library.Numerics.LinearAlgebra.Interval.Affine in
verified_compile (exports := [jetConst, jetAdd, jetMul, jetAffine, jetTanh, jetTanhVec, jetLayer,
    jetTanhSharp])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outMul, fmin, fmax,
    point, join, add, extreme, mulEnd, mul, proper, wellFormed, jetOk, jetConst, jetAddCore, jetAdd,
    jetMulCore, jetMul, dotTerm, rowDot, allFinite,
    validBox, validMatVec, validAffine, collect, intervalMatVec, intervalAffine, jetAffine,
    outSub, sub, Library.Numerics.Interval.abs, clamp, Library.Numerics.Interval.sq, outward2,
    outward4, Library.Numerics.Float64.Tanh.expm1Kernel, Library.Numerics.Float64.Tanh.expm1,
    Library.Numerics.Float64.Tanh.tanh, increasing4, tanhI, tanhVal, tanhSlope, jetTanhOf,
    jetTanhWith, jetTanh, jetAt, jetAccepted, collectJets, validJetVec, jetTanhVec, jetLayer,
    hull2, curvAt, critLo, critHi, peakLo, peakHi, sharpCurv, intersection, jetTanhSharpOf,
    jetTanhSharpWith, jetTanhSharp]

end Library.Numerics.Interval.Jets
