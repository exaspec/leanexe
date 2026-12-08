module

public import Library.Numerics.Poisson.Network.Program
public import Library.Numerics.Poisson.Checker.Encoding
public import Library.Numerics.Interval.Jets.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Poisson.Network

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells
  Library.Numerics.Interval.Jets Library.Numerics.Poisson.Checker in
verified_compile (exports := [poissonNetCheck])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, make, point, join, add, sub, neg, extreme, mulEnd, mul, Library.Numerics.Interval.abs,
    proper, wellFormed, jetOk, jetConst, jetAddCore, jetAdd, jetMulCore, jetMul, clamp,
    Library.Numerics.Interval.sq, outward2, outward4, Library.Numerics.Float64.Tanh.expm1Kernel,
    Library.Numerics.Float64.Tanh.expm1, Library.Numerics.Float64.Tanh.tanh, increasing4, tanhI,
    tanhVal, tanhSlope, jetTanhOf, jetTanhWith, jetTanh, jetAccepted, slope,
    Library.Numerics.Polynomial.hornerI, coeffsOk, meshOk, finish, idJet, neuronJet, netJet, cellResidual, endGap, residualBound, netInputOk, poissonNetCheck]

end Library.Numerics.Poisson.Network
