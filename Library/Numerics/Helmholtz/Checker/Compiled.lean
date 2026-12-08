module

public import Library.Numerics.Helmholtz.Checker.Program
public import Library.Numerics.Helmholtz.Checker.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Helmholtz.Checker

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells
  Library.Numerics.Float64 Trig Library.Numerics.Poisson.Checker in
verified_compile (exports := [helmholtzCheck])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, make, point, join, add, sub, neg, extreme, mulEnd, mul, clamp, outward2,
    kernelSin, kernelCos, remSmall, remMedium, mul64, clz64, window, mulTop, shiftTop, remLarge,
    remPio2, sinWith, mid, reach, lipschitz, sinI, cellOk, valid, part, used, merge, regionBound,
    slope, hornerC, nodeI, slopeOn, coeffsOk, meshOk, helmCoeff, helmSize, residualBound, jumps,
    sinGap, finishH, inputOkH, helmholtzCheckWith, helmholtzCheck]

end Library.Numerics.Helmholtz.Checker
