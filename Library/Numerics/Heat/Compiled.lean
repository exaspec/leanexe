module

public import Library.Numerics.Heat.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Heat

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [heatCheck])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, make, point, join, add, sub, extreme, mulEnd, mul, divEnd, divCore, div, allFinite,
    valid, coefPoint, residualCoef, gapCoef, coefI, rowI, boxI, colI, boxC, gridI, hull, cellI, mag,
    absorb, absorb2, residualScan, bottomScan, sideScan, heatCheck]

end Library.Numerics.Heat
