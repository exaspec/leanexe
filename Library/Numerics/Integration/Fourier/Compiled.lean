module

public import Library.Numerics.Integration.Fourier.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! The Fourier coefficients compiled with the binary64 sine and cosine that they call.  The
wrappers `fourierCoeff` and `fourierCoeffs` pass the library's tables, which the module holds in
data segments. -/

namespace Library.Numerics.Integration.Fourier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
  Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval.Contraction in
verified_compile (exports := [fourierCoeff, fourierCoeffs])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, point, join, add, sub, neg, extreme, mulEnd, mul, divEnd, divCore, div, clamp,
    outward2, ofInt, mid, reach, lipschitz,
    Trig.kernelSin, Trig.kernelCos, Trig.remSmall, Trig.remMedium, Trig.mul64, Trig.clz64,
    Trig.window, Trig.mulTop, Trig.shiftTop, Trig.remLarge, Trig.remPio2, Trig.sinWith,
    Trig.cosWith, sinI, cosI,
    validSum, sumLoop, widen, weightedSum, validNodes, validMesh, cellWidth, widthsOk,
    integratePanels,
    modeOk, frequency, cellCos, cellSin, allAccepted, mean, modeCoeff, validInput, fourierCoeffWith,
    fourierCoeff, fourierCoeffsWith, fourierCoeffs]

end Library.Numerics.Integration.Fourier
