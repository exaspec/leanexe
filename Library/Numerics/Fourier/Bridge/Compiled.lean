module

public import Library.Numerics.Fourier.Bridge.Program
public import Library.Numerics.Integration.Fourier.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! The bridge compiled with the radix-2 transform and the binary64 sine and cosine of its table.
The wrapper `fftCoeffs` passes the library's tables, which the module holds in data segments. -/

namespace Library.Numerics.Fourier.Bridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
  Library.Numerics.Fourier.Fft in
verified_compile (exports := [fftCoeffs])
  compiled := [Trig.kernelSin, Trig.kernelCos, Trig.remSmall, Trig.remMedium, Trig.mul64,
    Trig.clz64, Trig.window, Trig.mulTop, Trig.shiftTop, Trig.remLarge, Trig.remPio2, Trig.sinWith,
    Trig.cosWith, Library.Numerics.Fourier.twiddleWith, levels, reverse, absSum, massOk, coreWith,
    fftWith, absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outMul, outDiv, fmin,
    fmax, make, point, join, add, extreme, mulEnd, mul, divEnd, divCore, div, samplesFinite, bridgeOk,
    massI, fftRate, fftTiny, radiusI, slot, around, fftCoeffsWith, fftCoeffs]

end Library.Numerics.Fourier.Bridge
