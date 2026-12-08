module

public import Library.Numerics.Fourier.Spectral.Program
public import Library.Numerics.Fourier.Spectral.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Fourier.Spectral

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [spectralJet]) compiled := [absBits, finite, nextUpBits,
  nextDownBits, endpoint, outAdd, outSub, outMul, outDiv, fmin, fmax, point, join, add, sub, extreme,
  mulEnd, mul, divEnd, divCore, div, Library.Numerics.Interval.abs, clamp, outward2,
  Library.Numerics.Interval.sq, mid, reach, lipschitz,
  Library.Numerics.Float64.Trig.kernelSin, Library.Numerics.Float64.Trig.kernelCos,
  Library.Numerics.Float64.Trig.remSmall, Library.Numerics.Float64.Trig.remMedium,
  Library.Numerics.Float64.Trig.mul64, Library.Numerics.Float64.Trig.clz64,
  Library.Numerics.Float64.Trig.window, Library.Numerics.Float64.Trig.mulTop,
  Library.Numerics.Float64.Trig.shiftTop, Library.Numerics.Float64.Trig.remLarge,
  Library.Numerics.Float64.Trig.remPio2, Library.Numerics.Float64.Trig.sinWith,
  Library.Numerics.Float64.Trig.cosWith, sinI, cosI, validSpectral, omega, modeStep,
  spectralJetWith, spectralJet]

end Library.Numerics.Fourier.Spectral
