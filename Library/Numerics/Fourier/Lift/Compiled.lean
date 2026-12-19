module

public import Library.Numerics.Fourier.Lift.Program
public import Library.Numerics.Fourier.Lift.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! The lifted forcing compiled with the programs that it calls as they stand: the binary64 sine
and cosine with their tables, the radix-2 transform and the bridge, the interval library and its
tanh, the spectral sum, and the interval jets with the interval affine maps.  The module exports
`forcingJet`, `liftJet`, and `liftCoeffs`, wrappers that pass the library's tables. -/

namespace Library.Numerics.Fourier.Lift

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
  Library.Numerics.Fourier.Fft Library.Numerics.Interval.Jets in
verified_compile (exports := [forcingJet, liftJet, liftCoeffs])
  compiled := [Trig.kernelSin, Trig.kernelCos, Trig.remSmall, Trig.remMedium, Trig.mul64,
    Trig.clz64, Trig.window, Trig.mulTop, Trig.shiftTop, Trig.remLarge, Trig.remPio2, Trig.sinWith,
    Trig.cosWith, Library.Numerics.Fourier.twiddleWith, levels, reverse, absSum, massOk, coreWith,
    fftWith, absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, make, point, join, add, sub, extreme, mulEnd, mul, divEnd, divCore, div,
    Library.Numerics.Interval.abs, clamp, outward2, Library.Numerics.Interval.sq,
    Library.Numerics.Interval.mid, reach, lipschitz, sinI, cosI,
    Library.Numerics.Fourier.Spectral.validSpectral, Library.Numerics.Fourier.Spectral.omega,
    Library.Numerics.Fourier.Spectral.modeStep, Library.Numerics.Fourier.Spectral.spectralJetWith,
    Library.Numerics.Fourier.Bridge.samplesFinite, Library.Numerics.Fourier.Bridge.bridgeOk,
    Library.Numerics.Fourier.Bridge.massI, Library.Numerics.Fourier.Bridge.fftRate,
    Library.Numerics.Fourier.Bridge.fftTiny, Library.Numerics.Fourier.Bridge.radiusI,
    Library.Numerics.Fourier.Bridge.slot, Library.Numerics.Fourier.Bridge.around,
    Library.Numerics.Fourier.Bridge.fftCoeffsWith,
    proper, wellFormed, jetOk, Library.Numerics.LinearAlgebra.Interval.dotTerm,
    Library.Numerics.LinearAlgebra.Interval.Affine.rowDot,
    Library.Numerics.LinearAlgebra.Interval.Affine.allFinite,
    Library.Numerics.LinearAlgebra.Interval.Affine.validBox,
    Library.Numerics.LinearAlgebra.Interval.Affine.validMatVec,
    Library.Numerics.LinearAlgebra.Interval.Affine.validAffine,
    Library.Numerics.LinearAlgebra.Interval.Affine.collect,
    Library.Numerics.LinearAlgebra.Interval.Affine.intervalMatVec,
    Library.Numerics.LinearAlgebra.Interval.Affine.intervalAffine, jetAffine, outward4,
    Tanh.expm1Kernel, Tanh.expm1, Tanh.tanh, increasing4, tanhI, tanhVal, tanhSlope, jetTanhOf,
    jetTanhWith, jetTanh, jetAt, jetAccepted, collectJets, validJetVec, jetTanhVec, jetLayer,
    forcingJetWith, paramsOk, cellOk, liftJetWith, NodeVal.low, NodeVal.width, widthI, nodeCell,
    nodeVal, nodesOk, samplesOf, etaOf, m2I, channelCoeffs, concat4, validN, liftCoeffsWith,
    forcingJet, liftJet, liftCoeffs]

end Library.Numerics.Fourier.Lift
