module

public import Library.Numerics.Poisson.Learned.Encoding
public import Library.Numerics.Fourier.Lift.Encoding
public import Library.Numerics.Fourier.Fno.Encoding
public import Library.Numerics.Poisson.Comparison.Encoding
public import Library.Numerics.Integration.Fourier.Encoding
public import Library.Numerics.Fourier.Spectral.Encoding
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! The learned operator's checker compiled with the programs that it calls as they stand: the
binary64 sine and cosine with their tables, the radix-2 transform and the bridge, the interval
library and its tanh, the spectral sum, the interval jets with the interval affine maps, the lift's
jets and coefficients, the network's affine and spectral cells, and the comparison checker.  The
module exports `learnedPoisson`, a wrapper that passes the library's tables.  The bridge's check of
its samples is listed as `samplesFinite`, since the interval affine maps define their own
`allFinite` and `verified_compile` names its declarations by the last component. -/

namespace Library.Numerics.Poisson.Learned

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
  Library.Numerics.Fourier.Fft Library.Numerics.Interval.Jets Library.Numerics.Fourier.Lift
  Library.Numerics.Poisson.Comparison in
verified_compile (exports := [learnedPoisson])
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
    proper, wellFormed, jetOk, jetAddCore, jetAdd, Library.Numerics.LinearAlgebra.Interval.dotTerm,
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
    Library.Numerics.Fourier.Fno.affineCell, Library.Numerics.Fourier.Fno.spectralCell,
    comparisonFinite, ordered, sizesOk, inputOk, gridFactor, secondDiff, rightSide, nodeTest,
    nodesTest, nodalWord, residualWord, boundWord, within, poissonCompare,
    cellCountOk, sampleCountOk, shapeOk, entriesOk, meshPoints, LiftCell.chan, liftCell,
    liftedField, fourierField, affineLayer, tanhLayer, enclosuresWith, learnedPoissonWith,
    learnedPoisson]

end Library.Numerics.Poisson.Learned
