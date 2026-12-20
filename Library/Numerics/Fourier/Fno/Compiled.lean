module

public import Library.Numerics.Fourier.Fno.Encoding
public import Library.Numerics.Fourier.Layer.Program
public import Library.Numerics.Interval.Jets.Encoding
public import Library.Numerics.Integration.Fourier.Encoding
public import Library.Numerics.Fourier.Spectral.Encoding
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! The network compiled with every function that it calls: the interval library's arithmetic, sine,
cosine, and tanh, the contraction family's weighted sum, the panel integrator, the coefficient
family's coefficients, the spectral sum, the interval affine maps, and the jets, and with the
Fourier layer's `trigJets`, which gives the input jets of a trigonometric series.  The wrappers
`fno` and `trigJets` pass the trigonometric tables, which the module holds in data segments. -/

namespace Library.Numerics.Fourier.Fno

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
  Library.Numerics.LinearAlgebra.Interval.Affine Library.Numerics.Interval.Jets
  Library.Numerics.Fourier.Spectral Library.Numerics.Fourier.Layer in
verified_compile (exports := [fno, trigJets]) compiled := [absBits, finite, nextUpBits,
  nextDownBits, endpoint, outAdd, outSub, outMul, outDiv, fmin, fmax, point, join, add, sub,
  Library.Numerics.Interval.neg, extreme, mulEnd, mul, divEnd, divCore, div,
  Library.Numerics.Interval.abs, clamp, Library.Numerics.Interval.sq, outward2,
  Library.Numerics.Interval.ofInt, Library.Numerics.Interval.mid, reach, lipschitz,
  Library.Numerics.Float64.Trig.kernelSin, Library.Numerics.Float64.Trig.kernelCos,
  Library.Numerics.Float64.Trig.remSmall, Library.Numerics.Float64.Trig.remMedium,
  Library.Numerics.Float64.Trig.mul64, Library.Numerics.Float64.Trig.clz64,
  Library.Numerics.Float64.Trig.window, Library.Numerics.Float64.Trig.mulTop,
  Library.Numerics.Float64.Trig.shiftTop, Library.Numerics.Float64.Trig.remLarge,
  Library.Numerics.Float64.Trig.remPio2, Library.Numerics.Float64.Trig.sinWith,
  Library.Numerics.Float64.Trig.cosWith, sinI, cosI,
  Library.Numerics.LinearAlgebra.Interval.Contraction.validSum,
  Library.Numerics.LinearAlgebra.Interval.Contraction.sumLoop,
  Library.Numerics.LinearAlgebra.Interval.Contraction.widen,
  Library.Numerics.LinearAlgebra.Interval.Contraction.weightedSum,
  Library.Numerics.Integration.validNodes, Library.Numerics.Integration.validMesh,
  Library.Numerics.Integration.cellWidth, Library.Numerics.Integration.widthsOk,
  Library.Numerics.Integration.integratePanels,
  Library.Numerics.Integration.Fourier.modeOk, Library.Numerics.Integration.Fourier.frequency,
  Library.Numerics.Integration.Fourier.cellCos, Library.Numerics.Integration.Fourier.cellSin,
  Library.Numerics.Integration.Fourier.allAccepted, Library.Numerics.Integration.Fourier.mean,
  Library.Numerics.Integration.Fourier.modeCoeff, Library.Numerics.Integration.Fourier.validInput,
  Library.Numerics.Integration.Fourier.fourierCoeffWith,
  validSpectral, omega, modeStep, spectralJetWith,
  proper, wellFormed, jetOk, jetAddCore, jetAdd, dotTerm, rowDot, allFinite, validBox,
  validMatVec, validAffine, collect, intervalMatVec, intervalAffine, jetAffine, outward4,
  Library.Numerics.Float64.Tanh.expm1Kernel, Library.Numerics.Float64.Tanh.expm1,
  Library.Numerics.Float64.Tanh.tanh, increasing4, tanhI, tanhVal, tanhSlope, jetTanhOf,
  jetTanhWith, jetTanh, jetAt, jetAccepted, collectJets, validJetVec,
  paramSize, affineCell, coeffField, spectralCell, layerJets, layerOk, totalSize, validFno,
  copyArr, fnoWith, fno, validTrig, trigJetsWith, trigJets]

end Library.Numerics.Fourier.Fno
