module

public import Library.Numerics.Poisson.Fno.Program
public import Library.Numerics.Fourier.Fno.Encoding
public import Library.Numerics.Poisson.Checker.Encoding
public import Library.Numerics.Interval.Jets.Encoding
public import Library.Numerics.Integration.Fourier.Encoding
public import Library.Numerics.Fourier.Spectral.Encoding
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! The network's Poisson checker compiled with every function that it calls: the network with the
interval library, the affine maps, the weighted sum, the panel integrator, the jets, the Fourier
coefficients, and the spectral sum, the cell family's `slope`, and the polynomial checker's
`finish`, and with the Fourier layer's `trigJets`, which gives the jets of a trigonometric forcing.
-/

namespace Library.Numerics.Poisson.Fno

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
  Library.Numerics.LinearAlgebra.Interval.Affine Library.Numerics.Interval.Jets
  Library.Numerics.Fourier.Spectral Library.Numerics.Fourier.Layer
  Library.Numerics.Fourier.Fno in
verified_compile (exports := [fnoPoissonCheck, trigJets]) compiled := [absBits, finite, nextUpBits,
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
  copyArr, fnoWith, fno, validTrig, trigJetsWith, trigJets,
  Library.Numerics.Interval.Cells.slope, Library.Numerics.Poisson.Checker.finish,
  cellI, cellResidual, residualMax, endGap, poissonFnoOk, fnoPoissonCheckWith,
  fnoPoissonCheck]

end Library.Numerics.Poisson.Fno
