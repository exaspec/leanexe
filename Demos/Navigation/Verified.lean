module

public import Demos.Navigation.Program
public import Demos.Gate.GateFlat
public meta import Library.Numerics.Float64.Trig.Program
public import Verified.Reflect.Command

@[expose] public section
namespace Demos.Navigation
open Library.Numerics.Interval

instance : LeanExe.Pipeline.Flat Track
    (UInt64 × UInt64 × Array Float × Array Float × Interval) :=
  ⟨fun s => (s.status, s.verdict, s.lower, s.upper, s.distance)⟩

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Float64 Trig
  Library.Numerics.LinearAlgebra.Symmetric in
verified_compile (exports := [initial, navigate, coordinate]) compiled := [absBits, finite,
  nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv, outSqrt, fmin, fmax,
  make, point, join, add, sub, neg, extreme, mulEnd, mul, divEnd, divCore, div,
  Library.Numerics.Interval.sqrt, Library.Numerics.Interval.abs, clamp, outward2,
  kernelSin, kernelCos, remSmall, remMedium, mul64, clz64, window, mulTop, shiftTop,
  remLarge, remPio2, sinWith, cosWith, Library.Numerics.Interval.sq, mid, reach, lipschitz,
  sinI, cosI, Gate.allFinite, Gate.symmetric, elimStep, reduceBlock, initial, transitionWith,
  at7, predict, correction, posterior, accepted, sym, pad, finish, observe,
  noiseOK, advance, navigateWith, navigate, coordinate]

#print axioms compiled.navigate.trapFree
end Demos.Navigation
