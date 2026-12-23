module

public import Library.Numerics.Filters.Kalman.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section
namespace Library.Numerics.Filters.Kalman
open Library.Numerics.Interval Library.Numerics.Bounds

instance : LeanExe.Pipeline.Flat State (UInt64 × Interval × Interval) :=
  ⟨fun s => (s.status, s.mean, s.variance)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
verified_compile (exports := [start, step, run]) compiled := [absBits, finite,
  nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv, fmin, fmax,
  point, join, add, extreme, mulEnd, mul, divEnd, divCore, div, clamp, start, step, run]

end Library.Numerics.Filters.Kalman
