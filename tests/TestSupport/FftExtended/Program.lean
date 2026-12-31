module

public import Library.Numerics.Fourier.Fft.Plan

@[expose] public section

namespace Library.Numerics.Fourier.Fft

namespace Extended

def groupWith (inv half : Array UInt64) (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  let m := levels n
  if xs.size.toUInt64 == 2 * n && (1 : UInt64) <<< m == n && massOk xs 0 xs.size.toUInt64 then
    Partition.coreWith inv half xs n m
  else #[]

def grouped (xs : Array Float) : Array Float :=
  groupWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs

def unGroupWith (inv half : Array UInt64) (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  let m := levels n
  if xs.size.toUInt64 == 2 * n && (1 : UInt64) <<< m == n && massOk xs 0 xs.size.toUInt64 then
    let ys := Partition.coreWith inv half (LeanExe.build xs.size.toUInt64 fun i =>
      if i % 2 == 0 then xs[i.toNat]! else -xs[i.toNat]!) n m
    let nf := n.toFloat
    LeanExe.loop ys.size.toUInt64 ys fun i acc =>
      acc.set! i.toNat (if i % 2 == 0 then acc[i.toNat]! / nf else -acc[i.toNat]! / nf)
  else #[]

def unGrouped (xs : Array Float) : Array Float :=
  unGroupWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs

def prepareWith (inv half : Array UInt64) (n : UInt64) : Array UInt64 :=
  if (1 : UInt64) <<< levels n == n && n < 268435456 then
    Partition.cache inv half n
  else #[]

def prepare (n : UInt64) : Array UInt64 :=
  prepareWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi n

def planned (p : Array UInt64) (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  let m := levels n
  if xs.size.toUInt64 == 2 * n && (1 : UInt64) <<< m == n &&
      p.size.toUInt64 == xs.size.toUInt64 && massOk xs 0 xs.size.toUInt64 then
    Partition.cachedCore p xs n m
  else #[]

def unPlanned (p : Array UInt64) (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  let m := levels n
  if xs.size.toUInt64 == 2 * n && (1 : UInt64) <<< m == n &&
      p.size.toUInt64 == xs.size.toUInt64 && massOk xs 0 xs.size.toUInt64 then
    let ys := Partition.cachedCore p (LeanExe.build xs.size.toUInt64 fun i =>
      if i % 2 == 0 then xs[i.toNat]! else -xs[i.toNat]!) n m
    let nf := n.toFloat
    LeanExe.loop ys.size.toUInt64 ys fun i acc =>
      acc.set! i.toNat (if i % 2 == 0 then acc[i.toNat]! / nf else -acc[i.toNat]! / nf)
  else #[]

end Extended

end Library.Numerics.Fourier.Fft
