module

public import TestSupport.FftExtended.Program
public import Library.Numerics.Fourier.Fft.RealRound
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Extended

open Library.Numerics.Float64.Trig (invPi halfPi)

def realWith (inv half : Array UInt64) (xs : Array Float) : Array Float :=
  if xs.size.toUInt64 < 536870912 then Packed.recover inv half (groupWith inv half xs)
  else #[]

def real (xs : Array Float) : Array Float := realWith invPi halfPi xs

def inverseRealWith (inv half : Array UInt64) (z : Array Float) : Array Float :=
  let len := z.size.toUInt64
  if 4 ≤ len && len ≤ 268435458 && len % 2 == 0 && massOk z 0 len then
    unGroupWith inv half (Packed.rejoin inv half z (Packed.length z))
  else #[]

def inverseReal (z : Array Float) : Array Float := inverseRealWith invPi halfPi z

verified_compile packed := [Library.Numerics.Float64.Trig.kernelSin,
  Library.Numerics.Float64.Trig.kernelCos, Library.Numerics.Float64.Trig.remSmall,
  Library.Numerics.Float64.Trig.remMedium, Library.Numerics.Float64.Trig.mul64,
  Library.Numerics.Float64.Trig.clz64, Library.Numerics.Float64.Trig.window,
  Library.Numerics.Float64.Trig.mulTop, Library.Numerics.Float64.Trig.shiftTop,
  Library.Numerics.Float64.Trig.remLarge, Library.Numerics.Float64.Trig.remPio2,
  Library.Numerics.Float64.Trig.sinWith, Library.Numerics.Float64.Trig.cosWith,
  Library.Numerics.Fourier.twiddleWith, levels, reverse, absSum, massOk,
  Partition.coreWith, groupWith, unGroupWith, Packed.even, Packed.odd,
  Packed.recover, Packed.rejoin, realWith, real, inverseRealWith, inverseReal]

#print axioms packed.real.trapFree
#print axioms packed.inverseReal.trapFree

end Library.Numerics.Fourier.Fft.Extended
