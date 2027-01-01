module

public import Library.Numerics.Fourier.Fft.Extended.Program
public import Library.Numerics.Fourier.Fft.RealRound
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Extended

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
