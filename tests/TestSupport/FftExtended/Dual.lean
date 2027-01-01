module

public import Library.Numerics.Fourier.Fft.Extended.Program
public import Library.Numerics.Fourier.Fft.Bluestein
public import Library.Numerics.Fourier.Fft.BatchWorkers
public import Library.Numerics.Fourier.Fft.MixedProgram
public import Library.Numerics.Fourier.Fft.Reflection
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Extended

open Mixed

verified_compile dual := [Library.Numerics.Float64.Trig.kernelSin,
  Library.Numerics.Float64.Trig.kernelCos, Library.Numerics.Float64.Trig.remSmall,
  Library.Numerics.Float64.Trig.remMedium, Library.Numerics.Float64.Trig.mul64,
  Library.Numerics.Float64.Trig.clz64, Library.Numerics.Float64.Trig.window,
  Library.Numerics.Float64.Trig.mulTop, Library.Numerics.Float64.Trig.shiftTop,
  Library.Numerics.Float64.Trig.remLarge, Library.Numerics.Float64.Trig.remPio2,
  Library.Numerics.Float64.Trig.sinWith, Library.Numerics.Float64.Trig.cosWith,
  Library.Numerics.Fourier.twiddleWith, levels, reverse, absSum, massOk,
  Partition.coreWith, groupWith, unGroupWith, Bluestein.padding, Phase.turn,
  Bluestein.phases, Bluestein.premultiply, Bluestein.multiply, fastRun, fastWith,
  Partition.forward, Rectangle.transpose, roots, combine, fastMixedWith, Reflection.normalize,
  inverseMixedWith, fastInverseWith, fastTransform, fastInverse, fastMixed, inverseMixed]

#print axioms dual.fastTransform.trapFree
#print axioms dual.fastInverse.trapFree
#print axioms dual.fastMixed.trapFree
#print axioms dual.inverseMixed.trapFree

end Library.Numerics.Fourier.Fft.Extended
