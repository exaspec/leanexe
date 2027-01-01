module

public import Library.Numerics.Fourier.Fft.Extended.Program
public import Library.Numerics.Fourier.Fft.BatchWorkers
public import Library.Numerics.Fourier.Fft.Rectangle
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Extended

verified_compile axes := [Library.Numerics.Float64.Trig.kernelSin,
  Library.Numerics.Float64.Trig.kernelCos, Library.Numerics.Float64.Trig.remSmall,
  Library.Numerics.Float64.Trig.remMedium, Library.Numerics.Float64.Trig.mul64,
  Library.Numerics.Float64.Trig.clz64, Library.Numerics.Float64.Trig.window,
  Library.Numerics.Float64.Trig.mulTop, Library.Numerics.Float64.Trig.shiftTop,
  Library.Numerics.Float64.Trig.remLarge, Library.Numerics.Float64.Trig.remPio2,
  Library.Numerics.Float64.Trig.sinWith, Library.Numerics.Float64.Trig.cosWith,
  Library.Numerics.Fourier.twiddleWith, levels, reverse, absSum, massOk,
  fftBatchWith, Partition.forward, Partition.inverse, Rectangle.transpose,
  rectangleWith, rowsColsWith, undoRowsWith, rectangle, rowsCols, undoRows]

#print axioms axes.rectangle.trapFree
#print axioms axes.rowsCols.trapFree
#print axioms axes.undoRows.trapFree

end Library.Numerics.Fourier.Fft.Extended
