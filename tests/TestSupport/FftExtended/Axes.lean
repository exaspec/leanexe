module

public import TestSupport.FftExtended.Program
public import Library.Numerics.Fourier.Fft.BatchWorkers
public import Library.Numerics.Fourier.Fft.Rectangle
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Extended

open Library.Numerics.Float64.Trig (invPi halfPi)

def rectangleWith (inv half : Array UInt64) (xs : Array Float) (a b : UInt64) : Array Float :=
  let h := (1 : UInt64) <<< a
  let w := (1 : UInt64) <<< b
  if a < 29 && b < 29 && xs.size.toUInt64 == 2 * w * h then
    let y := Rectangle.transpose h w (fftBatchWith inv half w xs)
    Rectangle.transpose w h (fftBatchWith inv half h y)
  else #[]

def rectangle (xs : Array Float) (a b : UInt64) := rectangleWith invPi halfPi xs a b

def rowsColsWith (inv half : Array UInt64) (xs : Array Float) (a b : UInt64) : Array Float :=
  let h := (1 : UInt64) <<< a
  let w := (1 : UInt64) <<< b
  if a < 29 && b < 29 && xs.size.toUInt64 == 2 * w * h then
    let y := Rectangle.transpose h w (Partition.forward inv half w xs)
    Rectangle.transpose w h (Partition.forward inv half h y)
  else #[]

def rowsCols (xs : Array Float) (a b : UInt64) := rowsColsWith invPi halfPi xs a b

def undoRowsWith (inv half : Array UInt64) (xs : Array Float) (a b : UInt64) : Array Float :=
  let h := (1 : UInt64) <<< a
  let w := (1 : UInt64) <<< b
  if a < 29 && b < 29 && xs.size.toUInt64 == 2 * w * h then
    let y := Rectangle.transpose h w (Partition.inverse inv half w xs)
    Rectangle.transpose w h (Partition.inverse inv half h y)
  else #[]

def undoRows (xs : Array Float) (a b : UInt64) := undoRowsWith invPi halfPi xs a b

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
