module

public import TestSupport.FftExtended.Program
public import Library.Numerics.Fourier.Fft.Bluestein
public import Library.Numerics.Fourier.Fft.BatchWorkers
public import Library.Numerics.Fourier.Fft.MixedProgram
public import Library.Numerics.Fourier.Fft.Reflection
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Extended

open Library.Numerics.Float64.Trig (invPi halfPi)

open Bluestein

def fastRun (inv half : Array UInt64) (xs : Array Float) (n N : UInt64) : Array Float :=
  let p := phases inv half n N
  let u := groupWith inv half (premultiply n N xs p)
  if u.size.toUInt64 == 0 then #[]
  else
    let v := unGroupWith inv half p
    let w := groupWith inv half (multiply N u v)
    if w.size.toUInt64 == 0 then #[] else multiply n w p

def fastWith (inv half : Array UInt64) (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  if xs.size.toUInt64 == 2 * n && 0 < n && n ≤ 134217728 && massOk xs 0 xs.size.toUInt64 then
    fastRun inv half xs n (padding n)
  else #[]

def fastTransform (xs : Array Float) : Array Float := fastWith invPi halfPi xs

open Mixed

def fastMixedWith (inv half : Array UInt64) (xs : Array Float) (a b : UInt64) : Array Float :=
  let n := a * b
  if 0 < a && a ≤ 134217728 && b ≤ 134217728 && n ≤ 134217728 &&
      xs.size.toUInt64 == 2 * n && massOk xs 0 xs.size.toUInt64 then
    let ys := Partition.forward inv half b (Rectangle.transpose b a xs)
    if ys.size.toUInt64 == 0 then #[] else combine a b ys (roots inv half n)
  else #[]

def fastMixed (xs : Array Float) (a b : UInt64) : Array Float :=
  fastMixedWith invPi halfPi xs a b

def inverseMixedWith (inv half : Array UInt64) (xs : Array Float) (a b : UInt64) : Array Float :=
  Reflection.normalize (fastMixedWith inv half xs a b)

def inverseMixed (xs : Array Float) (a b : UInt64) : Array Float :=
  inverseMixedWith invPi halfPi xs a b

def fastInverseWith (inv half : Array UInt64) (xs : Array Float) : Array Float :=
  Reflection.normalize (fastWith inv half xs)

def fastInverse (xs : Array Float) : Array Float := fastInverseWith invPi halfPi xs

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
