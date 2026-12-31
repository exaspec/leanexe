module

public import Library.Numerics.Fourier.Fft.MixedProgram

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

end Extended

end Library.Numerics.Fourier.Fft
