module

public import Library.Numerics.Fourier.Fft.Accumulation
public import Library.Numerics.Fourier.Fft.Bluestein
public import Library.Numerics.Fourier.Fft.Rectangle

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Mixed

open Bluestein (readPair)

def roots (inv half : Array UInt64) (n : UInt64) : Array Float :=
  buildPairs n fun i => Phase.turn inv half n i

def combine (a b : UInt64) (ys table : Array Float) : Array Float :=
  let n := a * b
  buildPairs n fun k =>
    let j := k % b
    accumulate a fun r => complexProduct (readPair ys (r * b + j)) (readPair table (r * k % n))

/-- A length `a * b` transform with `a` radix-two subtransforms of length `b`.
The batch checks the power of two and each subtransform's input. -/
def mixedWith (inv half : Array UInt64) (xs : Array Float) (a b : UInt64) : Array Float :=
  let n := a * b
  if 0 < a && a ≤ 134217728 && b ≤ 134217728 && n ≤ 134217728 &&
      xs.size.toUInt64 == 2 * n && massOk xs 0 xs.size.toUInt64 then
    let ys := fftBatchWith inv half b (Rectangle.transpose b a xs)
    if ys.size.toUInt64 == 0 then #[] else combine a b ys (roots inv half n)
  else #[]

def transform (xs : Array Float) (a b : UInt64) : Array Float :=
  mixedWith Float64.Trig.invPi Float64.Trig.halfPi xs a b

end Library.Numerics.Fourier.Fft.Mixed
