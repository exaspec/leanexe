import Library.Numerics.Fourier.Fft.GeneralRound
import Library.Numerics.Fourier.Fft.RealRound
import Library.Numerics.Fourier.Fft.RoundAxes
import TestSupport.FftExtended.Program
import TestSupport.FftTiming
import TestSupport.OrderBook.Words

open TestSupport.OrderBook.Words Library.Numerics.Fourier Library.Numerics.Fourier.Fft
open Library.Numerics.Float64.Trig (invPi halfPi)

private def save (key : String) (expected : Nat) (xs : Array Float) : IO Unit := do
  unless xs.size == expected do throw (IO.userError s!"wrong shape for {key}")
  IO.FS.writeBinFile s!"build/fft/extended/{key}.bin" (wordBytes (xs.map Float.toBits))

private def oneDimensional (m : Nat) : IO Unit := do
  let n := 2 ^ m
  let p := Extended.prepare (UInt64.ofNat n)
  unless 1 ≤ m && m < 28 && p.size == 2*n do throw (IO.userError s!"bad plan at {n}")
  IO.FS.writeBinFile s!"build/fft/extended/plan-{n}.bin" (wordBytes p)
  let xs := signal (n/2) 945076
  let full := Array.ofFn (n := 2*n) fun i =>
    if i.val % 2 == 0 then xs[i.val/2]! else 0.0
  let z := Packed.recover invPi halfPi (fft xs)
  unless z.size == n + 2 && z[1]! == 0 && z[n+1]! == 0 do
    throw (IO.userError s!"wrong half-spectrum endpoints at {n}")
  let bins := Array.ofFn (n := 2*n) fun i =>
    let k := i.val/2
    if k ≤ n/2 then z[i.val]!
    else if i.val % 2 == 0 then z[2*(n-k)]!
    else -z[2*(n-k)+1]!
  save s!"real-{n}" n xs
  save s!"padded-{n}" (2*n) full
  save s!"half-{n}" (n+2) z
  save s!"spectrum-{n}" (2*n) (fft full)
  save s!"reflected-{n}" (2*n) bins
  save s!"samples-{n}" n (Packed.restore z)
  save s!"complex-{n}" (2*n) (ifft bins)
  IO.println s!"plans|{m}|0"

private def axes (a b : Nat) : IO Unit := do
  let n := 2^(a+b)
  let x := signal n 945076
  let h := UInt64.ofNat (2^a)
  let w := UInt64.ofNat (2^b)
  let y := Rectangle.both h w x
  save s!"matrix-{a}-{b}" (2*n) x
  save s!"forward-{a}-{b}" (2*n) y
  save s!"backward-{a}-{b}" (2*n) (Rectangle.backward h w y)
  IO.println s!"rectangle|{a}|{b}"

private def general (a b : Nat) : IO Unit := do
  let n := a*b
  let xs := signal n 945076
  let y := Bluestein.transform xs
  let w := Mixed.transform xs (UInt64.ofNat a) (UInt64.ofNat b)
  for (kind, words) in [("data", xs), ("fastTransform", y), ("fastMixed", w),
      ("fastInverse", Reflection.normalize y), ("inverseMixed", Reflection.normalize w)] do
    save s!"{kind}-{a}-{b}" (2*n) words
  IO.println s!"general|{a}|{b}"

def main : IO Unit := do
  for m in [6, 8, 10, 12, 14, 16] do oneDimensional m
  for (a, b) in [(0, 0), (1, 1), (0, 5), (5, 0), (3, 5), (5, 3), (4, 4), (6, 6),
                 (4, 8), (8, 4), (1, 11), (11, 1), (7, 7), (8, 8)] do axes a b
  for (a, b) in [(1, 1), (3, 8), (3, 1024), (5, 512), (7, 512), (15, 256), (31, 128),
                 (63, 64), (127, 32), (255, 16), (257, 1), (1009, 1), (4093, 1)] do general a b
