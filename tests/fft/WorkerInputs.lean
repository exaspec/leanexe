import Library.Numerics.Fourier.Fft.Program
import TestSupport.OrderBook.Words

open TestSupport.OrderBook.Words Library.Numerics.Fourier

def main : IO Unit := do
  for (n, b) in [(64, 1024), (1024, 63), (4096, 16), (16384, 4)] do
    let xs := signal (n*b) 945076
    let ys := Fft.fftBatch (UInt64.ofNat n) xs
    let zs := Fft.ifftBatch (UInt64.ofNat n) xs
    unless xs.size == 2*n*b && ys.size == xs.size && zs.size == xs.size do
      throw (IO.userError s!"rejection at {n} {b}")
    for (key, z) in [("input", xs), ("fftBatch", ys), ("ifftBatch", zs)] do
      IO.FS.writeBinFile s!"build/fft/workers-{n}-{b}-{key}.bin" (wordBytes (z.map Float.toBits))
    IO.println s!"{n}|{b}"
