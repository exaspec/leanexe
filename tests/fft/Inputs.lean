import TestSupport.FftTiming
import TestSupport.OrderBook.Words

open TestSupport.OrderBook.Words Library.Numerics.Fourier

def main : IO Unit := do
  for (m, timed) in [(6, 1024), (8, 256), (10, 128), (12, 32), (14, 8), (16, 4)] do
    let n := 2 ^ m
    let xs := signal n 945076
    let limit := FftBench.budget n (timed + 1)
    unless m ≤ 28 && xs.size == 2 * n && limit ≤ 65536 * 65535 do
      throw (IO.userError s!"batch exceeds the proved range for length {n}")
    IO.FS.writeBinFile s!"build/fft/input-{n}.bin" (wordBytes (xs.map Float.toBits))
    for (name, f) in [("fft", Fft.fft), ("ifft", Fft.ifft)] do
      let ys := f xs
      unless ys.size == 2 * n do throw (IO.userError s!"{name} rejected length {n}")
      IO.FS.writeBinFile s!"build/fft/{name}-{n}.bin" (wordBytes (ys.map Float.toBits))
      IO.println s!"{name}|{n}|{timed}|{limit}"
