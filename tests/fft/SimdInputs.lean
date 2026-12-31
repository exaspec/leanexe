import TestSupport.FftVector.Pair
import TestSupport.OrderBook.Words

open Library.Numerics.Fourier Fft TestSupport.OrderBook.Words

def input (m : Nat) : Array Float × Array Float :=
  let n := 2 ^ m
  let x := signal n 945076
  let y := signal n 328002
  if m == 2 then
    (x.map fun z => Float.ofBits (if z < 0 then 0x8000000000000001 else 1),
      y.map fun z => Float.ofBits (if z < 0 then 0x800fffffffffffff else 0x0010000000000000))
  else if m == 3 then
    (x.map fun z => if z < 0 then -1.0e280 else 1.0e280, y.map fun z => z * 1.0e-280)
  else if m ≤ 4 then
    (x.set! 0 (-0.0), y.set! 1 (-0.0))
  else (x, y)

def accepted (x : Array Float) := massOk x 0 x.size.toUInt64

def main : IO Unit := do
  let base := 64
  for m in [0:17] do
    let n := 2 ^ m
    let (x, y) := input m
    let fx := fft x
    let fy := fft y
    let forward := fx ++ fy
    let backward := ifft x ++ ifft y
    let round := ifft fx ++ ifft fy
    unless x.size == 2*n && y.size == 2*n && accepted x && accepted y &&
        accepted fx && accepted fy && forward.size == 4*n && backward.size == 4*n &&
        round.size == 4*n do
      throw (IO.userError s!"invalid pair at length {n}")
    let data := (x ++ y).map Float.toBits
    let expected := forward.map Float.toBits
    let inv := backward.map Float.toBits
    let twice := round.map Float.toBits
    unless (fftBatch n.toUInt64 (x ++ y)).map Float.toBits == expected &&
        (ifftBatch n.toUInt64 (x ++ y)).map Float.toBits == inv &&
        (ifftBatch n.toUInt64 forward).map Float.toBits == twice do
      throw (IO.userError s!"batch result differs at length {n}")
    if h : m ≤ 26 then
      let start ← IO.monoNanosNow
      let p := FftVector.Plan.contiguous m h
      let plan := p.payload
      let elapsed := (← IO.monoNanosNow) - start
      let stop := base + 32*n + plan.size
      unless plan.size == 16*(n/2) + 8*p.count && stop == p.stop.toNat && stop ≤ 64+44*n do
        throw (IO.userError s!"invalid plan at length {n}")
      for (key, words) in [("data", data), ("fft", expected), ("ifft", inv), ("round", twice)] do
        IO.FS.writeBinFile s!"build/fft/simd-{n}-{key}.bin" (wordBytes words)
      IO.FS.writeBinFile s!"build/fft/simd-{n}-plan.bin" plan
      IO.FS.writeBinFile s!"build/fft/simd-{n}-packed.bin" (p.rows x y)
      IO.println s!"{m}|{n}|{base}|{stop}|{p.count}|{elapsed}"
    else
      throw (IO.userError s!"length {n} exceeds the verified range")
