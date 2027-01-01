import TestSupport.FftVector.Pair
import TestSupport.FftVector.Single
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

def singles : IO Unit := do
  for m in [0:16] do
    if h : m ≤ 26 then
      let n := 2 ^ (m + 1)
      let x := (input (m + 1)).1
      let fx := fft x
      let ix := ifft x
      let rx := ifft fx
      unless accepted x && accepted fx && [x,fx,ix,rx].all (·.size == 2 * n) do
        throw (IO.userError s!"invalid input or result at length {n}")
      let start ← IO.monoNanosNow
      let p := FftVector.Plan.contiguous m h
      let plan := p.payload
      let last := FftVector.Single.payload p
      let elapsed := (← IO.monoNanosNow) - start
      let stop := 64 + 16*n + plan.size
      unless stop == p.stop.toNat && stop + last.size == FftVector.Single.bytes p &&
          stop + last.size ≤ 64 + 30*n do
        throw (IO.userError s!"invalid plan at length {n}")
      for (key, signal) in [("data", x), ("fft", fx), ("ifft", ix), ("round", rx)] do
        IO.FS.writeBinFile s!"build/fft/single-{n}-{key}.bin" (wordBytes (signal.map Float.toBits))
      let packed := fun a => p.rows (FftVector.parity a m 0) (FftVector.parity a m 1)
      IO.FS.writeBinFile s!"build/fft/single-{n}-plan.bin" (plan ++ last)
      IO.FS.writeBinFile s!"build/fft/single-{n}-packed.bin" (packed x)
      IO.FS.writeBinFile s!"build/fft/single-{n}-repacked.bin" (packed fx)
      IO.println s!"{m}|{n}|64|{stop}|{p.count}|{elapsed}"
    else throw (IO.userError s!"unsupported height {m}")

def main (args : List String) : IO Unit := do
  if args == ["--single"] then return ← singles
  unless args.isEmpty do throw (IO.userError "expected no arguments or --single")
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
