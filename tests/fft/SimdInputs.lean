import TestSupport.FftSignal
import TestSupport.FftVector.Pair
import TestSupport.FftVector.Prepare
import TestSupport.FftVector.Single
import TestSupport.OrderBook.Words

open FftSignal FftVector Library.Numerics.Fourier Fft TestSupport.OrderBook.Words

def singles (levels : List Nat) (forwardOnly : Bool) : IO Unit := do
  for m in levels do
    if h : m ≤ 26 then
      let n := 2 ^ (m + 1)
      let x := (input (m + 1)).1
      let fx := fft x
      let extra := if forwardOnly then [] else [("ifft", ifft x), ("round", ifft fx)]
      let files := [("data", x), ("fft", fx)] ++ extra
      unless accepted x && accepted fx && files.all (·.2.size == 2 * n) do
        throw (IO.userError s!"invalid input or result at length {n}")
      let start ← IO.monoNanosNow
      let p := Plan.contiguous m h
      let plan := Prepare.payload p
      let last := Prepare.finalTable p
      let elapsed := (← IO.monoNanosNow) - start
      let stop := 64 + 16*n + plan.size
      unless stop == Prepare.stop p && stop + last.size == Prepare.bytes p &&
          stop + last.size ≤ 64 + 30*n do
        throw (IO.userError s!"invalid plan at length {n}")
      for (key, signal) in files do
        IO.FS.writeBinFile s!"build/fft/single-{n}-{key}.bin" (wordBytes (signal.map Float.toBits))
      let packed := fun a => p.rows (parity a m 0) (parity a m 1)
      IO.FS.writeBinFile s!"build/fft/single-{n}-plan.bin" (plan ++ last)
      IO.FS.writeBinFile s!"build/fft/single-{n}-packed.bin" (packed x)
      IO.FS.writeBinFile s!"build/fft/single-{n}-repacked.bin" (packed fx)
      IO.println s!"{m}|{n}|64|{stop}|{Prepare.count p}|{elapsed}"
    else throw (IO.userError s!"unsupported height {m}")

def main (args : List String) : IO Unit := do
  if args == ["--single"] then return ← singles (List.range 16) false
  if args == ["--large"] then return ← singles [17, 19] true
  unless args.isEmpty do throw (IO.userError "expected no arguments, --single, or --large")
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
      let p := Plan.contiguous m h
      let plan := Prepare.payload p
      let elapsed := (← IO.monoNanosNow) - start
      let stop := base + 32*n + plan.size
      unless plan.size == 16*(n/2) + 8*Prepare.count p && stop == Prepare.stop p && stop ≤ 64+44*n do
        throw (IO.userError s!"invalid plan at length {n}")
      for (key, words) in [("data", data), ("fft", expected), ("ifft", inv), ("round", twice)] do
        IO.FS.writeBinFile s!"build/fft/simd-{n}-{key}.bin" (wordBytes words)
      IO.FS.writeBinFile s!"build/fft/simd-{n}-plan.bin" plan
      IO.FS.writeBinFile s!"build/fft/simd-{n}-packed.bin" (p.rows x y)
      IO.println s!"{m}|{n}|{base}|{stop}|{Prepare.count p}|{elapsed}"
    else
      throw (IO.userError s!"length {n} exceeds the verified range")
