import TestSupport.FftDevice.Gather
import TestSupport.FftDevice.Sequence
import TestSupport.FftSignal
import TestSupport.OrderBook.Words

open FftSignal Library.Numerics.Fourier.Fft TestSupport.OrderBook.Words

private def writeInput (m : Nat) : IO Unit := do
  let n := 2^m
  let x := (input m).1
  unless m ≤ 28 && x.size == 2*n && accepted x do
    throw (IO.userError s!"invalid radix-two input at length {n}")
  let start ← IO.monoNanosNow
  let tw := table m
  let factors := Radix.words (n/2) fun i => tw[i]!
  let params := (Array.range m).map (Radix.settings m)
  let elapsed := (← IO.monoNanosNow) - start
  let indexStart ← IO.monoNanosNow
  let indices := Radix.Gather.indices m
  let indexElapsed := (← IO.monoNanosNow) - indexStart
  let path := s!"build/fft/radix-{n}"
  IO.FS.writeBinFile s!"{path}-input.bin" (wordBytes (x.map Float.toBits))
  IO.FS.writeBinFile s!"{path}-plan.bin" (wordBytes (factors ++ params.flatten))
  IO.FS.writeBinFile s!"{path}-indices.bin" (wordBytes indices)
  let stream ← IO.FS.Handle.mk s!"{path}-stages.bin" .write
  let mut a := copy x m
  stream.write (wordBytes (a.map Float.toBits))
  for j in [0:m] do
    a := LeanExe.build (2*n.toUInt64) (entry tw n.toUInt64 j.toUInt64 a)
    stream.write (wordBytes (a.map Float.toBits))
  stream.flush
  unless a.map Float.toBits == (fft x).map Float.toBits do
    throw (IO.userError s!"stages differ from fft at length {n}")
  IO.println s!"{m}|{n}|{Radix.blocks m}|{Radix.block m}|{elapsed}|{indexElapsed}"

def main : IO Unit := do
  for m in [0:21] do writeInput m
