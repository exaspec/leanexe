module

public import Library.Numerics.Fourier.Fft.Program

@[expose] public section

namespace FftSignal

open Library.Numerics.Fourier Fft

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

end FftSignal
