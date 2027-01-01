module

public import Library.Numerics.Fourier.Fft.Program

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Partition

/-- Build the bit-reversal permutation from earlier elements of the same array. -/
@[inline] def permutation (n : UInt64) (dst : Array UInt64) : Array UInt64 :=
  let h := n / 2
  LeanExe.loop n dst fun i out =>
    let x := if i == 0 then 0 else out[(i / 2).toNat]! / 2 + i % 2 * h
    out.set! i.toNat x

/-- Read two complex values and write the sum and difference using a shared product. -/
@[inline] def write (cur out : Array Float) (p h : UInt64) (u v : Float) : Array Float :=
  let a := cur[(2 * p).toNat]!
  let b := cur[(2 * p + 1).toNat]!
  let x := cur[(2 * (p + h)).toNat]!
  let y := cur[(2 * (p + h) + 1).toNat]!
  let r := x * u + y * v
  let i := y * u - x * v
  let out := out.set! (2 * p).toNat (a + r)
  let out := out.set! (2 * p + 1).toNat (b + i)
  let out := out.set! (2 * (p + h)).toNat (a - r)
  out.set! (2 * (p + h) + 1).toNat (b - i)

@[inline] def stage (tw : Array (Float × Float)) (n s : UInt64) (cur dst : Array Float) :
    Array Float :=
  let h := (1 : UInt64) <<< s
  let stride := n / (2 * h)
  LeanExe.loop (n / 2) dst fun i out =>
    let j := i &&& (h - 1)
    let t := tw[(j * stride).toNat]!
    write cur out (2 * i - j) h t.1 t.2

def coreWith (inv half : Array UInt64) (xs : Array Float) (n m : UInt64) : Array Float :=
  let tw := LeanExe.build (n / 2) fun t => Library.Numerics.Fourier.twiddleWith inv half n t
  let a := LeanExe.build (2 * n) fun i => xs[(2 * reverse m (i / 2) + i % 2).toNat]!
  let st := LeanExe.loop m (a, LeanExe.build (2 * n) fun _ => 0.0) fun s st =>
    (stage tw n s st.1 st.2, st.1)
  st.1

end Library.Numerics.Fourier.Fft.Partition
