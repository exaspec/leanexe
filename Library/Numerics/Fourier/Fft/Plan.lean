module

public import Library.Numerics.Fourier.Fft.Workers

@[expose] public section

namespace Library.Numerics.Fourier.Fft.Partition

/-- The first half holds the permutation.  Each pair in the second half holds
    the two binary64 components of one twiddle factor. -/
def cache (inv half : Array UInt64) (n : UInt64) : Array UInt64 :=
  let p := permutation n (LeanExe.build (2 * n) fun _ => 0)
  LeanExe.loop (n / 2) p fun t out =>
    let w := twiddleWith inv half n t
    let out := out.set! (n + 2 * t).toNat w.1.toBits
    out.set! (n + 2 * t + 1).toNat w.2.toBits

@[inline] def readPhase (p : Array UInt64) (n t : UInt64) : Float × Float :=
  (Float.ofBits p[(n + 2 * t).toNat]!, Float.ofBits p[(n + 2 * t + 1).toNat]!)

@[inline] def cachedStage (p : Array UInt64) (n s : UInt64) (cur dst : Array Float) :
    Array Float :=
  let h := (1 : UInt64) <<< s
  let stride := n / (2 * h)
  LeanExe.loop (n / 2) dst fun i out =>
    let j := i &&& (h - 1)
    let t := readPhase p n (j * stride)
    write cur out (2 * i - j) h t.1 t.2

@[inline] def cachedCopy (p : Array UInt64) (xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build (2 * n) fun i => xs[(2 * p[(i / 2).toNat]! + i % 2).toNat]!

def cachedCore (p : Array UInt64) (xs : Array Float) (n m : UInt64) : Array Float :=
  let a := cachedCopy p xs n
  let st := LeanExe.loop m (a, LeanExe.build (2 * n) fun _ => 0.0) fun s st =>
    (cachedStage p n s st.1 st.2, st.1)
  st.1

end Library.Numerics.Fourier.Fft.Partition
