module

public import Library.Numerics.Fourier.Program
public import Library.Numerics.Bounds.Program
public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build

@[expose] public section

/-! A program of the verified compiler: the iterative radix-2 fast Fourier transform of a binary64
signal.  A signal of `n` complex values is an array of `2 n` floats, the real and imaginary parts
interleaved, as in `Library.Numerics.Fourier.dft`.  For `n = 2 ^ m` with `m ≥ 0` the program copies
the signal in bit-reversed order of the complex positions and runs `m` stages, each of which reads
one buffer and writes every float of the other, following `Exact.stage` of
`Library.Numerics.Fourier.Fft.Exact` in binary64: stage `s` combines positions `q` and `q + 2 ^ s`
for `q` with bit `s` clear, with the factor `cos θ - i sin θ` of the table entry
`t = (q mod 2 ^ s) n / 2 ^ (s + 1)`, `θ = 2 π t / n`.  The table holds `twiddleWith`'s pairs for
`t < n / 2`.  An array of odd length, of length 0, or of `2 n` floats with `n` not a power of two
gives the empty array, and so does an array that `massOk` rejects: one with a NaN or an infinity,
or one whose rounded sum of magnitudes exceeds `2 ^ 1000 - 2 ^ 980`.  Both tests come before any
allocation.  `ifft` computes the inverse transform as the conjugate of the transform of the
conjugate signal, divided by `n`; `fftBatch` and `ifftBatch` apply the tests to each of several
signals of `n` values and then transform each signal with one table and two shared buffers.  The
functions take `Trig`'s tables as parameters, and the exports `fft`, `ifft`, `fftBatch`, and
`ifftBatch` pass them.  The table is an array of pairs, which has no representation as a parameter,
so `entry`, `stageInto`, and the loads and stores of the batches are inline helpers that the
compiler unfolds into the functions that use them. -/

namespace Library.Numerics.Fourier.Fft

/-- The number of `b < 64` with `2 ^ b < n`, which is `m` for `n = 2 ^ m`. -/
def levels (n : UInt64) : UInt64 :=
  LeanExe.loop 64 0 fun b acc => if (1 : UInt64) <<< b < n then acc + 1 else acc

/-- The low `m` bits of `q` in reverse order. -/
def reverse (m q : UInt64) : UInt64 :=
  LeanExe.loop m 0 fun b r => 2 * r + (q >>> b) % 2

/-- Float `i` after stage `s` of a transform of `n` values, from the buffer `cur` before it: for
position `q = i / 2` with bit `s` clear, part `i mod 2` of `u + w v`, and with bit `s` set, of
`u - w v`, where `u` and `v` are positions `p` and `p + 2 ^ s` of the butterfly and `w` is the
factor `cos θ - i sin θ` of the table `tw`. -/
@[inline] def entry (tw : Array (Float × Float)) (n s : UInt64) (cur : Array Float) (i : UInt64) :
    Float :=
  let h := (1 : UInt64) <<< s
  let q := i / 2
  let lower := q / h % 2 == 0
  let p := if lower then q else q - h
  let t := tw[(q % h * (n / (2 * h))).toNat]!
  let vr := cur[(2 * (p + h)).toNat]!
  let vi := cur[(2 * (p + h) + 1).toNat]!
  if i % 2 == 0 then
    let a := cur[(2 * p).toNat]!
    let y := vr * t.1 + vi * t.2
    if lower then a + y else a - y
  else
    let a := cur[(2 * p + 1).toNat]!
    let y := vi * t.1 - vr * t.2
    if lower then a + y else a - y

/-- Stage `s`: every float of `dst`, of which there are `2 n`, from `cur`. -/
@[inline] def stageInto (tw : Array (Float × Float)) (n s : UInt64) (cur dst : Array Float) :
    Array Float :=
  LeanExe.loop (2 * n) dst fun i out => out.set! i.toNat (entry tw n s cur i)

/-- `Σ |xs[start + i]|` for `i < len`, rounded from left to right. -/
def absSum (xs : Array Float) (start len : UInt64) : Float :=
  LeanExe.loop len 0.0 fun i s => s + Float.abs xs[(start + i).toNat]!

/-- `2 ^ 1000 - 2 ^ 980`, the largest rounded mass that `massOk` accepts. -/
def massLimit : Float := Float.ofBits 0x7E6FFFFE00000000

/-- The floats `start` to `start + len - 1` of `xs`, in one pass: their rounded sum of magnitudes is
finite, which fails for a NaN or an infinity among them, and at most `massLimit`. -/
def massOk (xs : Array Float) (start len : UInt64) : Bool :=
  let s := absSum xs start len
  Library.Numerics.Bounds.finite s && s ≤ massLimit

/-- The transform of the `n = 2 ^ m` values of `xs` without the tests of `fftWith`: the table, the
bit-reversed copy, and the `m` stages. -/
def coreWith (inv half : Array UInt64) (xs : Array Float) (n m : UInt64) : Array Float :=
  let tw : Array (Float × Float) :=
    LeanExe.build (n / 2) fun t => Library.Numerics.Fourier.twiddleWith inv half n t
  let a := LeanExe.build (2 * n) fun i => xs[(2 * reverse m (i / 2) + i % 2).toNat]!
  let st := LeanExe.loop m (a, LeanExe.build (2 * n) fun _ => 0.0) fun s st =>
    (stageInto tw n s st.1 st.2, st.1)
  st.1

/-- The transform of `xs` with the tables `inv` and `half` of `Trig`, for an array of `2 n` floats,
`n = 2 ^ m`, that `massOk` accepts; the empty array otherwise. -/
def fftWith (inv half : Array UInt64) (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  let m := levels n
  if xs.size.toUInt64 == 2 * n && (1 : UInt64) <<< m == n && massOk xs 0 xs.size.toUInt64 then
    coreWith inv half xs n m
  else #[]

def fft (xs : Array Float) : Array Float :=
  fftWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs

/-- The inverse transform `x_j = (1 / n) Σ_k X_k e ^ (2 π i j k / n)` of `xs` with the tables
`inv` and `half` of `Trig`: the transform of the conjugate signal, whose result is conjugated and
divided by `n` in place.  It applies the tests of `fftWith` before it builds the conjugate signal. -/
def ifftWith (inv half : Array UInt64) (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  let m := levels n
  if xs.size.toUInt64 == 2 * n && (1 : UInt64) <<< m == n && massOk xs 0 xs.size.toUInt64 then
    let ys := coreWith inv half (LeanExe.build xs.size.toUInt64 fun i =>
      if i % 2 == 0 then xs[i.toNat]! else -xs[i.toNat]!) n m
    let nf := n.toFloat
    LeanExe.loop ys.size.toUInt64 ys fun i acc =>
      acc.set! i.toNat (if i % 2 == 0 then acc[i.toNat]! / nf else -acc[i.toNat]! / nf)
  else #[]

def ifft (xs : Array Float) : Array Float :=
  ifftWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs

/-- The `2 n` floats of the signal at float `base` of `xs`, in bit-reversed order of the complex
positions, written into `dst`. -/
@[inline] def loadBlock (xs : Array Float) (m n base : UInt64) (dst : Array Float) : Array Float :=
  LeanExe.loop (2 * n) dst fun i out =>
    out.set! i.toNat xs[(base + (2 * reverse m (i / 2) + i % 2)).toNat]!

/-- The `2 n` floats of `src` written into `out` from float `base` on. -/
@[inline] def storeBlock (src : Array Float) (n base : UInt64) (out : Array Float) : Array Float :=
  LeanExe.loop (2 * n) out fun i o => o.set! (base + i).toNat src[i.toNat]!

/-- The transforms of the consecutive signals of `n` complex values in `xs`, signal `c` in floats
`2 n c` to `2 n (c + 1) - 1`, with one table and two buffers for all of them.  It accepts
`n = 2 ^ m`, a length that is a positive multiple of `2 n`, and signals that `massOk` accepts, which
one pass over the array tests, and gives the empty array, before any other allocation, otherwise. -/
def fftBatchWith (inv half : Array UInt64) (n : UInt64) (xs : Array Float) : Array Float :=
  let m := levels n
  let ok := LeanExe.loop (xs.size.toUInt64 / (2 * n)) true fun c ok =>
    ok && massOk xs (2 * n * c) (2 * n)
  if (1 : UInt64) <<< m == n && xs.size.toUInt64 % (2 * n) == 0 && xs.size.toUInt64 != 0 &&
      ok then
    let tw : Array (Float × Float) :=
      LeanExe.build (n / 2) fun t => Library.Numerics.Fourier.twiddleWith inv half n t
    let st := LeanExe.loop (xs.size.toUInt64 / (2 * n))
      (LeanExe.build xs.size.toUInt64 fun _ => 0.0, LeanExe.build (2 * n) fun _ => 0.0,
        LeanExe.build (2 * n) fun _ => 0.0) fun c st =>
      let r := LeanExe.loop m (loadBlock xs m n (2 * n * c) st.2.1, st.2.2) fun s p =>
        (stageInto tw n s p.1 p.2, p.1)
      (storeBlock r.1 n (2 * n * c) st.1, r.1, r.2)
    st.1
  else #[]

def fftBatch (n : UInt64) (xs : Array Float) : Array Float :=
  fftBatchWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi n xs

/-- The bit-reversed copy of the conjugate of the signal at float `base`, written into `dst`. -/
@[inline] def loadConj (xs : Array Float) (m n base : UInt64) (dst : Array Float) : Array Float :=
  LeanExe.loop (2 * n) dst fun i out =>
    out.set! i.toNat (if i % 2 == 0 then xs[(base + (2 * reverse m (i / 2) + i % 2)).toNat]!
      else -xs[(base + (2 * reverse m (i / 2) + i % 2)).toNat]!)

/-- The `2 n` floats of `src` divided by `nf`, the odd ones negated, written into `out` from float
`base` on. -/
@[inline] def storeScaled (src : Array Float) (n base : UInt64) (nf : Float) (out : Array Float) :
    Array Float :=
  LeanExe.loop (2 * n) out fun i o =>
    o.set! (base + i).toNat (if i % 2 == 0 then src[i.toNat]! / nf else -src[i.toNat]! / nf)

/-- The inverse transforms of the consecutive signals of `n` complex values in `xs`, in the layout
and with the tests of `fftBatchWith`: for each signal, the transform of its conjugate on the shared
buffers, conjugated and divided by `n` as in `ifftWith`. -/
def ifftBatchWith (inv half : Array UInt64) (n : UInt64) (xs : Array Float) : Array Float :=
  let m := levels n
  let ok := LeanExe.loop (xs.size.toUInt64 / (2 * n)) true fun c ok =>
    ok && massOk xs (2 * n * c) (2 * n)
  if (1 : UInt64) <<< m == n && xs.size.toUInt64 % (2 * n) == 0 && xs.size.toUInt64 != 0 &&
      ok then
    let tw : Array (Float × Float) :=
      LeanExe.build (n / 2) fun t => Library.Numerics.Fourier.twiddleWith inv half n t
    let nf := n.toFloat
    let st := LeanExe.loop (xs.size.toUInt64 / (2 * n))
      (LeanExe.build xs.size.toUInt64 fun _ => 0.0, LeanExe.build (2 * n) fun _ => 0.0,
        LeanExe.build (2 * n) fun _ => 0.0) fun c st =>
      let r := LeanExe.loop m (loadConj xs m n (2 * n * c) st.2.1, st.2.2) fun s p =>
        (stageInto tw n s p.1 p.2, p.1)
      (storeScaled r.1 n (2 * n * c) nf st.1, r.1, r.2)
    st.1
  else #[]

def ifftBatch (n : UInt64) (xs : Array Float) : Array Float :=
  ifftBatchWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi n xs

end Library.Numerics.Fourier.Fft
