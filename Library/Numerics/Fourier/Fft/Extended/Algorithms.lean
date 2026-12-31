module

public import Library.Numerics.Fourier.Fft.Plan

@[expose] public section

namespace Library.Numerics.Fourier.Fft

/-- Evaluate each complex output once and store the two coordinates consecutively. -/
@[inline] def buildPairs (n : UInt64) (f : UInt64 → Float × Float) : Array Float :=
  LeanExe.loop n (LeanExe.build (2 * n) fun _ => 0.0) fun i out =>
    let p := f i
    let out := out.set! (2 * i).toNat p.1
    out.set! (2 * i + 1).toNat p.2

@[inline] def complexProduct (u v : Float × Float) : Float × Float :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- A left-to-right sum of complex pairs.  Each input has its own size and error bounds. -/
@[inline] def accumulate (n : UInt64) (term : UInt64 → Float × Float) : Float × Float :=
  LeanExe.loop n (0.0, 0.0) fun j s =>
    let v := term j
    (s.1 + v.1, s.2 + v.2)

/-- One signed sum with a negative-angle phase in cosine, sine order. -/
@[inline] def rotateAdd (u v t : Float × Float) (minus : Bool) : Float × Float :=
  let r := v.1 * t.1 + v.2 * t.2
  let i := v.2 * t.1 - v.1 * t.2
  if minus then (u.1 - r, u.2 - i) else (u.1 + r, u.2 + i)

namespace Partition

@[inline] def process (step : Array (Float × Float) → UInt64 → UInt64 → Array Float →
      Array Float → Array Float)
    (tw : Array (Float × Float)) (count n m : UInt64) (out : Array Float)
    (load : UInt64 → Array Float → Array Float)
    (store : UInt64 → Array Float → Array Float → Array Float) : Array Float :=
  let st := LeanExe.loop count
    (out, LeanExe.build (2 * n) fun _ => 0.0, LeanExe.build (2 * n) fun _ => 0.0) fun c st =>
    let r := LeanExe.loop m (load c st.2.1, st.2.2) fun s p => (step tw n s p.1 p.2, p.1)
    (store c r.1 st.1, r.1, r.2)
  st.1

@[inline] def batchWith (step : Array (Float × Float) → UInt64 → UInt64 → Array Float →
      Array Float → Array Float)
    (inv half : Array UInt64) (n : UInt64) (xs : Array Float)
    (load : UInt64 → UInt64 → Array Float → Array Float)
    (store : UInt64 → Array Float → Array Float → Array Float) : Array Float :=
  let m := levels n
  let ok := LeanExe.loop (xs.size.toUInt64 / (2 * n)) true fun c ok =>
    ok && massOk xs (2 * n * c) (2 * n)
  if (1 : UInt64) <<< m == n && xs.size.toUInt64 % (2 * n) == 0 && xs.size.toUInt64 != 0 &&
      ok then
    let tw := LeanExe.build (n / 2) fun t => twiddleWith inv half n t
    process step tw (xs.size.toUInt64 / (2 * n)) n m (LeanExe.build xs.size.toUInt64 fun _ => 0.0)
      (fun c => load m (2 * n * c)) (fun c => store (2 * n * c))
  else #[]

def forward (inv half : Array UInt64) (n : UInt64) (xs : Array Float) : Array Float :=
  batchWith stage inv half n xs (fun m => loadBlock xs m n)
    (fun base src => storeBlock src n base)

def inverse (inv half : Array UInt64) (n : UInt64) (xs : Array Float) : Array Float :=
  let nf := n.toFloat
  batchWith stage inv half n xs (fun m => loadConj xs m n)
    (fun base src => storeScaled src n base nf)

end Partition

namespace Rectangle

def transpose (h w : UInt64) (xs : Array Float) : Array Float :=
  LeanExe.build xs.size.toUInt64 fun i =>
    let row := i / 2 % h
    let col := i / 2 / h
    xs[(2 * w * row + (2 * col + i % 2)).toNat]!

def columns (h w : UInt64) (xs : Array Float) := transpose h w (fftBatch w xs)

def both (h w : UInt64) (xs : Array Float) :=
  columns w h (columns h w xs)

def inverseColumns (h w : UInt64) (xs : Array Float) := transpose h w (ifftBatch w xs)

def backward (h w : UInt64) (xs : Array Float) :=
  inverseColumns w h (inverseColumns h w xs)

end Rectangle

namespace Packed

open Library.Numerics.Float64.Trig (invPi halfPi)

def even (ar ai br bi : Float) : Float × Float :=
  ((ar + br) / (2 : UInt64).toFloat, (ai - bi) / (2 : UInt64).toFloat)

def odd (ar ai br bi : Float) : Float × Float :=
  ((ai + bi) / (2 : UInt64).toFloat, (br - ar) / (2 : UInt64).toFloat)

@[inline] def frequency (inv half : Array UInt64) (z : Array Float) (n j : UInt64) : Float × Float :=
  let last := j == n
  let k := if last then 0 else j
  let l := if k == 0 then 0 else n - k
  let ar := z[(2 * k).toNat]!
  let ai := z[(2 * k + 1).toNat]!
  let br := z[(2 * l).toNat]!
  let bi := z[(2 * l + 1).toNat]!
  let u := even ar ai br bi
  let v := odd ar ai br bi
  let t := twiddleWith inv half (2 * n) k
  rotateAdd u v t last

/-- The bins from DC through Nyquist, in order. -/
def recover (inv half : Array UInt64) (z : Array Float) : Array Float :=
  let n := z.size.toUInt64 / 2
  if n == 0 then #[]
  else buildPairs (n + 1) (fun j => frequency inv half z n j)

@[inline] def component (inv half : Array UInt64) (z : Array Float) (n k : UInt64) :
    Float × Float :=
  let l := n - k
  let ar := z[(2*k).toNat]!
  let ai := z[(2*k+1).toNat]!
  let br := z[(2*l).toNat]!
  let bi := z[(2*l+1).toNat]!
  let u := even ar ai br bi
  let v := odd ar ai br bi
  let t := twiddleWith inv half (2*n) k
  rotateAdd u v (t.1, -t.2) true

def rejoin (inv half : Array UInt64) (z : Array Float) (n : UInt64) : Array Float :=
  buildPairs n (fun k => component inv half z n k)

@[inline] def length (z : Array Float) : UInt64 := z.size.toUInt64 / 2 - 1

def restoreWith (inv half : Array UInt64) (z : Array Float) : Array Float :=
  let len := z.size.toUInt64
  if 4 ≤ len && len ≤ 268435458 && len % 2 == 0 && massOk z 0 len then
    ifftWith inv half (rejoin inv half z (length z))
  else #[]

def restore (z : Array Float) : Array Float := restoreWith invPi halfPi z

end Packed

namespace Phase

/-- Reflect the angle into the first half-turn before converting to binary64. -/
def turn (inv half : Array UInt64) (n j : UInt64) : Float × Float :=
  let t := j % n
  let low := decide (2 * t ≤ n)
  let k := if low then t else n - t
  let p := twiddleWith inv half n k
  (p.1, if low then -p.2 else p.2)

end Phase

namespace Reflection

@[inline] def put (xs : Array Float) (i : UInt64) (a b : Float) :=
  let xs := xs.set! (2 * i).toNat a
  xs.set! (2 * i + 1).toNat b

@[inline] def swap (xs : Array Float) (i j : UInt64) (d : Float) :=
  let a := xs[(2 * i).toNat]! / d
  let b := xs[(2 * i + 1).toNat]! / d
  if i == j then put xs i a b else
    let u := xs[(2 * j).toNat]! / d
    let v := xs[(2 * j + 1).toNat]! / d
    put (put xs i u v) j a b

/-- Exchange each pair of reflected bins once and scale both by the length. -/
def normalize (xs : Array Float) :=
  let n := xs.size.toUInt64 / 2
  if n == 0 then xs else
    let d := n.toFloat
    LeanExe.loop (n / 2 + 1) xs fun i out =>
      swap out i (if i == 0 then 0 else n - i) d

end Reflection

namespace Bluestein

/-- The smallest radix-2 length accommodating the positive and negative lags. -/
def padding (n : UInt64) : UInt64 := (1 : UInt64) <<< levels (2 * n - 1)

/-- The first `n` phases multiply the input and output.  The full array is the
conjugate of the convolution kernel. -/
def phases (inv half : Array UInt64) (n N : UInt64) : Array Float :=
  buildPairs N fun i =>
    let j := if i < n then i else N - i
    Phase.turn inv half (2 * n) (j * j)

@[inline] def readPair (xs : Array Float) (i : UInt64) : Float × Float :=
  (xs[(2 * i).toNat]!, xs[(2 * i + 1).toNat]!)

def premultiply (n N : UInt64) (xs p : Array Float) : Array Float :=
  buildPairs N fun i =>
    if i < n then complexProduct (readPair xs i) (readPair p i) else (0.0, 0.0)

/-- The frequency product and the final multiplication use the same conjugation. -/
def multiply (n : UInt64) (xs p : Array Float) : Array Float :=
  buildPairs n fun i =>
    let a := readPair xs i
    complexProduct (a.1, -a.2) (readPair p i)

def run (inv half : Array UInt64) (xs : Array Float) (n N : UInt64) : Array Float :=
  let p := phases inv half n N
  let u := fftWith inv half (premultiply n N xs p)
  if u.size.toUInt64 == 0 then #[]
  else
    let v := ifftWith inv half p
    let w := fftWith inv half (multiply N u v)
    if w.size.toUInt64 == 0 then #[] else multiply n w p

def transform (xs : Array Float) : Array Float :=
  let n := xs.size.toUInt64 / 2
  if xs.size.toUInt64 == 2 * n && 0 < n && n ≤ 134217728 && massOk xs 0 xs.size.toUInt64 then
    run Float64.Trig.invPi Float64.Trig.halfPi xs n (padding n)
  else #[]

def inverse (xs : Array Float) := Reflection.normalize (transform xs)

end Bluestein

end Library.Numerics.Fourier.Fft
