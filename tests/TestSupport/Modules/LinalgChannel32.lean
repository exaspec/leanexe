module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Program
public import TestSupport.Host
public import LeanExe.Source.Syntax
public import LeanExe.PTX.Build

@[expose] public section

/-! The inputs of the cases of the binary32 channel contraction, with the WebAssembly case lines
of the module `liblinalgchannel32` and the PTX case lines of `tests/ptx/Cases.lean`, both from
native Lean. -/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32.Cases

open TestSupport.Host

/-- Values from -10 to 10 in steps of 0.01, rounded to binary32. -/
def f32 (i : Nat) : Float32 := (small i).toFloat32

def pow2 (e : Int) : Float32 := (Float.ofScientific 1 true 0 * (2.0 : Float) ^ (Float.ofInt e)).toFloat32

def inf32 : Float32 := 1.0 / 0.0
def nan32 : Float32 := 0.0 / 0.0

abbrev Input := List Float32 × List Float32 × List Float32 × List Float32 ×
  UInt64 × UInt64 × UInt64 × UInt64

/-- A layer of `m` rows and `n` columns on `s` boxes stored channel first, with intervals of width
at most 2 and every fifth width zero. -/
def layer (m n s seed : Nat) : Input :=
  let W := (List.range (m * n)).map fun k => f32 (seed + 5 * k)
  let b := (List.range m).map fun i => f32 (seed + 5 * i + 1)
  let c := (List.range (n * s)).map fun e => f32 (seed + 7 * e + 2)
  let r := (List.range (n * s)).map fun e =>
    if e % 5 = 4 then 0.0 else (f32 (seed + 7 * e + 3)).abs / 10.0
  (W, b, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r, m.toUInt64, n.toUInt64, s.toUInt64,
    (m * s).toUInt64)

/-- The cases: layers of 1 to 16 channels on up to 16 boxes, no rows, no columns, no boxes, the
sum `1 + 2^-25` that binary32 rounds to 1, the cancellation `2^24 + 1 - 2^24`, subnormal
products, magnitudes at and above `2^50`, nonfinite and reversed elements, a bias above `2^50`,
and a count that is not `m s`. -/
def inputs : List Input :=
  [layer 1 1 1 3, layer 2 2 2 5, layer 4 3 5 11, layer 8 8 4 17, layer 2 1 16 23,
    layer 16 16 2 29, layer 3 4 0 31,
    ([], [], [1.0, 2.0], [1.5, 2.5], 0, 1, 2, 0),
    ([], [1.0, -2.0], [], [], 2, 0, 3, 6),
    ([1.0, 1.0], [0.0], [1.0, pow2 (-25)], [1.0, pow2 (-25)], 1, 2, 1, 1),
    ([1.0, -1.0], [0.0], [1.0, pow2 (-25)], [1.0, pow2 (-25)], 1, 2, 1, 1),
    ([1.0, 1.0, 1.0], [0.0], [pow2 24, 1.0, -(pow2 24)], [pow2 24, 1.0, -(pow2 24)], 1, 3, 1, 1),
    ([pow2 (-140), pow2 (-140), -(pow2 (-130))], [0.0], [pow2 (-9), 3.0 * pow2 (-10), pow2 (-12)],
      [pow2 (-9), 3.0 * pow2 (-10), pow2 (-12)], 1, 3, 1, 1),
    ([pow2 50, -(pow2 50)], [pow2 50], [pow2 50, -(pow2 50)], [pow2 50, pow2 50], 1, 2, 1, 1),
    ([pow2 51, 1.0], [0.0], [1.0, 1.0], [1.0, 1.0], 1, 2, 1, 1),
    ([1.0], [pow2 51], [1.0], [1.0], 1, 1, 1, 1),
    ([nan32, 1.0], [0.0], [1.0, 1.0], [1.0, 1.0], 1, 2, 1, 1),
    ([1.0], [0.0], [1.0, -inf32], [1.0, 1.0], 1, 1, 2, 2),
    ([1.0], [0.0], [1.0, 2.0], [1.0, 1.0], 1, 1, 2, 2),
    ([1.0, 2.0], [0.5], [1.0, 2.0], [1.0, 2.0], 1, 2, 1, 2)]

def words (xs : List UInt64) : String := ",".intercalate (xs.map toString)

def fw (xs : List Float32) : Array UInt64 := (xs.map fun x => x.toBits.toUInt64).toArray

def run (x : Input) : Array UInt64 :=
  let (W, b, lo, hi, m, n, s, t) := x
  chanAffine32 W.toArray b.toArray lo.toArray hi.toArray m n s t

/-- The case lines of the module `liblinalgchannel32`: the result, and the four input arrays and
the output that stay allocated. -/
def lines : IO Unit := do
  for x in inputs do
    let (W, b, lo, hi, m, n, s, t) := x
    line "liblinalgchannel32" "chanAffine32" "array-u64"
      [s!"array-u64:{words (fw W).toList}", s!"array-u64:{words (fw b).toList}",
        s!"array-u64:{words (fw lo).toList}", s!"array-u64:{words (fw hi).toList}",
        u m, u n, u s, u t]
      s!"{arrOut (run x).toList}|5|5"

/-- The PTX case lines, `kernel|blocks|initial output|inputs|expected output`, with each input the
buffer of `LeanExe.Source.Arg.ptxBuffer` and the expected output as 32-bit words. -/
def ptxLines : IO Unit := do
  for (x, k) in inputs.zipIdx do
    let (W, b, lo, hi, m, n, s, t) := x
    let args : List LeanExe.Source.Arg :=
      [.array (fw W), .array (fw b), .array (fw lo), .array (fw hi), .word m, .word n, .word s,
        .word t]
    let blocks := max 1 ((t.toNat + 63) / 64 + k % 2)
    let initial := t :: List.replicate t.toNat 0x7fc000017fc00001
    let out := (t :: (run x).toList).flatMap fun (w : UInt64) => [w &&& 0xffffffff, w >>> 32]
    IO.println (s!"linalgChannel32|{blocks}|u64:{words initial}|" ++
      " ".intercalate (args.map fun a => s!"u64:{words a.ptxBuffer.toList}") ++ s!"|{words out}")

end Library.Numerics.LinearAlgebra.Interval.Channel32.Cases
