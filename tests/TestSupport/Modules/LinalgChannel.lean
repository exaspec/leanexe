module

public import Library.Numerics.LinearAlgebra.Interval.Channel.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the channel contractions, and the case lines
that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Interval.Channel.Cases

open TestSupport.Host
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- A layer of `m` rows and `n` columns with `s` boxes stored channel first: weights and a bias
between -10 and 10 from the values of `TestSupport.Host`, and boxes whose intervals have width at
most 2. -/
def layer (m n s seed : Nat) :
    List Float × List Float × List Float × List Float × UInt64 × UInt64 × UInt64 :=
  let W := (List.range (m * n)).map fun k => small (seed + 5 * k)
  let b := (List.range m).map fun i => small (seed + 5 * i + 1)
  let c := (List.range (n * s)).map fun e => small (seed + 7 * e + 2)
  let r := (List.range (n * s)).map fun e => (small (seed + 7 * e + 3)).abs / 10.0
  (W, b, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r, m.toUInt64, n.toUInt64, s.toUInt64)

/-- The cases: layers of 1, 2, 4, and 32 channels on up to 16 boxes, rectangular layers, a
zero-width box, no rows, no columns, no boxes, a bias that overflows on one box, a product that
overflows, nonfinite and reversed elements, arrays whose lengths disagree with the dimensions,
and dimensions of `2^32` or whose product wraps modulo `2^64`. -/
def cases : List (List Float × List Float × List Float × List Float × UInt64 × UInt64 × UInt64) :=
  [layer 1 1 1 3, layer 2 2 16 5, layer 4 4 3 11, layer 32 32 2 17, layer 16 2 8 23,
    layer 2 16 8 29, layer 3 5 0 31,
    ([1.0, -1.0, 2.0, 0.5], [0.0, 1.0], [1.0, 2.0, 3.0, 4.0], [1.0, 2.0, 3.0, 4.0], 2, 2, 2),
    ([], [], [], [], 0, 0, 0), ([], [], [1.0, 2.0], [2.0, 3.0], 0, 1, 2),
    ([], [1.0, -1.0], [], [], 2, 0, 3),
    ([1.0], [maxF], [1.0, maxF / 2], [1.0, maxF / 2], 1, 1, 2),
    ([2.0], [0.0], [maxF], [maxF], 1, 1, 1),
    ([1.0, 1.0], [0.0], [maxF, maxF], [maxF, maxF], 1, 2, 1),
    ([0.0 / 0.0], [0.0], [1.0], [1.0], 1, 1, 1), ([1.0], [1.0 / 0.0], [1.0], [1.0], 1, 1, 1),
    ([1.0], [0.0], [2.0, 1.0], [1.0, 3.0], 1, 1, 2),
    ([1.0, 2.0, 3.0], [0.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
    ([1.0, 2.0], [0.0, 0.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
    ([1.0, 2.0], [0.0], [1.0, 2.0, 3.0], [1.0, 2.0, 3.0], 1, 2, 2),
    ([], [], [1.0, 2.0], [1.0, 2.0], 9223372036854775808, 2, 1),
    ([], [], [], [], 0, 0, 4294967296)]

def out (r : IntervalVec) : String :=
  s!"{r.status} {arrOut (r.lo.toList.map Float.toBits)} {arrOut (r.hi.toList.map Float.toBits)}"

/-- The case lines of the module `liblinalgchannel`: the result, the input arrays and the two
output arrays that stay allocated, and the array of outputs besides them. -/
def lines : IO Unit := do
  for (W, b, lo, hi, m, n, s) in cases do
    line "liblinalgchannel" "channelAffine" "list:i64,array-u64,array-u64"
      [arrF W, arrF b, arrF lo, arrF hi, u m, u n, u s]
      s!"{out (channelAffine W.toArray b.toArray lo.toArray hi.toArray m n s)}|6|7"
    line "liblinalgchannel" "channelMatVec" "list:i64,array-u64,array-u64"
      [arrF W, arrF lo, arrF hi, u m, u n, u s]
      s!"{out (channelMatVec W.toArray lo.toArray hi.toArray m n s)}|5|6"

end Library.Numerics.LinearAlgebra.Interval.Channel.Cases
