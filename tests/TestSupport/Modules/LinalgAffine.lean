module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the interval affine maps, and the case lines
that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Interval.Affine.Cases

open TestSupport.Host

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- A layer of `m` rows and `n` columns: weights and a bias between -10 and 10 from the values of
`TestSupport.Host`, and a box of inputs, each interval of width at most 2. -/
def layer (m n seed : Nat) : List Float × List Float × List Float × List Float × UInt64 × UInt64 :=
  let W := (List.range (m * n)).map fun k => small (seed + 5 * k)
  let b := (List.range m).map fun i => small (seed + 5 * i + 1)
  let c := (List.range n).map fun j => small (seed + 5 * j + 2)
  let r := (List.range n).map fun j => (small (seed + 5 * j + 3)).abs / 10.0
  (W, b, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r, m.toUInt64, n.toUInt64)

/-- The cases: layers of 1, 4, and 32 channels and rectangular layers up to 128 rows and 128
columns, a zero-width box, no rows, no columns, a bias that overflows, a product that overflows,
nonfinite and reversed elements, arrays whose lengths disagree with the dimensions, and dimensions
whose product wraps modulo `2^64`. -/
def cases : List (List Float × List Float × List Float × List Float × UInt64 × UInt64) :=
  [layer 1 1 3, layer 4 4 11, layer 32 32 17, layer 128 8 23, layer 8 128 29, layer 3 5 31,
    ([1.0, -1.0, 2.0, 0.5], [0.0, 1.0], [1.0, 2.0], [1.0, 2.0], 2, 2),
    ([], [], [], [], 0, 0), ([], [], [1.0], [2.0], 0, 1), ([], [1.0, -1.0], [], [], 2, 0),
    ([1.0], [maxF], [maxF], [maxF], 1, 1), ([2.0], [0.0], [maxF], [maxF], 1, 1),
    ([1.0, 2.0], [maxF], [1.0, 1.0], [1.0, 1.0], 1, 2),
    ([0.0 / 0.0], [0.0], [1.0], [1.0], 1, 1), ([1.0], [1.0 / 0.0], [1.0], [1.0], 1, 1),
    ([1.0], [0.0], [2.0], [1.0], 1, 1), ([1.0, 2.0, 3.0], [0.0], [1.0, 2.0], [1.0, 2.0], 1, 2),
    ([1.0, 2.0], [0.0, 0.0], [1.0, 2.0], [1.0, 2.0], 1, 2), ([1.0, 2.0], [0.0], [1.0], [1.0, 2.0], 1, 2),
    ([], [], [1.0, 2.0], [1.0, 2.0], 9223372036854775808, 2),
    ([], [], [], [], 4294967296, 0)]

def out (r : IntervalVec) : String :=
  s!"{r.status} {arrOut (r.lo.toList.map Float.toBits)} {arrOut (r.hi.toList.map Float.toBits)}"

/-- Batches of `s` inputs for a layer of `m` rows and `n` columns. -/
def batch (m n s seed : Nat) : List Float × List Float × List Float × List Float × UInt64 × UInt64 × UInt64 :=
  let (W, b, _, _, _, _) := layer m n seed
  let c := (List.range (s * n)).map fun j => small (seed + 7 * j + 4)
  let r := (List.range (s * n)).map fun j => (small (seed + 7 * j + 5)).abs / 10.0
  (W, b, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r, m.toUInt64, n.toUInt64, s.toUInt64)

/-- The batch cases: several sizes, no inputs, one input, a bias that overflows on one input, and
lengths of `lo` that disagree with `s n`. -/
def batches : List (List Float × List Float × List Float × List Float × UInt64 × UInt64 × UInt64) :=
  [batch 1 1 1 3, batch 4 4 3 11, batch 8 32 4 17, batch 32 8 16 23, batch 3 5 0 31,
    ([1.0], [0.0], [], [], 1, 1, 0), ([], [], [1.0, 2.0], [1.0, 2.0], 0, 1, 2),
    ([1.0], [maxF], [1.0, maxF / 2], [1.0, maxF / 2], 1, 1, 2),
    ([1.0, 2.0], [0.0], [1.0, 2.0, 3.0], [1.0, 2.0, 3.0], 1, 2, 2),
    ([1.0], [0.0], [2.0, 1.0], [1.0, 3.0], 1, 1, 2),
    ([], [], [], [], 0, 0, 4294967296)]

/-- The case lines of the module `liblinalgaffine`: the result, the input arrays and the two output
arrays that stay allocated, and the array of rows besides them. -/
def lines : IO Unit := do
  for (W, b, lo, hi, m, n) in cases do
    line "liblinalgaffine" "intervalAffine" "list:i64,array-u64,array-u64"
      [arrF W, arrF b, arrF lo, arrF hi, u m, u n]
      s!"{out (intervalAffine W.toArray b.toArray lo.toArray hi.toArray m n)}|6|7"
    line "liblinalgaffine" "intervalMatVec" "list:i64,array-u64,array-u64"
      [arrF W, arrF lo, arrF hi, u m, u n]
      s!"{out (intervalMatVec W.toArray lo.toArray hi.toArray m n)}|5|6"
  for (W, b, lo, hi, m, n, s) in batches do
    line "liblinalgaffine" "intervalAffineBatch" "list:i64,array-u64,array-u64"
      [arrF W, arrF b, arrF lo, arrF hi, u m, u n, u s]
      s!"{out (intervalAffineBatch W.toArray b.toArray lo.toArray hi.toArray m n s)}|6|7"

end Library.Numerics.LinearAlgebra.Interval.Affine.Cases
