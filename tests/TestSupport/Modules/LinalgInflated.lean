module

public import Library.Numerics.LinearAlgebra.Inflated.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the error-inflated interval dot product, and
the case lines that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Inflated.Cases

open TestSupport.Host Library.Numerics.Interval

/-- `2^-54`, `2^53`, the largest finite float, the smallest subnormal and normal floats, the float
after 1, `2^1020`, `2^1021`, `2^1021 (1 - 2^-20) = 2^1021 - 2^1001` and the float before it, and
`2^1021 - 2^968`, the float before `2^1021`. -/
def twoM54 : Float := Float.ofBits 0x3C90000000000000
def two53 : Float := 9007199254740992.0
def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF
def minSub : Float := Float.ofBits 1
def minNormal : Float := Float.ofBits 0x0010000000000000
def oneUp : Float := Float.ofBits 0x3FF0000000000001
def two1020 : Float := Float.ofBits 0x7FB0000000000000
def two1021 : Float := Float.ofBits 0x7FC0000000000000
def accept : Float := Float.ofBits 0x7FBFFFFE00000000
def belowAccept : Float := Float.ofBits 0x7FBFFFFDFFFFFFFF
def belowLimit : Float := Float.ofBits 0x7FBFFFFFFFFFFFFF

/-- A case of weights and point inputs, `lo = hi`. -/
def points (w z : List Float) : List Float × List Float × List Float := (w, z, z)

/-- `n` weights and intervals from the arbitrary values between -10 and 10 of `TestSupport.Host`,
each interval of width at most 2. -/
def arbitrary (n seed : Nat) : List Float × List Float × List Float :=
  let w := (List.range n).map fun i => small (seed + 3 * i)
  let c := (List.range n).map fun i => small (seed + 3 * i + 1)
  let r := (List.range n).map fun i => (small (seed + 3 * i + 2)).abs / 10.0
  (w, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r)

/-- The cases: the empty input, the sums `1 + 2^-54` and `2^53 + 1 - 2^53` that binary64 rounds
inward, mixed signs, zero and negative-zero weights, zero-width and adjacent ends,
signed-zero ends, subnormal products, the normal-subnormal boundary, magnitudes on both sides of
`2^1021 (1 - 2^-20)` and `2^1021`, large finite values, overflow, nonfinite elements, reversed
ends, arrays of different lengths, and arbitrary inputs of up to 1,000 terms. -/
def cases : List (List Float × List Float × List Float) :=
  [([], [], []),
    points [1.0, 1.0] [1.0, twoM54],
    points [1.0, 1.0, 1.0] [two53, 1.0, -two53],
    ([2.0, -3.0, 0.5], [-1.0, 2.0, -4.0], [1.0, 3.0, 4.0]),
    ([0.0, -0.0, 1.0], [-1e300, -2.0, 1.0], [1e300, 5.0, 1.0]),
    ([1.0], [1.0], [oneUp]),
    ([-1.0], [1.0], [oneUp]),
    ([1.0, -1.0], [-0.0, 0.0], [0.0, -0.0]),
    points [minSub, -minSub] [0.5, 0.75],
    points [minSub, minSub, minSub, minSub] [0.25, 0.25, 0.25, 0.25],
    points [minNormal, minNormal] [0.5, -0.25],
    ([Float.ofBits 0x3CB0000000000000], [minNormal], [minNormal]),
    points [two1020] [1.0],
    points [belowAccept] [1.0],
    ([accept], [-1.0], [1.0]),
    points [belowLimit] [1.0],
    points [two1021] [1.0],
    points [two1020, -two1020] [1.0, 1.0],
    points [maxF] [1.0],
    points [maxF, -maxF] [0.5, 0.5],
    points [1e308] [10.0],
    points [1.0, 1.0] [maxF, maxF],
    ([2.0 ^ 800], [-(2.0 ^ 97)], [2.0 ^ 97]),
    ([1.0, 2.0], [0.0, nan], [1.0, 1.0]),
    ([inf], [1.0], [1.0]),
    ([1.0], [-inf], [0.0]),
    ([nan], [1.0], [2.0]),
    ([1.0, 1.0], [2.0, 1.0], [1.0, 3.0]),
    ([1.0, 1.0], [1.0], [2.0, 2.0]),
    ([1.0], [1.0, 2.0], [2.0]),
    ([1.0], [], []),
    ([], [1.0], [1.0]),
    arbitrary 3 11, arbitrary 17 5, arbitrary 128 23, arbitrary 1000 7]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

/-- The case lines of the module `liblinalginflated`: the result, the three arrays of the host
that stay allocated, and no allocation besides them. -/
def lines : IO Unit := do
  for (w, lo, hi) in cases do
    line "liblinalginflated" "dotEnclosure" "list:i64,f64,f64" [arrF w, arrF lo, arrF hi]
      s!"{ivOut (dotEnclosure w.toArray lo.toArray hi.toArray)}|3|3"

end Library.Numerics.LinearAlgebra.Inflated.Cases
