module

public import Library.Numerics.LinearAlgebra.Interval.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the interval linear-algebra family, and the case
lines that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Interval.Cases

open TestSupport.Host Library.Numerics.Interval

/-- `2^-54`, `2^53`, the largest finite float, the smallest subnormal and normal floats, and the
float after 1. -/
def twoM54 : Float := Float.ofBits 0x3C90000000000000
def two53 : Float := 9007199254740992.0
def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF
def minSub : Float := Float.ofBits 1
def minNormal : Float := Float.ofBits 0x0010000000000000
def oneUp : Float := Float.ofBits 0x3FF0000000000001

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
inward, mixed signs, zero and negative-zero weights, zero-width and adjacent ends, signed-zero
ends, subnormal products, the normal-subnormal boundary, large finite values, products and sums
that overflow, nonfinite elements, reversed ends, arrays of different lengths, and arbitrary inputs
of up to 1,000 terms. -/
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
    points [minNormal, minNormal] [0.5, -0.25],
    ([Float.ofBits 0x3CB0000000000000], [minNormal], [minNormal]),
    points [maxF] [1.0],
    points [maxF, -maxF] [0.5, 0.5],
    points [1e308] [10.0],
    points [1.0, 1.0] [maxF, maxF],
    points [-1.0, -1.0] [maxF, maxF],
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
    arbitrary 3 11, arbitrary 17 5, arbitrary 100 41, arbitrary 1000 7]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

/-- The case lines of the module `liblinalginterval`: the result, the three arrays of the host that
stay allocated, and no allocation besides them. -/
def lines : IO Unit := do
  for (w, lo, hi) in cases do
    line "liblinalginterval" "intervalDot" "list:i64,f64,f64" [arrF w, arrF lo, arrF hi]
      s!"{ivOut (intervalDot w.toArray lo.toArray hi.toArray)}|3|3"

end Library.Numerics.LinearAlgebra.Interval.Cases
