module

public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the midpoint-radius product of interval
matrices, and the case lines that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad.Cases

open TestSupport.Host

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF
def two1021 : Float := Float.ofBits 0x7FC0000000000000
def two1022 : Float := Float.ofBits 0x7FD0000000000000
def minSub : Float := Float.ofBits 1

/-- Intervals of centers between -10 and 10 from the values of `TestSupport.Host` and radii of at
most a tenth of the centers' range, `point` of them of radius 0. -/
def box (n seed : Nat) (point : Bool := false) : List Float × List Float :=
  let c := (List.range n).map fun e => small (seed + 5 * e)
  let r := (List.range n).map fun e => if point then 0.0 else (small (seed + 5 * e + 3)).abs / 10.0
  (List.zipWith (· - ·) c r, List.zipWith (· + ·) c r)

/-- A product of an interval matrix of `m × k` with one of `k × p`. -/
def prod (m k p seed : Nat) (pointA pointB : Bool := false) :
    List Float × List Float × List Float × List Float × UInt64 × UInt64 × UInt64 :=
  let a := box (m * k) seed pointA
  let b := box (k * p) (seed + 1) pointB
  (a.1, a.2, b.1, b.2, m.toUInt64, k.toUInt64, p.toUInt64)

/-- The cases: products of several shapes, point and interval operands, intervals that contain 0,
cancelling sums, subnormal products, magnitudes at the thresholds of acceptance and rejection, an
interval from minus to plus the largest finite value, no rows, no inner terms, no columns, nonfinite
and reversed elements, sizes that disagree with the dimensions, and dimensions whose products wrap
modulo `2^64`. -/
def cases : List (List Float × List Float × List Float × List Float × UInt64 × UInt64 × UInt64) :=
  [prod 1 1 1 3, prod 2 3 4 7, prod 4 4 4 11, prod 8 16 8 17, prod 16 8 3 19,
    prod 4 6 5 23 true, prod 5 6 4 29 false true,
    ([-1.0, 2.0], [1.0, 3.0], [-2.0, -1.0], [2.0, 1.0], 1, 2, 1),
    ([1.0, 1.0, 1.0], [1.0, 1.0, 1.0], [9007199254740992.0, 1.0, -9007199254740992.0],
      [9007199254740992.0, 1.0, -9007199254740992.0], 1, 3, 1),
    ([minSub, -minSub], [minSub, -minSub], [0.5, 0.75], [0.5, 0.75], 1, 2, 1),
    ([two1022], [two1022], [0.25], [0.25], 1, 1, 1), ([two1021], [two1021], [1.0], [1.0], 1, 1, 1),
    ([-maxF], [maxF], [1.0], [1.0], 1, 1, 1), ([maxF], [maxF], [0.0], [0.0], 1, 1, 1),
    ([], [], [1.0, 2.0], [1.0, 2.0], 0, 1, 2), ([], [], [], [], 3, 0, 2),
    ([1.0, 2.0], [1.0, 2.0], [], [], 1, 2, 0),
    ([0.0 / 0.0], [1.0], [1.0], [1.0], 1, 1, 1), ([1.0], [1.0], [1.0 / 0.0], [1.0 / 0.0], 1, 1, 1),
    ([1.0], [1.0], [2.0], [1.0], 1, 1, 1), ([2.0], [1.0], [1.0], [1.0], 1, 1, 1),
    ([1.0, 2.0, 3.0], [1.0, 2.0, 3.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
    ([1.0, 2.0], [1.0, 2.0], [1.0], [1.0, 2.0], 1, 2, 1),
    ([], [], [], [], 9223372036854775808, 0, 2), ([], [], [], [], 4294967296, 0, 0)]

def out (r : MRMat) : String :=
  s!"{r.status} {arrOut (r.lo.toList.map Float.toBits)} {arrOut (r.hi.toList.map Float.toBits)} " ++
    s!"{arrOut (r.mid.toList.map Float.toBits)} {arrOut (r.rad.toList.map Float.toBits)}"

/-- The case lines of the module `liblinalginflatedmidrad`: the result, the four input arrays and
the four output arrays that stay allocated, and the arrays of midpoints, radii, and entries besides
them. -/
def lines : IO Unit := do
  for (Alo, Ahi, Blo, Bhi, m, k, p) in cases do
    line "liblinalginflatedmidrad" "midRadMul"
      "list:i64,array-u64,array-u64,array-u64,array-u64"
      [arrF Alo, arrF Ahi, arrF Blo, arrF Bhi, u m, u k, u p]
      s!"{out (midRadMul Alo.toArray Ahi.toArray Blo.toArray Bhi.toArray m k p)}|8|13"

end Library.Numerics.LinearAlgebra.Inflated.MidRad.Cases
