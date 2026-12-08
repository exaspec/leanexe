module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the interval matrix product by error
inflation, and the case lines that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul.Cases

open TestSupport.Host

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF
def accept : Float := Float.ofBits 0x7FBFFFFE00000000
def two1021 : Float := Float.ofBits 0x7FC0000000000000
def minSub : Float := Float.ofBits 1

/-- A product of an `m × k` matrix with a box of `k × p` matrices: entries between -10 and 10 from
the values of `TestSupport.Host`, each interval of width at most 2, and every third entry of the
matrix zero when `sparse` holds. -/
def prod (m k p seed : Nat) (sparse : Bool := false) :
    List Float × List Float × List Float × UInt64 × UInt64 × UInt64 :=
  let A := (List.range (m * k)).map fun e =>
    if sparse && e % 3 == 0 then 0.0 else small (seed + 5 * e)
  let c := (List.range (k * p)).map fun e => small (seed + 5 * e + 2)
  let r := (List.range (k * p)).map fun e => (small (seed + 5 * e + 3)).abs / 10.0
  (A, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r, m.toUInt64, k.toUInt64, p.toUInt64)

/-- The cases: products of several shapes, a sparse product, a point box, cancelling sums,
subnormal products, entries at the thresholds of acceptance and rejection, no rows, no inner
terms, no columns, nonfinite and reversed elements, sizes that disagree with the dimensions, and
dimensions whose products wrap modulo `2^64`. -/
def cases : List (List Float × List Float × List Float × UInt64 × UInt64 × UInt64) :=
  [prod 1 1 1 3, prod 2 3 4 7, prod 4 4 4 11, prod 8 16 8 17, prod 16 8 3 19,
    prod 8 8 8 23 true,
    ([1.0, 1.0, 1.0], [9007199254740992.0, 1.0, -9007199254740992.0],
      [9007199254740992.0, 1.0, -9007199254740992.0], 1, 3, 1),
    ([1.0, -1.0, 2.0, 0.5], [1.0, 2.0, 3.0, 4.0], [1.0, 2.0, 3.0, 4.0], 2, 2, 2),
    ([minSub, -minSub], [0.5, 0.75], [0.5, 0.75], 1, 2, 1),
    ([accept], [-1.0], [1.0], 1, 1, 1), ([two1021], [1.0], [1.0], 1, 1, 1),
    ([1.0, 1.0], [maxF, maxF], [maxF, maxF], 1, 2, 1),
    ([], [1.0, 2.0], [1.0, 2.0], 0, 1, 2), ([], [], [], 3, 0, 2), ([1.0, 2.0], [], [], 1, 2, 0),
    ([0.0 / 0.0], [1.0], [1.0], 1, 1, 1), ([1.0], [1.0 / 0.0], [1.0 / 0.0], 1, 1, 1),
    ([1.0], [2.0], [1.0], 1, 1, 1), ([1.0, 2.0, 3.0], [1.0, 2.0], [1.0, 2.0], 1, 2, 1),
    ([1.0, 2.0], [1.0], [1.0, 2.0], 1, 2, 1),
    ([], [], [], 9223372036854775808, 0, 2), ([], [], [], 4294967296, 0, 0)]

def out (r : IntervalMat) : String :=
  s!"{r.status} {arrOut (r.lo.toList.map Float.toBits)} {arrOut (r.hi.toList.map Float.toBits)} " ++
    s!"{arrOut (r.mag.toList.map Float.toBits)} {arrOut (r.err.toList.map Float.toBits)}"

/-- The case lines of the module `liblinalginflatedmatmul`: the result, the three input arrays and
the four output arrays that stay allocated, and the array of entries besides them. -/
def lines : IO Unit := do
  for (A, lo, hi, m, k, p) in cases do
    line "liblinalginflatedmatmul" "intervalMatMul"
      "list:i64,array-u64,array-u64,array-u64,array-u64"
      [arrF A, arrF lo, arrF hi, u m, u k, u p]
      s!"{out (intervalMatMul A.toArray lo.toArray hi.toArray m k p)}|7|8"

end Library.Numerics.LinearAlgebra.Inflated.MatMul.Cases
