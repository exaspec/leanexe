module

public import Library.Numerics.LinearAlgebra.Inflated.Affine.Program
public import TestSupport.Modules.LinalgAffine

@[expose] public section

/-! The inputs of the verified compiler's cases of the interval affine map by error inflation, and
the case lines that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Inflated.Affine.Cases

open TestSupport.Host
open Library.Numerics.LinearAlgebra.Interval.Affine.Cases (maxF layer out)

/-- `2^1021 (1 - 2^-20)` and `2^1021`. -/
def accept : Float := Float.ofBits 0x7FBFFFFE00000000
def two1021 : Float := Float.ofBits 0x7FC0000000000000

/-- The cases of the interval affine maps, and rows at the thresholds of acceptance and rejection,
a row whose products cancel at `Sᵢ = 2^1021`, a bias of half the largest finite value on a row of
`Sᵢ = 1`, and a layer of 16 rows and 128 columns. -/
def cases : List (List Float × List Float × List Float × List Float × UInt64 × UInt64) :=
  Library.Numerics.LinearAlgebra.Interval.Affine.Cases.cases ++
  [([accept], [0.0], [-1.0], [1.0], 1, 1), ([two1021], [0.0], [1.0], [1.0], 1, 1),
    ([1.0, 1.0, two1021, -two1021], [0.0, 0.0], [0.5, 0.5], [0.5, 0.5], 2, 2),
    ([1.0], [maxF / 2.0], [1.0], [1.0], 1, 1), layer 16 128 37]

/-- The case lines of the module `liblinalginflatedaffine`: the result, the input arrays and the
two output arrays that stay allocated, and the array of rows besides them. -/
def lines : IO Unit := do
  for (W, b, lo, hi, m, n) in cases do
    line "liblinalginflatedaffine" "intervalAffineInflated" "list:i64,array-u64,array-u64"
      [arrF W, arrF b, arrF lo, arrF hi, u m, u n]
      s!"{out (intervalAffineInflated W.toArray b.toArray lo.toArray hi.toArray m n)}|6|7"

end Library.Numerics.LinearAlgebra.Inflated.Affine.Cases
