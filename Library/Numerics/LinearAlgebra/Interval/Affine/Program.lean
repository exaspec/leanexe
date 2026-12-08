module

public import Library.Numerics.LinearAlgebra.Interval.Program
public import LeanExe.Dialect.Build

@[expose] public section

/-!
Interval affine maps `y = W z + b` over a box of inputs, row by row with the loop of the interval
dot product.  The weight matrix `W` of `m` rows and `n` columns is stored by rows, entry `(i, j)`
at `W[i * n + j]`; the bias `b` has `m` elements and the ends `lo` and `hi` of the input box `n`.
The result holds a status with the arrays of the lower and the upper ends of the `m` outputs:
status 0 when every row is accepted, 1 when a row is rejected, and 3 for invalid input, with
empty arrays for statuses 1 and 3.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Affine

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval

/-- A vector of intervals: a status with the arrays of the lower and the upper ends. -/
structure IntervalVec where
  status : UInt64
  lo : Array Float
  hi : Array Float
  deriving Inhabited

/-- The interval of `Σⱼ W[off + j] zⱼ` for `zⱼ` in `[lo[zoff + j], hi[zoff + j]]` and `j < n`: the
loop of `intervalDot` on the `n` weights from `off` and the `n` intervals from `zoff`. -/
def rowDot (W lo hi : Array Float) (off zoff n : UInt64) : Interval :=
  LeanExe.loop n (⟨0, 0.0, 0.0⟩ : Interval) fun j s =>
    add s (dotTerm W[(off + j).toNat]! lo[(zoff + j).toNat]! hi[(zoff + j).toNat]!)

/-- Whether every element of `xs` is finite. -/
def allFinite (xs : Array Float) : Bool :=
  LeanExe.loop xs.size.toUInt64 true fun i ok => ok && finite xs[i.toNat]!

/-- Whether `lo` and `hi` have `n` elements, every element is finite, and `lo[j] ≤ hi[j]`. -/
def validBox (lo hi : Array Float) (n : UInt64) : Bool :=
  if lo.size.toUInt64 == n && hi.size.toUInt64 == n then
    LeanExe.loop n true fun j ok =>
      ok && (finite lo[j.toNat]! && finite hi[j.toNat]! && lo[j.toNat]! ≤ hi[j.toNat]!)
  else false

/-- Whether `m` and `n` are below `2^32`, `W` has `m n` elements, every element of `W` is finite,
and `lo` and `hi` form a valid box of `n` intervals. -/
def validMatVec (W lo hi : Array Float) (m n : UInt64) : Bool :=
  if m < 4294967296 && n < 4294967296 && W.size.toUInt64 == m * n then
    allFinite W && validBox lo hi n
  else false

/-- `validMatVec` with a bias `b` of `m` finite elements. -/
def validAffine (W b lo hi : Array Float) (m n : UInt64) : Bool :=
  if b.size.toUInt64 == m then validMatVec W lo hi m n && allFinite b else false

/-- The vector of the `m` row intervals `rows`: status 0 with their ends when every row is
accepted, and status 1 with empty arrays otherwise. -/
def collect (rows : Array Interval) (m : UInt64) : IntervalVec :=
  if LeanExe.loop m true fun i ok => ok && rows[i.toNat]!.status == 0 then
    ⟨0, LeanExe.build m fun i => rows[i.toNat]!.lo, LeanExe.build m fun i => rows[i.toNat]!.hi⟩
  else ⟨1, #[], #[]⟩

/-- Intervals of the coordinates of `W z` for every `z` in the box `[lo, hi]`, or status 3 for
invalid input. -/
def intervalMatVec (W lo hi : Array Float) (m n : UInt64) : IntervalVec :=
  if validMatVec W lo hi m n then
    collect (LeanExe.build m fun i => rowDot W lo hi (i * n) 0 n) m
  else ⟨3, #[], #[]⟩

/-- Intervals of the coordinates of `W z + b` for every `z` in the box `[lo, hi]`: each row's
interval of `W z` with `b[i]` added outward, or status 3 for invalid input. -/
def intervalAffine (W b lo hi : Array Float) (m n : UInt64) : IntervalVec :=
  if validAffine W b lo hi m n then
    collect (LeanExe.build m fun i => add (rowDot W lo hi (i * n) 0 n) (point b[i.toNat]!)) m
  else ⟨3, #[], #[]⟩

/-- Whether `m`, `n`, and the number `s` of inputs are below `2^32`, `W` has `m n` finite elements,
`b` has `m`, and `lo` and `hi` have `s n` finite elements with `lo[k] ≤ hi[k]`. -/
def validBatch (W b lo hi : Array Float) (m n s : UInt64) : Bool :=
  if m < 4294967296 && n < 4294967296 && s < 4294967296 && W.size.toUInt64 == m * n &&
      b.size.toUInt64 == m then
    allFinite W && allFinite b && validBox lo hi (s * n)
  else false

/-- Intervals of `W zₖ + b` for `s` inputs `zₖ` in the boxes `[lo, hi]` stored one after another,
`n` intervals each: output `k m + i` encloses coordinate `i` of input `k`, or status 3 for invalid
input. -/
def intervalAffineBatch (W b lo hi : Array Float) (m n s : UInt64) : IntervalVec :=
  if validBatch W b lo hi m n s then
    collect (LeanExe.build (s * m) fun e =>
      add (rowDot W lo hi (e % m * n) (e / m * n) n) (point b[(e % m).toNat]!)) (s * m)
  else ⟨3, #[], #[]⟩

end Library.Numerics.LinearAlgebra.Interval.Affine
