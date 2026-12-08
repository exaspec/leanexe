module

public import Library.Numerics.Interval.Jets.Program

@[expose] public section

/-!
Linear relaxations of `tanh` on an interval.  A relaxation is a pair of lines with
`aL z + bL ≤ tanh z ≤ aU z + bU` for every `z` of `[l, u]`.  `tanhRelax l u` computes the relaxation
by parallel lines: the slope `α` is the lower end of an interval of `tanh' = 1 - tanh²` on
`[l, u]`, the lower line passes below `tanh` at `l` and the upper line above it at `u`, and since
`tanh z - α z` is nondecreasing on `[l, u]`, both lines hold on the whole interval.  `tanhCheck`
validates proposed coefficients on `[x₀, x_k]` with a partition `x₀ ≤ x₁ ≤ … ≤ x_k`: on each cell
it encloses `tanh'`, and where the enclosure shows `tanh z - a z` monotone it checks the line at the
cell's end where the difference is smallest, and otherwise it encloses the difference on the whole
cell.  Every interval comes from the interval library's outward-rounded arithmetic, `tanhI`, and the
jet family's `tanhVal` and `tanhSlope`.  `tanhRelax` returns status 0 for an accepted relaxation,
1 when an interval operation is rejected, and 3 for invalid ends; `tanhCheck` returns 0 when it
certifies the proposal, 2 when it does not, and 3 for invalid input.
-/

namespace Library.Numerics.Interval.Relaxation

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval.Affine

/-- A linear relaxation `aL z + bL ≤ tanh z ≤ aU z + bU` with a status. -/
structure Relax where
  status : UInt64
  aL : Float
  bL : Float
  aU : Float
  bU : Float
  deriving Inhabited

/-- An interval of `tanh' z = 1 - tanh² z` for `z` in `[a, b]`. -/
def slopeOn (a b : Float) : Interval := tanhSlope (tanhVal ⟨0, a, b⟩)

/-- An interval of `tanh x - α x`. -/
def gapAt (α x : Float) : Interval := sub (tanhVal (point x)) (mul (point α) (point x))

/-- An interval of `tanh z - α z` for `z` in `[a, b]` by the mean value theorem: the value at `a`
plus an interval of the derivative `tanh' - α` on the cell times `[0, b - a]`. -/
def gapMV (α a b : Float) : Interval :=
  add (gapAt α a) (mul (sub (slopeOn a b) (point α)) (sub ⟨0, a, b⟩ (point a)))

/-- The relaxation of slope `s.lo` with the intercepts `L.lo` and `U.hi`, when the three intervals
are accepted. -/
def relaxOf (s L U : Interval) : Relax :=
  if s.status == 0 && L.status == 0 && U.status == 0 then ⟨0, s.lo, L.lo, s.lo, U.hi⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- The relaxation of `tanh` on `[l, u]` by parallel lines of slope `α = (slopeOn l u).lo`: the
lower intercept is the lower end of `gapAt α l` and the upper intercept the upper end of
`gapAt α u`.  Status 3 unless `l` and `u` are finite with `l ≤ u`. -/
def tanhRelax (l u : Float) : Relax :=
  if finite l && finite u && l ≤ u then
    let s := slopeOn l u
    relaxOf s (gapAt s.lo l) (gapAt s.lo u)
  else ⟨3, 0.0, 0.0, 0.0, 0.0⟩

/-- Whether `I` is accepted with `β ≤ I.lo`. -/
def atLeast (β : Float) (I : Interval) : Bool := I.status == 0 && β ≤ I.lo

/-- Whether `I` is accepted with `I.hi ≤ β`. -/
def atMost (β : Float) (I : Interval) : Bool := I.status == 0 && I.hi ≤ β

/-- Whether `α z + β ≤ tanh z` is certified on `[a, b]`: at `a` when `tanh' ≥ α` on the cell, at
`b` when `tanh' ≤ α`, and on the whole cell by `gapMV` otherwise. -/
def lowerOk (α β a b : Float) : Bool :=
  let s := slopeOn a b
  if s.status == 0 && α ≤ s.lo then atLeast β (gapAt α a)
  else if s.status == 0 && s.hi ≤ α then atLeast β (gapAt α b)
  else atLeast β (gapMV α a b)

/-- Whether `tanh z ≤ α z + β` is certified on `[a, b]`: at `b` when `tanh' ≥ α` on the cell, at
`a` when `tanh' ≤ α`, and on the whole cell by `gapMV` otherwise. -/
def upperOk (α β a b : Float) : Bool :=
  let s := slopeOn a b
  if s.status == 0 && α ≤ s.lo then atMost β (gapAt α b)
  else if s.status == 0 && s.hi ≤ α then atMost β (gapAt α a)
  else atMost β (gapMV α a b)

/-- Whether the partition `x` has at least 2 and fewer than `2^29` finite nodes in nondecreasing
order and the four coefficients are finite. -/
def validCheck (x : Array Float) (aL bL aU bU : Float) : Bool :=
  if 2 ≤ x.size.toUInt64 && x.size.toUInt64 < 536870912 then
    finite aL && finite bL && finite aU && finite bU && allFinite x &&
      LeanExe.loop (x.size.toUInt64 - 1) true fun i ok => ok && x[i.toNat]! ≤ x[(i + 1).toNat]!
  else false

/-- Whether both lines are certified on every cell of the partition. -/
def cellsOk (x : Array Float) (aL bL aU bU : Float) : Bool :=
  LeanExe.loop (x.size.toUInt64 - 1) true fun i ok =>
    ok && lowerOk aL bL x[i.toNat]! x[(i + 1).toNat]! && upperOk aU bU x[i.toNat]! x[(i + 1).toNat]!

/-- The check of a proposed relaxation `aL z + bL ≤ tanh z ≤ aU z + bU` on `[x₀, x_k]` with the
partition `x`: 0 when every cell is certified, 2 when a cell is not, and 3 for invalid input. -/
def tanhCheck (x : Array Float) (aL bL aU bU : Float) : UInt64 :=
  if validCheck x aL bL aU bU then
    if cellsOk x aL bL aU bU then 0 else 2
  else 3

end Library.Numerics.Interval.Relaxation
