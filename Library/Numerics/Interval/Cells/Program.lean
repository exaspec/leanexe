module

public import Library.Numerics.Interval.Program
public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build

@[expose] public section

/-!
Enclosures of a real function over a mesh of cells from node values and slope bounds.  The nodes
`x[0] ≤ … ≤ x[n]` bound the cells `[x[i], x[i+1]]`; `[lo[i], hi[i]]` encloses the function's value
at `x[i]`, and `m[i] ≥ 0` bounds the change `|f t - f x[i]| ≤ m[i] (t - x[i])` on cell `i`.  A
result's status is 0 for an accepted enclosure, 1 for invalid input, 2 for a query outside the
mesh, and 3 when an outward-rounded step overflows.  `spread` bounds from above the largest width
of the cells' exact enclosures, `max_i (hi[i] - lo[i] + 2 m[i] (x[i+1] - x[i]))`, the robustness
bound (Hsiang, George, and Anandkumar, arXiv:2611.09038v1, Appendix F).
-/

namespace Library.Numerics.Interval.Cells

open Library.Numerics.Bounds Library.Numerics.Interval

/-- An interval with a status: 0 accepted, 1 invalid input, 2 invalid query, 3 overflow. -/
structure Enclosure where
  status : UInt64
  lo : Float
  hi : Float
  deriving Inhabited

/-- The intervals of the cells, `[lo[i], hi[i]]` for cell `i`, with a status as for `Enclosure`. -/
structure CellEnclosures where
  status : UInt64
  lo : Array Float
  hi : Array Float
  deriving Inhabited

/-- The data of cell `i` are finite, its right node lies at or above its left node, its value
interval is ordered, and its slope bound is at least 0. -/
def cellOk (x lo hi m : Array Float) (i : UInt64) : Bool :=
  finite x[(i + 1).toNat]! && x[i.toNat]! ≤ x[(i + 1).toNat]! && finite lo[i.toNat]! &&
    finite hi[i.toNat]! && lo[i.toNat]! ≤ hi[i.toNat]! && finite m[i.toNat]! &&
    0.0 ≤ m[i.toNat]!

/-- At least one cell, `n + 1` nodes for `n` cells, a finite first node, and `cellOk` for every
cell. -/
def valid (x lo hi m : Array Float) : Bool :=
  let n := lo.size.toUInt64
  n != 0 && x.size.toUInt64 == n + 1 && hi.size.toUInt64 == n && m.size.toUInt64 == n &&
    finite x[(0 : UInt64).toNat]! && LeanExe.loop n true fun i ok => ok && cellOk x lo hi m i

/-- The enclosure `[l - p, u + p]` over `[xl, e]`, where `p` bounds `s (e - xl)` from above; each
step rounds outward, and an overflow gives status 3. -/
def part (xl e l u s : Float) : Enclosure :=
  let d := outSub true e xl
  let p := outMul true s d.value
  let low := outSub false l p.value
  let high := outAdd true u p.value
  if d.status == 0 && p.status == 0 && low.status == 0 && high.status == 0 then
    ⟨0, low.value, high.value⟩
  else ⟨3, 0.0, 0.0⟩

/-- The enclosure over the whole cell `i`. -/
def cell (x lo hi m : Array Float) (i : UInt64) : Enclosure :=
  part x[i.toNat]! x[(i + 1).toNat]! lo[i.toNat]! hi[i.toNat]! m[i.toNat]!

/-- The enclosure of every cell, accepted when the input is valid and no step overflows. -/
def cellBounds (x lo hi m : Array Float) : CellEnclosures :=
  if valid x lo hi m then
    let n := lo.size.toUInt64
    let es := LeanExe.build n fun i => cell x lo hi m i
    if LeanExe.loop n true fun i ok => ok && es[i.toNat]!.status == 0 then
      ⟨0, LeanExe.build n fun i => es[i.toNat]!.lo, LeanExe.build n fun i => es[i.toNat]!.hi⟩
    else ⟨3, #[], #[]⟩
  else ⟨1, #[], #[]⟩

/-- Whether `regionBound` uses cell `i` for the query `[a, b]`: the cell starts at or below `b`,
and it ends above `a` or is the last of the `n` cells.  A point at an inner node therefore takes the
cell to its right, and the right end of the mesh the last cell. -/
def used (x : Array Float) (n i : UInt64) (a b : Float) : Bool :=
  x[i.toNat]! ≤ b && (a < x[(i + 1).toNat]! || i + 1 == n)

/-- The hull of the enclosures so far, `acc`, with the next one, `c`.  Status 4 of `acc` marks no
enclosure yet, and an overflow stays. -/
def merge (acc c : Enclosure) : Enclosure :=
  if acc.status == 3 then acc
  else if c.status != 0 then c
  else if acc.status == 0 then ⟨0, fmin acc.lo c.lo, fmax acc.hi c.hi⟩
  else c

/-- An enclosure of the function on `[a, b]`, a part of the mesh: the hull over the used cells of
the enclosure over `[x[i], min b x[i+1]]`. -/
def regionBound (x lo hi m : Array Float) (a b : Float) : Enclosure :=
  if valid x lo hi m then
    let n := lo.size.toUInt64
    if finite a && finite b && x[(0 : UInt64).toNat]! ≤ a && a ≤ b && b ≤ x[n.toNat]! then
      LeanExe.loop n ⟨4, 0.0, 0.0⟩ fun i acc =>
        if used x n i a b then
          merge acc (part x[i.toNat]! (fmin b x[(i + 1).toNat]!) lo[i.toNat]! hi[i.toNat]!
            m[i.toNat]!)
        else acc
    else ⟨2, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0⟩

/-- A bound on `|y|` for every `y` of an accepted interval with finite ordered ends,
`max (-d.lo) d.hi`, which turns an interval of a derivative on a cell into the cell's slope bound;
-1 for any other record, which `valid` rejects as a slope bound. -/
def slope (d : Interval) : Float :=
  if d.status == 0 && finite d.lo && finite d.hi && d.lo ≤ d.hi then fmax (-d.lo) d.hi
  else -1.0

/-- A float with a status: 0 accepted, 1 invalid input, 3 overflow. -/
structure Spread where
  status : UInt64
  value : Float
  deriving Inhabited

/-- The width `e.hi - e.lo` of an accepted enclosure, rounded upward, or status 3. -/
def width (e : Enclosure) : Spread :=
  if e.status == 0 then
    let w := outSub true e.hi e.lo
    if w.status == 0 then ⟨0, w.value⟩ else ⟨3, 0.0⟩
  else ⟨3, 0.0⟩

/-- The larger of two accepted widths, or status 3. -/
def widest (acc w : Spread) : Spread :=
  if acc.status == 0 && w.status == 0 then ⟨0, fmax acc.value w.value⟩ else ⟨3, 0.0⟩

/-- The largest width of the cells' enclosures of `cellBounds`, each rounded upward, an upper bound
of the spread `max_i (hi[i] - lo[i] + 2 m[i] (x[i+1] - x[i]))`; status 1 for invalid input and 3
when a step overflows. -/
def spread (x lo hi m : Array Float) : Spread :=
  if valid x lo hi m then
    LeanExe.loop lo.size.toUInt64 ⟨0, 0.0⟩ fun i acc => widest acc (width (cell x lo hi m i))
  else ⟨1, 0.0⟩

end Library.Numerics.Interval.Cells
