module

public import Library.Numerics.Interval.Cells.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the cell family, and the case lines that native
Lean computes for them. -/

namespace Library.Numerics.Interval.Cells.Cases

open TestSupport.Host Library.Numerics.Interval

/-- The nodes `k / n` for `k` from 0 to `n` on `[0, 1]`. -/
def grid (n : Nat) : List Float :=
  (List.range (n + 1)).map fun k => k.toUInt64.toFloat / n.toUInt64.toFloat

/-- A certificate of `f` on the nodes `xs`: the computed value at each left node as both ends of
its value interval, and the slope bound `s` on every cell. -/
def sampled (f : Float → Float) (xs : List Float) (s : Float) :
    List Float × List Float × List Float × List Float :=
  let left := xs.dropLast
  (xs, left.map f, left.map f, left.map fun _ => s)

/-- The meshes of the cases: a cubic and a sinusoid on 8 cells, the samples of `sin(2πx)` with
the slope bound of the sine alone and with none, one cell, a cell of zero width, nodes out of
order, sizes that disagree, an empty input, nonfinite and negative data, signed zeros, subnormal
nodes, ends near the overflow threshold, and value intervals with `lo > hi`. -/
def meshes : List (List Float × List Float × List Float × List Float) :=
  let pi : Float := 3.141592653589793
  [sampled (fun t => t * t * t - t) (grid 8) 2.0,
    sampled (fun t => Float.sin (3.0 * t)) (grid 8) 3.0,
    sampled (fun t => Float.sin (2.0 * pi * t)) (grid 8) (2.0 * pi),
    sampled (fun t => Float.sin (2.0 * pi * t)) (grid 8) 0.0,
    ([0.0, 1.0], [0.25], [0.5], [1.0]),
    ([0.0, 0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [5.0, 1.0]),
    ([0.0, 1.0, 0.5], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0]),
    ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0], [1.0, 1.0]),
    ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0, 1.0]),
    ([0.0, 0.5], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0]),
    ([0.0], [], [], []),
    ([], [], [], []),
    ([0.0, nan, 1.0], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0]),
    ([0.0, 0.5, inf], [0.0, 0.0], [0.0, 0.0], [1.0, 1.0]),
    ([0.0, 0.5, 1.0], [0.0, -inf], [0.0, 0.0], [1.0, 1.0]),
    ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0, 0.0], [1.0, nan]),
    ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0, 0.0], [1.0, -1.0]),
    ([0.0, 0.5, 1.0], [0.0, 0.0], [0.0, 0.0], [-0.0, 0.0]),
    ([0.0, 0.5, 1.0], [0.0, 1.0], [0.0, 0.5], [1.0, 1.0]),
    ([-0.0, 0.0, 1.0], [-0.0, 0.0], [0.0, -0.0], [0.0, 2.0]),
    ([0.0, 5e-324, 1e-323], [5e-324, 0.0], [5e-324, 5e-324], [1.0, 0.5]),
    ([-1e300, 1e300], [0.0], [0.0], [1e300]),
    ([0.0, 1.0], [-1.7976931348623157e308], [1.7976931348623157e308], [1.0]),
    ([0.0, 1.0], [1e308], [1e308], [1e307]),
    ([-1e100, 0.0, 1e100], [-1.0, 2.0], [3.0, 4.0], [1e100, 1e-100])]

/-- The queries of `regionBound` on a mesh with nodes `xs`: the whole mesh, both ends, the
midpoint of each of the first two cells, an inner node, a part across a node, signed zeros,
points outside the mesh, a reversed query, and nonfinite words. -/
def queries (xs : List Float) : List (Float × Float) :=
  let a := xs.headD 0.0
  let b := xs.getLastD 0.0
  let x1 := xs.getD 1 0.0
  let x2 := xs.getD 2 0.0
  [(a, b), (a, a), (b, b), (0.5 * a + 0.5 * x1, 0.5 * a + 0.5 * x1), (x1, x1),
    (0.5 * x1 + 0.5 * x2, 0.5 * x1 + 0.5 * x2), (0.5 * a + 0.5 * x1, 0.5 * x1 + 0.5 * x2),
    (-0.0, 0.0), (a - 1.0, a), (b, b + 1.0), (b, a), (nan, b), (a, inf), (-inf, inf)]

/-- The derivative intervals of the cases of `slope`: intervals on either side of zero and across
it, signed zeros, rejected intervals, and records with a nonfinite end or with `lo > hi`. -/
def derivs : List Interval :=
  [⟨0, -2.0, 1.0⟩, ⟨0, 1.0, 3.0⟩, ⟨0, -3.0, -1.0⟩, ⟨0, -0.0, 0.0⟩, ⟨0, 0.0, -0.0⟩,
    ⟨0, 5e-324, 5e-324⟩, ⟨1, 0.0, 0.0⟩, ⟨1, -2.0, 1.0⟩, ⟨2, -2.0, 1.0⟩, ⟨0, nan, 1.0⟩,
    ⟨0, -inf, 1.0⟩, ⟨0, inf, 5.0⟩, ⟨0, 2.0, 1.0⟩, ⟨0, -1.7976931348623157e308, 1.0⟩]

def arrOutF (xs : Array Float) : String := arrOut (xs.toList.map Float.toBits)

def encOut (e : Enclosure) : String := s!"{e.status} {e.lo.toBits} {e.hi.toBits}"

/-- The case lines of the module `libcells`.  A call of `cellBounds` leaves the host's four arrays
and the two arrays of its result allocated, and on valid input also allocates and releases the
array of the cells' enclosures; `regionBound`, `slope`, and `spread` allocate nothing. -/
def lines : IO Unit := do
  for (x, lo, hi, m) in meshes do
    let args := [arrF x, arrF lo, arrF hi, arrF m]
    let r := cellBounds x.toArray lo.toArray hi.toArray m.toArray
    let stats := if valid x.toArray lo.toArray hi.toArray m.toArray then "|6|7" else "|6|6"
    line "libcells" "cellBounds" "list:i64,array-u64,array-u64" args
      s!"{r.status} {arrOutF r.lo} {arrOutF r.hi}{stats}"
    for (a, b) in queries x do
      line "libcells" "regionBound" "list:i64,f64,f64" (args ++ [fl a, fl b])
        s!"{encOut (regionBound x.toArray lo.toArray hi.toArray m.toArray a b)}|4|4"
    let w := spread x.toArray lo.toArray hi.toArray m.toArray
    line "libcells" "spread" "list:i64,f64" args s!"{w.status} {w.value.toBits}|4|4"
  for d in derivs do
    line "libcells" "slope" "f64" [u d.status, fl d.lo, fl d.hi] s!"{(slope d).toBits}|0|0"

end Library.Numerics.Interval.Cells.Cases
