module

public import Library.Numerics.Integration.Gauss.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the two-point Gauss–Legendre rule, and the case
lines that native Lean computes for them. -/

namespace Library.Numerics.Integration.Gauss.Cases

open TestSupport.Host Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- The uniform mesh of `n` cells of `[a, b]`, its last point set to `b`. -/
def uniform (a b : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun i => if i == n then b else a + (b - a) * i.toFloat / n.toFloat

/-- Intervals of `f` at the two nodes of each cell from the binary64 function at the nodes'
midpoints, widened by `r`. -/
def nodeValues (f : Float → Float) (xs : List Float) (r : Float) : List Float × List Float :=
  let q := 0.5773502691896257
  let vs := (xs.zip xs.tail).flatMap fun (x, y) =>
    let c := (x + y) * 0.5
    let e := (y - x) * 0.5 * q
    [f (c - e), f (c + e)]
  (vs.map (· - r), vs.map (· + r))

def zeros (n : Nat) : List Float := (List.range n).map fun _ => 0.0

/-- The cases of `gaussNodes`: meshes of one, two, and many points, a cell of length 0, a negative
mesh, and invalid meshes. -/
def nodesCases : List (List Float) :=
  [[0.0], [0.0, 1.0], uniform 0.0 1.0 4, uniform (-3.0) 7.0 10, [0.0, 0.5, 0.5, 1.0],
    [1e300, maxF], [], [1.0, 0.0], [0.0, 0.0 / 0.0], [0.0, 1.0 / 0.0]]

/-- The cases of `gaussLegendre2`: a constant, the exponential and the sine with fourth-derivative
bounds, a cell of length 0, intervals and bounds that overflow, and invalid input. -/
def ruleCases : List (List Float × List Float × List Float × List Float × Float × Float) :=
  let u4 := uniform 0.0 1.0 4
  let (el, eh) := nodeValues Float.exp u4 1e-15
  let u8 := uniform 0.0 1.0 8
  let (sl, sh) := nodeValues Float.sin u8 1e-15
  [(u4, (List.range 8).map fun _ => 2.0, (List.range 8).map fun _ => 2.0, zeros 4, 0.0, 1.0),
    (u4, el, eh, (List.range 4).map fun i => Float.exp ((i + 1).toFloat / 4.0) + 1e-12, 0.0, 1.0),
    (u8, sl, sh, (List.range 8).map fun _ => 1.0, 0.0, 1.0),
    ([0.0, 0.5, 0.5, 1.0], [1.0, 1.0, -1e300, 1e300, 1.0, 1.0],
      [1.0, 1.0, 1e300, 1e300, 1.0, 1.0], [0.0, 0.0, 0.0], 0.0, 1.0),
    ([0.0, 1.0], [-maxF, -maxF], [maxF, maxF], [0.0], 0.0, 1.0),
    ([0.0, 1e200], [1.0, 1.0], [1.0, 1.0], [maxF], 0.0, 1e200),
    ([0.0], [], [], [], 0.0, 0.0),
    ([0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [-1.0], 0.0, 1.0),
    ([0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [0.0 / 0.0], 0.0, 1.0),
    ([0.0, 1.0], [2.0, 1.0], [1.0, 1.0], [0.0], 0.0, 1.0),
    ([0.0, 1.0], [1.0], [1.0], [0.0], 0.0, 1.0),
    ([0.0, 1.0], [1.0, 1.0], [1.0, 1.0], [0.0], 0.0, 2.0),
    ([1.0, 0.0], [1.0, 1.0], [1.0, 1.0], [0.0], 1.0, 0.0)]

/-- The cases of `gaussPolynomial`: cubics, which the rule integrates exactly, a quartic with its
fourth-derivative bound, coefficients that overflow, and invalid input. -/
def polyCases : List (List Float × List Float × List Float × Float × Float) :=
  [([1.0], uniform 0.0 1.0 2, zeros 2, 0.0, 1.0),
    ([0.0, 0.0, 0.0, 1.0], uniform 0.0 1.0 4, zeros 4, 0.0, 1.0),
    ([1.0, -2.0, 0.5, 3.0], uniform (-1.0) 2.0 3, zeros 3, -1.0, 2.0),
    ([0.0, 0.0, 0.0, 0.0, 1.0], uniform 0.0 1.0 8, (List.range 8).map fun _ => 24.0, 0.0, 1.0),
    ([maxF, maxF], [0.0, 2.0], [0.0], 0.0, 2.0),
    ([1.0], [0.0, 1.0], [-1.0], 0.0, 1.0),
    ([0.0 / 0.0], [0.0, 1.0], [0.0], 0.0, 1.0),
    ([1.0], [0.0, 1.0], [0.0, 0.0], 0.0, 1.0)]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

def vecOut (r : IntervalVec) : String :=
  s!"{r.status} {arrOut (r.lo.toList.map Float.toBits)} {arrOut (r.hi.toList.map Float.toBits)}"

/-- The case lines of the module `libgausslegendre`: the result, the input arrays and output arrays
that stay allocated, and at most the arrays that the call builds besides them. -/
def lines : IO Unit := do
  for xs in nodesCases do
    line "libgausslegendre" "gaussNodes" "list:i64,array-u64,array-u64" [arrF xs]
      s!"{vecOut (gaussNodes xs.toArray)}|3|4"
  for (xs, flo, fhi, m4, a, b) in ruleCases do
    line "libgausslegendre" "gaussLegendre2" "list:i64,f64,f64"
      [arrF xs, arrF flo, arrF fhi, arrF m4, fl a, fl b]
      s!"{ivOut (gaussLegendre2 xs.toArray flo.toArray fhi.toArray m4.toArray a b)}|4|9"
  for (c, xs, m4, a, b) in polyCases do
    line "libgausslegendre" "gaussPolynomial" "list:i64,f64,f64"
      [arrF c, arrF xs, arrF m4, fl a, fl b]
      s!"{ivOut (gaussPolynomial c.toArray xs.toArray m4.toArray a b)}|3|11"

end Library.Numerics.Integration.Gauss.Cases
