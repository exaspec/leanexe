module

public import Library.Numerics.Integration.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the panel integrator, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Integration.Cases

open TestSupport.Host Library.Numerics.Interval

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- The uniform mesh of `n` cells of `[a, b]`, computed as `a + (b - a) i / n` with its last point
set to `b`. -/
def uniform (a b : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun i => if i == n then b else a + (b - a) * i.toFloat / n.toFloat

/-- The intervals of `f(x) = x` on the cells of a mesh. -/
def identityCells (xs : List Float) : List Float × List Float :=
  (xs.dropLast, xs.tail)

/-- A mesh of `n` cells from the arbitrary values of `TestSupport.Host`, sorted, with arbitrary
intervals on the cells. -/
def arbitrary (n seed : Nat) : List Float × List Float × List Float :=
  let pts := ((List.range (n + 1)).map fun i => small (seed + 3 * i)).mergeSort (· ≤ ·)
  let c := (List.range n).map fun i => small (seed + 3 * i + 1)
  let r := (List.range n).map fun i => (small (seed + 3 * i + 2)).abs / 10.0
  (pts, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r)

/-- The cases of `integratePanels`: a mesh of one point, constant and identity integrands on
uniform meshes, cells of length 0, a negative domain, arbitrary meshes, widths and sums that
overflow, and invalid meshes and intervals. -/
def panels : List (List Float × List Float × List Float × Float × Float) :=
  let (u4l, u4h) := identityCells (uniform 0.0 1.0 4)
  let (a1, a2, a3) := arbitrary 10 7
  let (b1, b2, b3) := arbitrary 200 31
  [([0.0], [], [], 0.0, 0.0),
    ([0.0, 0.5, 1.0], [1.0, 1.0], [1.0, 1.0], 0.0, 1.0),
    (uniform 0.0 1.0 4, u4l, u4h, 0.0, 1.0),
    ([0.0, 0.5, 0.5, 1.0], [0.0, -1e300, 0.5], [0.5, 1e300, 1.0], 0.0, 1.0),
    ([-2.0, -1.5, -1.0], [-2.0, -1.5], [-1.5, -1.0], -2.0, -1.0),
    (uniform 0.0 0.1 10, (List.range 10).map fun _ => 3.0, (List.range 10).map fun _ => 3.0,
      0.0, 0.1),
    (a1, a2, a3, a1.head!, a1.getLast!), (b1, b2, b3, b1.head!, b1.getLast!),
    ([-maxF, maxF], [1.0], [1.0], -maxF, maxF),
    ([0.0, 1.0], [maxF], [maxF], 0.0, 2.0),
    ([0.0, 2.0], [maxF], [maxF], 0.0, 2.0),
    ([], [], [], 0.0, 0.0),
    ([0.0, 1.0], [1.0], [1.0], 0.0, 2.0),
    ([0.0, 1.0], [1.0], [1.0], -1.0, 1.0),
    ([1.0, 0.0], [1.0], [1.0], 1.0, 0.0),
    ([0.0, 0.0 / 0.0, 1.0], [1.0, 1.0], [1.0, 1.0], 0.0, 1.0),
    ([0.0, 1.0], [2.0], [1.0], 0.0, 1.0),
    ([0.0, 1.0], [0.0 / 0.0], [1.0], 0.0, 1.0),
    ([0.0, 1.0], [1.0, 1.0], [1.0, 1.0], 0.0, 1.0),
    ([0.0, 1.0], [1.0], [], 0.0, 1.0),
    ([0.0, 1.0 / 0.0], [1.0], [1.0], 0.0, 1.0 / 0.0)]

/-- The cases of `integratePolynomial`: constant, affine, quadratic, and cubic polynomials, the
zero polynomial, cells of length 0, large coefficients that overflow, and invalid input. -/
def polys : List (List Float × List Float × Float × Float) :=
  [([1.0], [0.0, 1.0], 0.0, 1.0),
    ([0.0, 1.0], uniform (-1.0) 2.0 3, -1.0, 2.0),
    ([1.0, -2.0, 3.0], uniform 0.0 1.0 8, 0.0, 1.0),
    ([0.5, 0.0, -1.0, 4.0], uniform (-1.0) 1.0 64, -1.0, 1.0),
    ([], [0.0, 1.0], 0.0, 1.0),
    ([2.0, 1.0], [0.0, 0.25, 0.25, 1.0], 0.0, 1.0),
    ([maxF], [0.0, 2.0], 0.0, 2.0),
    ([0.0, 0.0, maxF], [0.0, 2.0], 0.0, 2.0),
    ([1.0, 0.0 / 0.0], [0.0, 1.0], 0.0, 1.0),
    ([1.0], [1.0, 0.0], 1.0, 0.0),
    ([1.0], [], 0.0, 0.0)]

/-- The midpoint rule's input for `f(x) = x²` on a mesh: the computed midpoints, the point
intervals of their squares, and the Lipschitz constants `2 max(|xᵢ|, |xᵢ₊₁|)`. -/
def squareMid (xs : List Float) : List Float × List Float × List Float × List Float :=
  let pairs := xs.zip xs.tail
  let ts := pairs.map fun (x, y) => (x + y) / 2.0
  let lip := pairs.map fun (x, y) => 2.0 * max x.abs y.abs
  (ts, ts.map (fun t => t * t), ts.map (fun t => t * t), lip)

/-- The cases of `integrateMidpoint`: midpoints of uniform meshes for `x²`, sample points at a
cell's end, cells of length 0, a Lipschitz constant that overflows the remainder, and invalid
sample points and constants. -/
def mids : List (List Float × List Float × List Float × List Float × List Float × Float × Float) :=
  let u4 := uniform 0.0 1.0 4
  let (t4, f4, g4, l4) := squareMid u4
  let u9 := uniform (-1.0) 2.0 9
  let (t9, f9, g9, l9) := squareMid u9
  [(u4, t4, f4, g4, l4, 0.0, 1.0),
    (u9, t9, f9, g9, l9, -1.0, 2.0),
    ([0.0, 1.0], [0.0], [0.0], [0.0], [2.0], 0.0, 1.0),
    ([0.0, 0.5, 0.5, 1.0], [0.25, 0.5, 0.75], [1.0, -1e300, 1.0], [1.0, 1e300, 1.0],
      [0.0, 0.0, 0.0], 0.0, 1.0),
    ([0.0], [], [], [], [], 0.0, 0.0),
    ([0.0, 1.0], [0.5], [1.0], [1.0], [maxF], 0.0, 1.0),
    ([0.0, 1.0], [1.5], [1.0], [1.0], [1.0], 0.0, 1.0),
    ([0.0, 1.0], [0.5], [1.0], [1.0], [-1.0], 0.0, 1.0),
    ([0.0, 1.0], [0.5], [1.0], [1.0], [0.0 / 0.0], 0.0, 1.0),
    ([0.0, 1.0], [0.5, 0.5], [1.0], [1.0], [1.0], 0.0, 1.0),
    ([0.0, 1.0], [0.5], [1.0], [1.0], [], 0.0, 1.0)]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

/-- The case lines of the module `libintegration`: the result, the input arrays that stay
allocated, and at most the arrays that the call builds besides them. -/
def lines : IO Unit := do
  for (xs, flo, fhi, a, b) in panels do
    line "libintegration" "integratePanels" "list:i64,f64,f64"
      [arrF xs, arrF flo, arrF fhi, fl a, fl b]
      s!"{ivOut (integratePanels xs.toArray flo.toArray fhi.toArray a b)}|3|5"
  for (c, xs, a, b) in polys do
    line "libintegration" "integratePolynomial" "list:i64,f64,f64"
      [arrF c, arrF xs, fl a, fl b]
      s!"{ivOut (integratePolynomial c.toArray xs.toArray a b)}|2|6"
  for (xs, ts, flo, fhi, lip, a, b) in mids do
    line "libintegration" "integrateMidpoint" "list:i64,f64,f64"
      [arrF xs, arrF ts, arrF flo, arrF fhi, arrF lip, fl a, fl b]
      s!"{ivOut (integrateMidpoint xs.toArray ts.toArray flo.toArray fhi.toArray lip.toArray a b)}|5|7"

end Library.Numerics.Integration.Cases
