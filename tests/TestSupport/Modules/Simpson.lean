module

public import Library.Numerics.Integration.Simpson.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of Simpson's rule, and the case lines that native
Lean computes for them. -/

namespace Library.Numerics.Integration.Simpson.Cases

open TestSupport.Host Library.Numerics.Interval

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- The uniform mesh of `n` cells of `[a, b]`, computed as `a + (b - a) i / n` with its last point
set to `b`. -/
def uniform (a b : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun i => if i == n then b else a + (b - a) * i.toFloat / n.toFloat

/-- The point intervals of `x⁴` at the points and at the computed midpoints of a dyadic mesh, on
which these values are exact, and the bound 24 of the fourth derivative. -/
def quartic (xs : List Float) : List Float × List Float × List Float × List Float × List Float :=
  let v := xs.map fun x => x * x * x * x
  let m := (xs.zip xs.tail).map fun (x, y) => let t := (x + y) / 2.0; t * t * t * t
  (v, v, m, m, (xs.zip xs.tail).map fun _ => 24.0)

/-- The cases of `integrateSimpson`: `x⁴` on dyadic meshes, constant and affine integrands with the
bound 0, a cell of length 0, cells whose midpoints binary64 does not represent, remainders and
sums that overflow, and invalid meshes, intervals, and bounds. -/
def rules : List (List Float × List Float × List Float × List Float × List Float × List Float ×
    Float × Float) :=
  let u4 := uniform 0.0 1.0 4
  let (v4, w4, m4, n4, d4) := quartic u4
  let u16 := uniform (-1.0) 1.0 16
  let (v16, w16, m16, n16, d16) := quartic u16
  let e := 1.0 + Float.ofBits 0x3CB0000000000000
  [(u4, v4, w4, m4, n4, d4, 0.0, 1.0),
    (u16, v16, w16, m16, n16, d16, -1.0, 1.0),
    ([0.0], [0.0], [0.0], [], [], [], 0.0, 0.0),
    ([0.0, 2.0], [3.0, 3.0], [3.0, 3.0], [3.0], [3.0], [0.0], 0.0, 2.0),
    ([1.0, e], [1.0, e], [1.0, e], [1.0], [e], [0.0], 1.0, e),
    ([0.0, 0.5, 0.5, 1.0], [0.0, 0.5, 0.5, 1.0], [0.0, 0.5, 0.5, 1.0], [0.25, -1e300, 0.75],
      [0.25, 1e300, 0.75], [0.0, 0.0, 0.0], 0.0, 1.0),
    ([0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.0625], [0.0625], [maxF], 0.0, 1.0),
    ([0.0, 1e300], [0.0, 0.0], [0.0, 0.0], [0.0], [0.0], [1.0], 0.0, 1e300),
    ([0.0, 1.0], [maxF, maxF], [maxF, maxF], [maxF], [maxF], [0.0], 0.0, 1.0),
    ([], [], [], [], [], [], 0.0, 0.0),
    ([0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0, 2.0),
    ([0.0, 1.0], [0.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0, 1.0),
    ([0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [], 0.0, 1.0),
    ([0.0, 1.0], [0.0, 2.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0, 1.0),
    ([0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.4], [0.0], 0.0, 1.0),
    ([0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [-1.0], 0.0, 1.0),
    ([0.0, 1.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [0.0 / 0.0], 0.0, 1.0),
    ([0.0, 1.0], [0.0 / 0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [0.0], 0.0, 1.0),
    ([1.0, 0.0], [0.0, 1.0], [0.0, 1.0], [0.5], [0.5], [0.0], 1.0, 0.0)]

/-- The cases of `simpsonPolynomial`: polynomials of degree 0 to 5 on uniform meshes, the zero
polynomial, cells of length 0, midpoints that binary64 does not represent, coefficients that
overflow, and invalid input. -/
def polys : List (List Float × List Float × Float × Float) :=
  let e := 1.0 + Float.ofBits 0x3CB0000000000000
  [([1.0], [0.0, 1.0], 0.0, 1.0),
    ([0.0, 0.0, 0.0, 0.0, 1.0], uniform 0.0 1.0 4, 0.0, 1.0),
    ([1.0, -2.0, 3.0, 0.5, -1.0, 0.25], uniform (-1.0) 2.0 6, -1.0, 2.0),
    ([], [0.0, 1.0], 0.0, 1.0),
    ([2.0, 1.0, 0.0, 0.0, 1.0], [0.0, 0.25, 0.25, 1.0], 0.0, 1.0),
    ([0.0, 0.0, 0.0, 0.0, 1.0], [1.0, e, 1.0 + 2.0 * (e - 1.0)], 1.0, 1.0 + 2.0 * (e - 1.0)),
    ([0.0, 0.0, 0.0, 0.0, maxF], [0.0, 2.0], 0.0, 2.0),
    ([1.0, 0.0 / 0.0], [0.0, 1.0], 0.0, 1.0),
    ([1.0], [1.0, 0.0], 1.0, 0.0),
    ([1.0], [], 0.0, 0.0),
    ((List.range 4097).map fun _ => 0.0, [0.0, 1.0], 0.0, 1.0)]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

/-- The case lines of the module `libsimpson`: the result, the input arrays that stay allocated,
and at most the arrays that the call builds besides them. -/
def lines : IO Unit := do
  for (xs, vlo, vhi, mlo, mhi, d4, a, b) in rules do
    line "libsimpson" "integrateSimpson" "list:i64,f64,f64"
      [arrF xs, arrF vlo, arrF vhi, arrF mlo, arrF mhi, arrF d4, fl a, fl b]
      s!"{ivOut (integrateSimpson xs.toArray vlo.toArray vhi.toArray mlo.toArray mhi.toArray
        d4.toArray a b)}|6|10"
  for (c, xs, a, b) in polys do
    line "libsimpson" "simpsonPolynomial" "list:i64,f64,f64"
      [arrF c, arrF xs, fl a, fl b]
      s!"{ivOut (simpsonPolynomial c.toArray xs.toArray a b)}|2|11"

end Library.Numerics.Integration.Simpson.Cases
