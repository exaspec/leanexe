module

public import Library.Numerics.Positivity.Program
public import TestSupport.Modules.Trajectory

@[expose] public section

/-! The inputs of the verified compiler's cases of the positivity check, and the case lines that
native Lean computes for them.  The two-dimensional fields are the quadratic
`(x - 0.3)^2 + (y - 0.6)^2 + m` on the unit square, as one patch or as four patches of side `1/2`
in their local variables; the one-dimensional fields are the trajectory checker's Taylor
candidates, whose layout is the check's with one coefficient to a row. -/

namespace Library.Numerics.Positivity.Cases

open TestSupport.Host
open Library.Numerics.Trajectory.Cases (candidate logistic8 decayF above)

/-- The coefficients of `s^i r^j`, row `i` after row, of `(x - 0.3)^2 + (y - 0.6)^2 + m` with
`x = x0 + s` and `y = y0 + r`. -/
def quad (m x0 y0 : Float) : List Float :=
  let a := x0 - 0.3
  let b := y0 - 0.6
  [a * a + b * b + m, 2.0 * b, 1.0, 2.0 * a, 0.0, 0.0, 1.0, 0.0, 0.0]

/-- The four patches of side `1/2` of the unit square. -/
def quad4 (m : Float) : List Float :=
  quad m 0.0 0.0 ++ quad m 0.0 0.5 ++ quad m 0.5 0.0 ++ quad m 0.5 0.5

structure Input where
  c : List Float
  nx : UInt64 := 3
  ny : UInt64 := 3
  hx : Float := 1.0
  hy : Float := 1.0
  K : UInt64
  δ : Float := 0.0

/-- The cases: margins `m` of `0.1`, `0.01`, `0`, `-0.002`, and `-0.01`, with enough cells and too
few; four patches; the logistic candidate and a decay candidate whose line falls below zero;
a negative threshold; a constant field at the threshold and at the double below it; zero and
negative zero against the threshold zero and the least subnormal; signed zeros in the
coefficients; one cell; an overflowing field; a subnormal side; and malformed inputs of each
kind. -/
def inputs : List Input :=
  [{ c := quad 0.1 0.0 0.0, K := 16 },
   { c := quad 0.01 0.0 0.0, K := 128 },
   { c := quad 0.01 0.0 0.0, K := 64 },
   { c := quad 0.0 0.0 0.0, K := 16 },
   { c := quad (-0.002) 0.0 0.0, K := 8 },
   { c := quad (-0.002) 0.0 0.0, K := 16 },
   { c := quad (-0.01) 0.0 0.0, K := 8 },
   { c := quad (-0.01) 0.0 0.0, K := 16, δ := -1.0 },
   { c := quad 0.1 0.0 0.0, K := 64, δ := 0.05 },
   { c := quad4 0.1, hx := 0.5, hy := 0.5, K := 8 },
   { c := quad4 (-0.01), hx := 0.5, hy := 0.5, K := 8 },
   { c := logistic8, nx := 12, ny := 1, hx := 0.25, K := 4, δ := 0.1 },
   { c := candidate decayF 1.0 2.0 2 2, nx := 2, ny := 1, hx := 2.0, K := 4 },
   { c := [0.25], nx := 1, ny := 1, K := 1, δ := 0.25 },
   { c := [0.25], nx := 1, ny := 1, K := 1, δ := above 0.25 },
   { c := [-0.0], nx := 1, ny := 1, K := 2 },
   { c := [0.0], nx := 1, ny := 1, K := 2, δ := 5e-324 },
   { c := (quad 0.1 0.0 0.0).map fun x => if x == 0.0 then -0.0 else x, K := 16 },
   { c := quad 2.0 0.0 0.0, K := 1 },
   { c := List.replicate 9 1e300, hx := 1e10, hy := 1e10, K := 2 },
   { c := quad 0.1 0.0 0.0, hx := 5e-324, K := 16 },
   { c := quad 0.1 0.0 0.0, nx := 0, K := 4 },
   { c := quad 0.1 0.0 0.0, ny := 0, K := 4 },
   { c := quad 0.1 0.0 0.0, nx := 65537, ny := 1, K := 4 },
   { c := [], K := 4 },
   { c := (quad 0.1 0.0 0.0).take 8, K := 4 },
   { c := (quad 0.1 0.0 0.0).set 4 nan, K := 4 },
   { c := (quad 0.1 0.0 0.0).set 0 inf, K := 4 },
   { c := quad 0.1 0.0 0.0, hx := 0.0, K := 4 },
   { c := quad 0.1 0.0 0.0, hx := -1.0, K := 4 },
   { c := quad 0.1 0.0 0.0, hx := nan, K := 4 },
   { c := quad 0.1 0.0 0.0, hy := inf, K := 4 },
   { c := quad 0.1 0.0 0.0, K := 0 },
   { c := quad 0.1 0.0 0.0, K := 65537 },
   { c := quad 0.1 0.0 0.0, K := 4, δ := nan },
   { c := quad 0.1 0.0 0.0, K := 4, δ := -inf }]

/-- The case lines of the module `positivity`. -/
def lines : IO Unit := do
  for x in inputs do
    let r := check x.c.toArray x.nx x.ny x.hx x.hy x.K x.δ
    line "positivity" "check" "list:i64,f64,i64,f64,f64"
      [arrF x.c, u x.nx, u x.ny, fl x.hx, fl x.hy, u x.K, fl x.δ]
      s!"{r.1} {r.2.1.toBits} {r.2.2.1} {r.2.2.2.1.toBits} {r.2.2.2.2.toBits}|1"

end Library.Numerics.Positivity.Cases
