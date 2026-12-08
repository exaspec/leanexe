module

public import Library.Numerics.Polynomial.Program
public import Library.Numerics.Interval.Elementary.Program
public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build

@[expose] public section

/-!
A checker of a piecewise polynomial candidate for the scalar ODE `u' = F(u)`, with `F` the
polynomial of the floats `f`, coefficient `f[i]` of `y^i`.  Segment `k` of the candidate holds
`c[k n], …, c[k n + n - 1]`, the coefficients of `s^0, …, s^(n-1)` in the local time `s ∈ [0, h]`.
For each segment, with polynomial `p`, the program bounds the residual `p' - F(p)` as a polynomial
with interval coefficients, bounds a Lipschitz constant of `F` on a tube of radius `rad` around the
segment's range, and propagates the bound of `|u - p|` by Grönwall's estimate.  An interval
polynomial is an array of intervals, coefficient `i` at index `i`.
-/

namespace Library.Numerics.Trajectory

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial

/-- Coefficient `j` of an interval polynomial, and `[0, 0]` past its end. -/
def coeffAt (a : Array Interval) (j : UInt64) : Interval :=
  if j < a.size.toUInt64 then a[j.toNat]! else point 0.0

/-- The product of interval polynomials: coefficient `j` sums `a[i] b[j - i]` over the `i` with
`i ≤ j` and `j - i < b.size`, in increasing `i`. -/
def polyMul (a b : Array Interval) : Array Interval :=
  let na := a.size.toUInt64
  let nb := b.size.toUInt64
  if na == 0 || nb == 0 then #[]
  else LeanExe.build (na + nb - 1) fun j =>
    LeanExe.loop na (point 0.0) fun i acc =>
      if i ≤ j && j - i < nb then add acc (mul a[i.toNat]! b[(j - i).toNat]!) else acc

/-- The interval polynomial `a` plus the constant `c`. -/
def addConst (a : Array Interval) (c : Interval) : Array Interval :=
  if a.size.toUInt64 == 0 then #[c]
  else LeanExe.build a.size.toUInt64 fun j => if j == 0 then add a[j.toNat]! c else a[j.toNat]!

/-- `F(p)` for the polynomial `F` of the floats `f` and the interval polynomial `p`, by Horner's
rule on interval polynomials: `q ← q p + f[i]` for `i` from `m - 2` down to 0, from
`q = f[m - 1]`. -/
def compose (f : Array Float) (p : Array Interval) : Array Interval :=
  let m := f.size.toUInt64
  if m == 0 then #[]
  else LeanExe.loop (m - 1) #[point f[(m - 1).toNat]!] fun i q =>
    addConst (polyMul q p) (point f[(m - 2 - i).toNat]!)

/-- The difference of interval polynomials. -/
def polySub (a b : Array Interval) : Array Interval :=
  LeanExe.build (max a.size.toUInt64 b.size.toUInt64) fun j => sub (coeffAt a j) (coeffAt b j)

/-- The polynomial of the floats `a` as an interval polynomial. -/
def pointsI (a : Array Float) : Array Interval :=
  LeanExe.build a.size.toUInt64 fun i => point a[i.toNat]!

/-- The derivative of the polynomial of the floats `a`: coefficient `i` encloses
`(i + 1) a[i + 1]`. -/
def derivI (a : Array Float) : Array Interval :=
  if a.size.toUInt64 == 0 then #[]
  else LeanExe.build (a.size.toUInt64 - 1) fun i =>
    mul (point a[(i + 1).toNat]!) (point (i + 1).toFloat)

/-- Horner's rule on an interval polynomial at the interval `X`. -/
def evalI (a : Array Interval) (X : Interval) : Interval :=
  let n := a.size.toUInt64
  if n == 0 then point 0.0
  else LeanExe.loop (n - 1) a[(n - 1).toNat]! fun i acc => add (mul X acc) a[(n - 2 - i).toNat]!

/-- The `n` coefficients of segment `k`. -/
def segment (c : Array Float) (n k : UInt64) : Array Float :=
  LeanExe.build n fun i => c[(k * n + i).toNat]!

/-- The least Lipschitz constant that the program uses for a segment, `2^-32`. -/
def kFloor : Float := Float.ofBits 0x3DF0000000000000

/-- One segment `p` on `[0, h]`, from an enclosure `U` of the solution at its start: the bound `e`
of `|u - p|` on `[0, h]`, `d + (d + R/K) expm1(K h)` with the initial error `d`, the residual
bound `R`, and the Lipschitz constant `K` of `F` on the tube `p([0, h]) + [-rad, rad]`, and the
enclosure `p(h) + [-e, e]` of the solution at `h`.  `ok` holds when the intervals that give `K`,
`R`, and `e` are accepted and `e < rad`. -/
def segmentStep (f p : Array Float) (h rad : Float) (U : Interval) : Bool × Float × Interval :=
  let H := make 0.0 h
  let Y := add (hornerI p H) (make (-rad) rad)
  let Kd := abs (hornerDerivI f Y).2
  let K := fmax Kd.hi kFloor
  let Ra := abs (evalI (polySub (derivI p) (compose f (pointsI p))) H)
  let D := abs (sub U (point p[(0 : UInt64).toNat]!))
  let em := expm1I (mul (point K) (point h))
  let G := add D (mul (add D (div (point Ra.hi) (point K))) em)
  let ok := Kd.status == 0 && Ra.status == 0 && G.status == 0 && G.hi < rad
  (ok, G.hi, add (hornerI p (point h)) (make (-G.hi) G.hi))

/-- `true` when every float of `a` is finite. -/
def allFinite (a : Array Float) : Bool :=
  LeanExe.loop a.size.toUInt64 true fun i ok => ok && finite a[i.toNat]!

/-- The input test: `n > 0`, a nonempty `c` whose length is a multiple of `n`, finite
coefficients, finite `h > 0`, finite `lo ≤ hi`, and finite `rad > 0`. -/
def valid (f c : Array Float) (n : UInt64) (h lo hi rad : Float) : Bool :=
  n != 0 && c.size.toUInt64 != 0 && c.size.toUInt64 % n == 0 && allFinite f && allFinite c &&
    finite h && 0.0 < h && finite lo && finite hi && lo ≤ hi && finite rad && 0.0 < rad

/-- The checker.  An input that fails `valid` gets status 1 and no bounds.  Otherwise the result
holds the bounds of the segments in order, with status 0 when every segment passes and status 2
at the first segment that fails, whose bounds certify the segments before it. -/
def certify (f c : Array Float) (n : UInt64) (h lo hi rad : Float) : UInt64 × Array Float :=
  if valid f c n h lo hi rad then
    let st := LeanExe.loop (c.size.toUInt64 / n) ((0 : UInt64), make lo hi, (#[] : Array Float))
      fun k st =>
        if st.1 == 0 then
          let r := segmentStep f (segment c n k) h rad st.2.1
          if r.1 then ((0 : UInt64), r.2.2, st.2.2.push r.2.1) else ((2 : UInt64), st.2.1, st.2.2)
        else st
    (st.1, st.2.2)
  else ((1 : UInt64), #[])

end Library.Numerics.Trajectory
