module

public import Library.Numerics.Interval.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-!
A checker of polynomial candidates for the heat equation `u_t - κ u_xx = f` on `[0, L] × [0, T]`
with data `g` on the parabolic boundary.  The candidate `v`, the source `f`, and the data `g` are
arrays of `m n` binary64 coefficients, the coefficient of `x^i t^j` at index `i n + j`.  The
checker bounds the residual `v_t - κ v_xx - f` over the rectangle, `v - g` on the bottom `t = 0`
and on the sides `x = 0` and `x = L`, and combines the bounds into a bound on the solution error.
-/

namespace Library.Numerics.Heat

open Library.Numerics.Bounds Library.Numerics.Interval

/-- The checker's result: a status, the bound `resid` on the residual, `init` on `v - g` on the
bottom, `side` on `v - g` on the sides, and `bound` on the solution error.  Status 0: the bounds
hold and `bound ≤ tol`; 2: the bounds hold and `bound > tol`; 1: invalid input; 3: valid input on
which an interval operation of a scan or of the final sum was rejected. -/
structure Result where
  status : UInt64
  resid : Float
  init : Float
  side : Float
  bound : Float
  deriving Inhabited

/-- Every element of `xs` is finite. -/
def allFinite (xs : Array Float) : Bool :=
  LeanExe.loop xs.size.toUInt64 true fun k ok => ok && finite xs[k.toNat]!

/-- The input check: finite `κ`, `L`, `T`, `tol` with `κ`, `L`, `T` positive, counts between 1 and
`2^16`, and three arrays of `m n` finite coefficients. -/
def valid (kappa len horizon tol : Float) (m n nx nt : UInt64) (v f g : Array Float) : Bool :=
  finite kappa && finite len && finite horizon && finite tol && 0.0 < kappa && 0.0 < len &&
    0.0 < horizon && 1 ≤ m && m ≤ 65536 && 1 ≤ n && n ≤ 65536 && 1 ≤ nx && nx ≤ 65536 &&
    1 ≤ nt && nt ≤ 65536 && v.size.toUInt64 == m * n && f.size.toUInt64 == m * n &&
    g.size.toUInt64 == m * n && allFinite v && allFinite f && allFinite g

/-- The point interval of the coefficient of `x^i t^j` of `c`, and of 0 outside the `m` rows and
`n` columns. -/
def coefPoint (m n : UInt64) (c : Array Float) (i j : UInt64) : Interval :=
  if i < m && j < n then point c[(i * n + j).toNat]! else point 0.0

/-- The coefficient of `x^i t^j` of the residual `v_t - κ v_xx - f`:
`(j + 1) v_{i,j+1} - κ (i + 2)(i + 1) v_{i+2,j} - f_{ij}`. -/
def residualCoef (kappa : Float) (m n : UInt64) (v f : Array Float) (i j : UInt64) : Interval :=
  sub (sub (mul (point (j + 1).toFloat) (coefPoint m n v i (j + 1)))
      (mul (point kappa) (mul (point ((i + 2) * (i + 1)).toFloat) (coefPoint m n v (i + 2) j))))
    (coefPoint m n f i j)

/-- The coefficient of `x^i t^j` of `v - g`. -/
def gapCoef (m n : UInt64) (v g : Array Float) (i j : UInt64) : Interval :=
  sub (coefPoint m n v i j) (coefPoint m n g i j)

/-- The coefficient of the residual for `res`, of `v - g` otherwise. -/
def coefI (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float) (i j : UInt64) :
    Interval :=
  if res then residualCoef kappa m n v f i j else gapCoef m n v g i j

/-- Row `i`, `Σ_j c_{ij} t^j` for `t` in `T`, by Horner's rule from `j = n - 1` down. -/
def rowI (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float) (i : UInt64)
    (T : Interval) : Interval :=
  LeanExe.loop (n - 1) (coefI res kappa m n v f g i (n - 1)) fun k acc =>
    add (mul T acc) (coefI res kappa m n v f g i (n - 2 - k))

/-- `Σ_i (Σ_j c_{ij} t^j) x^i` for `x` in `X` and `t` in `T`, by Horner's rule in `x` over the
rows. -/
def boxI (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float) (X T : Interval) :
    Interval :=
  LeanExe.loop (m - 1) (rowI res kappa m n v f g (m - 1) T) fun k acc =>
    add (mul X acc) (rowI res kappa m n v f g (m - 2 - k) T)

/-- Column `j`, `Σ_i c_{ij} x^i` for `x` in `X`, by Horner's rule from `i = m - 1` down. -/
def colI (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float) (j : UInt64)
    (X : Interval) : Interval :=
  LeanExe.loop (m - 1) (coefI res kappa m n v f g (m - 1) j) fun k acc =>
    add (mul X acc) (coefI res kappa m n v f g (m - 2 - k) j)

/-- The same polynomial as `boxI` by Horner's rule in `t` over the columns, which keeps the
cancellation between rows when `X` is a point. -/
def boxC (res : Bool) (kappa : Float) (m n : UInt64) (v f g : Array Float) (X T : Interval) :
    Interval :=
  LeanExe.loop (n - 1) (colI res kappa m n v f g (n - 1) X) fun k acc =>
    add (mul T acc) (colI res kappa m n v f g (n - 2 - k) X)

/-- An interval of the grid point `len k / N`. -/
def gridI (len : Float) (N k : UInt64) : Interval :=
  div (mul (point len) (point k.toFloat)) (point N.toFloat)

/-- The interval from the lower end of `a` to the upper end of `b`. -/
def hull (a b : Interval) : Interval :=
  if a.status == 0 && b.status == 0 then make a.lo b.hi else rejected

/-- Cell `k` of the `N` cells of `[0, len]`. -/
def cellI (len : Float) (N k : UInt64) : Interval := hull (gridI len N k) (gridI len N (k + 1))

/-- The larger of the magnitudes of the ends of `I`, which bounds every point of `I`. -/
def mag (I : Interval) : Float := fmax (-I.lo) I.hi

/-- The running maximum of magnitudes, with a flag that an interval was rejected. -/
def absorb (s : Bool × Float) (I : Interval) : Bool × Float :=
  if s.1 && I.status == 0 then (true, fmax s.2 (mag I)) else (false, s.2)

/-- The running maximum with the smaller of the magnitudes of two intervals of the same values. -/
def absorb2 (s : Bool × Float) (I J : Interval) : Bool × Float :=
  if s.1 && I.status == 0 && J.status == 0 then (true, fmax s.2 (fmin (mag I) (mag J)))
  else (false, s.2)

/-- The largest magnitude of the residual over the `nx nt` cells, each the smaller of the two
orders of evaluation. -/
def residualScan (kappa len horizon : Float) (m n nx nt : UInt64) (v f g : Array Float) :
    Bool × Float :=
  LeanExe.loop nx (true, 0.0) fun a s =>
    let X := cellI len nx a
    LeanExe.loop nt s fun b s' =>
      let T := cellI horizon nt b
      absorb2 s' (boxI true kappa m n v f g X T) (boxC true kappa m n v f g X T)

/-- The largest magnitude of `v - g` over the `nx` cells of the bottom `t = 0`. -/
def bottomScan (kappa len : Float) (m n nx : UInt64) (v f g : Array Float) : Bool × Float :=
  LeanExe.loop nx (true, 0.0) fun a s =>
    absorb s (boxI false kappa m n v f g (cellI len nx a) (point 0.0))

/-- The largest magnitude of `v - g` over the `nt` cells of the sides `x = 0` and `x = len`,
evaluated by columns. -/
def sideScan (kappa len horizon : Float) (m n nt : UInt64) (v f g : Array Float) : Bool × Float :=
  LeanExe.loop nt (true, 0.0) fun b s =>
    let T := cellI horizon nt b
    absorb (absorb s (boxC false kappa m n v f g (point 0.0) T))
      (boxC false kappa m n v f g (point len) T)

/-- The checker.  For valid input it bounds the residual by `ε`, `v - g` by `δ₀` on the bottom
and `δ_b` on the sides, and the solution error by an upper end of `max(δ₀, δ_b) + ε c`, where `c`
is the smaller of `T` and an upper end of `L² / (8κ)`, or `T` when that interval overflows, and
compares the last with `tol`. -/
def heatCheck (kappa len horizon tol : Float) (m n nx nt : UInt64) (v f g : Array Float) :
    Result :=
  if valid kappa len horizon tol m n nx nt v f g then
    let r := residualScan kappa len horizon m n nx nt v f g
    let b := bottomScan kappa len m n nx v f g
    let s := sideScan kappa len horizon m n nt v f g
    let q := div (mul (point len) (point len)) (mul (point 8.0) (point kappa))
    let c := if q.status == 0 then fmin horizon q.hi else horizon
    let B := add (point (fmax b.2 s.2)) (mul (point r.2) (point c))
    if r.1 && b.1 && s.1 && B.status == 0 then
      if B.hi ≤ tol then ⟨0, r.2, b.2, s.2, B.hi⟩ else ⟨2, r.2, b.2, s.2, B.hi⟩
    else ⟨3, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

end Library.Numerics.Heat
