module

public import Library.Numerics.Poisson.Checker.Program

@[expose] public section

/-!
A checker of bivariate polynomial candidates for the Dirichlet problem `-Δu = a` in the rectangle
`(0, Lx) × (0, Ly)` with `u = g` on its boundary, where `a` and `g` are bivariate polynomials.  A
polynomial of degree below `n` in each variable is an array of `n²` coefficients, the coefficient of
`xⁱ yʲ` at index `i n + j`.  The checker encloses the coefficients of the residual
`r = -v_xx - v_yy - a` of the candidate `v` and of the boundary difference `v - g`, evaluates `r` on
every box `[x_i, x_{i+1}] × [y_j, y_{j+1}]` of the mesh by Horner's rule in `y` and then in `x` in
interval arithmetic, and `v - g` on the cells of the four edges, bounds both with the cell family's
`slope`, and returns `δ + min(Lx, Ly)² ε / 8` rounded upward with the one-dimensional checker's
`finish`.  The statuses are those of the one-dimensional checker: 0 for a bound at most the
tolerance, 1 for invalid input, 2 for a bound above the tolerance, and 3 for an overflow.
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells
open Library.Numerics.Poisson.Checker (Report finish coeffsOk meshOk)

/-- Coefficient `(i, j)` of an array of `n²` coefficients, 0 outside `i < n` and `j < n`. -/
def coeff2 (c : Array Float) (n i j : UInt64) : Float :=
  if i < n then if j < n then c[(i * n + j).toNat]! else 0.0 else 0.0

/-- An interval of the residual's coefficient of `xⁱ yʲ`, `i = k / n` and `j = k % n`:
`-((i + 2) (i + 1) v_{i+2,j} + (j + 2) (j + 1) v_{i,j+2} + a_{ij})`, with each factor
`(m + 2) (m + 1)` the interval product of two exact conversions. -/
def resCoeff2 (a v : Array Float) (n k : UInt64) : Interval :=
  let i := k / n
  let j := k % n
  neg (add (add
    (mul (mul (point (i + 2).toFloat) (point (i + 1).toFloat)) (point (coeff2 v n (i + 2) j)))
    (mul (mul (point (j + 2).toFloat) (point (j + 1).toFloat)) (point (coeff2 v n i (j + 2)))))
    (point (coeff2 a n i j)))

/-- An interval of the coefficient of `xⁱ yʲ` of `v - g`, `i = k / n` and `j = k % n`. -/
def diffCoeff2 (v g : Array Float) (n k : UInt64) : Interval :=
  sub (point (coeff2 v n (k / n) (k % n))) (point (coeff2 g n (k / n) (k % n)))

/-- Horner's rule in `y` over row `i`: an interval of `Σ_j C[i n + j] yʲ` for `y` in `Y`. -/
def rowI (C : Array Interval) (n i : UInt64) (Y : Interval) : Interval :=
  LeanExe.loop (n - 1) C[(i * n + (n - 1)).toNat]! fun k p =>
    add (mul Y p) C[(i * n + (n - 2 - k)).toNat]!

/-- Horner's rule in `x` over the rows: an interval of `Σᵢ Σⱼ C[i n + j] xⁱ yʲ` on `X × Y`;
rejected when `X` or `Y` is rejected. -/
def horner2 (C : Array Interval) (n : UInt64) (X Y : Interval) : Interval :=
  if X.status == 0 && Y.status == 0 then
    if n == 0 then point 0.0
    else LeanExe.loop (n - 1) (rowI C n (n - 1) Y) fun k q =>
      add (mul X q) (rowI C n (n - 2 - k) Y)
  else rejected

/-- Horner's rule in `x` over column `j`: an interval of `Σᵢ C[i n + j] xⁱ` for `x` in `X`. -/
def colI (C : Array Interval) (n j : UInt64) (X : Interval) : Interval :=
  LeanExe.loop (n - 1) C[((n - 1) * n + j).toNat]! fun k p =>
    add (mul X p) C[((n - 2 - k) * n + j).toNat]!

/-- Horner's rule in `y` over the columns: an interval of `Σᵢ Σⱼ C[i n + j] xⁱ yʲ` on `X × Y`,
evaluated in `x` first, which keeps the cancellations of a point `X`; rejected when `X` or `Y` is
rejected. -/
def horner2T (C : Array Interval) (n : UInt64) (X Y : Interval) : Interval :=
  if X.status == 0 && Y.status == 0 then
    if n == 0 then point 0.0
    else LeanExe.loop (n - 1) (colI C n (n - 1) X) fun k q =>
      add (mul Y q) (colI C n (n - 2 - k) X)
  else rejected

/-- The largest slope bound of the residual over the boxes of the mesh, with a flag that every
box's interval was accepted. -/
def interiorBound (R : Array Interval) (n : UInt64) (x y : Array Float) : Bool × Float :=
  let cx := x.size.toUInt64 - 1
  let cy := y.size.toUInt64 - 1
  LeanExe.loop (cx * cy) (true, 0.0) fun k acc =>
    let s := slope (horner2 R n (make x[(k / cy).toNat]! x[(k / cy + 1).toNat]!)
      (make y[(k % cy).toNat]! y[(k % cy + 1).toNat]!))
    (acc.1 && 0.0 ≤ s, fmax acc.2 s)

/-- The largest slope bound of the boundary difference over the cells of the four edges, with a
flag that every interval was accepted: `x = 0` and `x = Lx` over the cells of `y`, evaluated in `x`
first, and `y = 0` and `y = Ly` over the cells of `x`, evaluated in `y` first. -/
def edgeBound (D : Array Interval) (n : UInt64) (x y : Array Float) (Lx Ly : Float) :
    Bool × Float :=
  let cx := x.size.toUInt64 - 1
  let cy := y.size.toUInt64 - 1
  let e := LeanExe.loop cy (true, 0.0) fun j acc =>
    let Y := make y[j.toNat]! y[(j + 1).toNat]!
    let s0 := slope (horner2T D n (point 0.0) Y)
    let s1 := slope (horner2T D n (point Lx) Y)
    (acc.1 && (0.0 ≤ s0 && 0.0 ≤ s1), fmax acc.2 (fmax s0 s1))
  LeanExe.loop cx e fun i acc =>
    let X := make x[i.toNat]! x[(i + 1).toNat]!
    let s0 := slope (horner2 D n X (point 0.0))
    let s1 := slope (horner2 D n X (point Ly))
    (acc.1 && (0.0 ≤ s0 && 0.0 ≤ s1), fmax acc.2 (fmax s0 s1))

/-- The input check: finite `Lx > 0` and `Ly > 0`, a finite tolerance, `n ≤ 2^16`, three arrays of
`n²` finite coefficients, and meshes of `[0, Lx]` and `[0, Ly]`. -/
def inputOk2 (a v g x y : Array Float) (n : UInt64) (Lx Ly tol : Float) : Bool :=
  finite Lx && 0.0 < Lx && finite Ly && 0.0 < Ly && finite tol && n ≤ 65536 &&
    a.size.toUInt64 == n * n && v.size.toUInt64 == n * n && g.size.toUInt64 == n * n &&
    coeffsOk a && coeffsOk v && coeffsOk g && meshOk x Lx && meshOk y Ly

/-- The checker.  It encloses the coefficients of the residual and of the boundary difference,
bounds the residual over every box and the difference over the cells of every edge, and returns
`finish` with `min(Lx, Ly)`; status 1 for invalid input and 3 when an interval is rejected. -/
def poissonCheck2 (a v g x y : Array Float) (n : UInt64) (Lx Ly tol : Float) : Report :=
  if inputOk2 a v g x y n Lx Ly tol then
    let R := LeanExe.build (n * n) fun k => resCoeff2 a v n k
    let D := LeanExe.build (n * n) fun k => diffCoeff2 v g n k
    let ri := interiorBound R n x y
    let be := edgeBound D n x y Lx Ly
    if ri.1 && be.1 then finish (fmin Lx Ly) tol ri.2 be.2 else ⟨3, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0⟩

end Library.Numerics.Poisson.Rectangle.Checker
