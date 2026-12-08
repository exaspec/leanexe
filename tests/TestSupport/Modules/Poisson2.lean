module

public import Library.Numerics.Poisson.Rectangle.Checker.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the two-dimensional Poisson checker, and the
case lines that native Lean computes for them. -/

namespace Library.Numerics.Poisson.Rectangle.Checker.Cases

open TestSupport.Host
open Library.Numerics.Poisson.Checker (Report)

/-- The nodes `k L / n` for `k` from 0 to `n`, with the last node `L` itself. -/
def grid (L : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun k =>
    if k == n then L else k.toUInt64.toFloat * L / n.toUInt64.toFloat

/-- The coefficients `(1 + q) x (1 - x) y (1 - y)` with `n = 3`. -/
def bump (s : Float) : List Float := [0.0, 0.0, 0.0, 0.0, s, -s, 0.0, -s, s]

/-- The forcing `2 [x (1 - x) + y (1 - y)]` with `n = 3`. -/
def forcing : List Float := [0.0, 2.0, -2.0, 2.0, 0.0, 0.0, -2.0, 0.0, 0.0]

def zeros (k : Nat) : List Float := List.replicate k 0.0

/-- A case: the coefficients of the forcing, the candidate, and the boundary data, the meshes,
`n`, `Lx`, `Ly`, and the tolerance. -/
structure Case where
  a : List Float
  v : List Float
  g : List Float
  x : List Float
  y : List Float
  n : UInt64
  Lx : Float
  Ly : Float
  tol : Float

/-- The unit-square example with the candidate `s u`, `k` cells per side, and the tolerance. -/
def ex (s tol : Float) (k : Nat) : Case :=
  ⟨forcing, bump s, zeros 9, grid 1.0 k, grid 1.0 k, 3, 1.0, 1.0, tol⟩

/-- The example with `q = 1/8`, with the given meshes, `n`, sides, and tolerance. -/
def bad (x y : List Float) (n : UInt64) (Lx Ly tol : Float) : Case :=
  ⟨forcing, bump 1.125, zeros 9, x, y, n, Lx, Ly, tol⟩

/-- The harmonic data `x² - y² + x y / 2 + 1` and a candidate off them by `x y (1 - y) / 64`. -/
def harmonic : List Float := [1.0, 0.0, -1.0, 0.0, 0.5, 0.0, 1.0, 0.0, 0.0]
def harmonicV : List Float := [1.0, 0.0, -1.0, 0.0, 0.515625, -0.015625, 1.0, 0.0, 0.0]

def examples : List Case :=
  [ex 1.125 0.0313 1, ex 1.125 0.0313 2, ex 1.125 0.03125 2, ex 1.125 0.0313 8,
    ex 0.875 0.0313 4, ex 1.0 0.0 1, ex 1.0 0.0 3, ex 4.0 0.75 4,
    ⟨forcing, [0.0625, 0.0, 0.0, 0.0, 1.0, -1.0, 0.0, -1.0, 1.0], zeros 9, grid 1.0 4,
      grid 1.0 4, 3, 1.0, 1.0, 0.0626⟩,
    ⟨zeros 9, harmonicV, harmonic, grid 2.0 4, grid 1.0 2, 3, 2.0, 1.0, 0.1⟩,
    ⟨[2.0], [1.0], [0.5], grid 1.0 1, grid 2.0 2, 1, 1.0, 2.0, 1.0⟩]

def edges : List Case :=
  [⟨[], [], [], [-0.0, 1.0], [0.0, 1.0], 0, 1.0, 1.0, 0.0⟩,
    bad [0.0, 0.5, 0.5, 1.0] [0.0, 1.0, 1.0] 3 1.0 1.0 0.1,
    ⟨[5e-324, 5e-324, 5e-324, 5e-324], [5e-324, 0.0, 0.0, -5e-324], zeros 4, grid 1.0 2,
      grid 1.0 2, 2, 1.0, 1.0, 1.0⟩,
    ⟨forcing, bump 1e300, zeros 9, grid 1.0 2, grid 1.0 2, 3, 1.0, 1.0, 1.0⟩,
    ⟨forcing, bump 1.0, zeros 9, grid 1e160 2, grid 1e160 2, 3, 1e160, 1e160, 1.0⟩,
    ⟨[0.0], [0.0], [0.0], [0.0, 1e160], [0.0, 1e160], 1, 1e160, 1e160, 1.0⟩]

def invalid : List Case :=
  [bad (grid 1.0 4) (grid 1.0 4) 3 0.0 1.0 1.0, bad (grid 1.0 4) (grid 1.0 4) 3 1.0 (-1.0) 1.0,
    bad (grid 1.0 4) (grid 1.0 4) 3 nan 1.0 1.0, bad (grid 1.0 4) (grid 1.0 4) 3 1.0 inf 1.0,
    bad (grid 1.0 4) (grid 1.0 4) 3 1.0 1.0 nan, bad (grid 1.0 4) (grid 1.0 4) 2 1.0 1.0 1.0,
    bad (grid 1.0 4) (grid 1.0 4) 4 1.0 1.0 1.0,
    ⟨[], [], [], grid 1.0 2, grid 1.0 2, 4294967296, 1.0, 1.0, 1.0⟩,
    ⟨[], [], [], grid 1.0 2, grid 1.0 2, 65537, 1.0, 1.0, 1.0⟩,
    bad [0.25, 0.5, 1.0] (grid 1.0 4) 3 1.0 1.0 1.0, bad (grid 1.0 4) [0.0, 0.75, 0.5, 1.0] 3 1.0 1.0 1.0,
    bad [0.0] (grid 1.0 4) 3 1.0 1.0 1.0, bad (grid 1.0 4) [] 3 1.0 1.0 1.0,
    bad [0.0, nan, 1.0] (grid 1.0 4) 3 1.0 1.0 1.0,
    bad (grid 1.0 4) [0.0, 0.5, 0.9999999999999999] 3 1.0 1.0 1.0,
    ⟨nan :: forcing.tail, bump 1.125, zeros 9, grid 1.0 4, grid 1.0 4, 3, 1.0, 1.0, 1.0⟩,
    ⟨forcing, [0.0, inf] ++ zeros 7, zeros 9, grid 1.0 4, grid 1.0 4, 3, 1.0, 1.0, 1.0⟩,
    ⟨forcing, bump 1.125, zeros 8 ++ [nan], grid 1.0 4, grid 1.0 4, 3, 1.0, 1.0, 1.0⟩]

/-- The cases: the unit-square example with `q = 1/8` on meshes of 1, 2, and 8 cells per side
and with `q = -1/8` on 4, at tolerances above and exactly at `|q|/4`, the exact solution, a
larger `q`, a constant shift, harmonic boundary data on `[0, 2] × [0, 1]`, and constants with
`n = 1`; `n = 0` with signed zeros, zero-width cells, subnormal coefficients, an overflowing
candidate, an overflowing square, and the zero problem on `[0, 10^160]²`; and invalid input, `n`
with `n² = 2^64` among it. -/
def cases : List Case := examples ++ edges ++ invalid

def repOut (r : Report) : String :=
  s!"{r.status} {r.bound.toBits} {r.residual.toBits} {r.boundary.toBits}"

/-- The blocks that a call leaves allocated and the most it allocates: the host's five arrays,
and on valid input the arrays of the residual's and of the boundary difference's coefficients. -/
def stats (c : Case) : String :=
  if inputOk2 c.a.toArray c.v.toArray c.g.toArray c.x.toArray c.y.toArray c.n c.Lx c.Ly c.tol then
    "|5|7"
  else "|5|5"

/-- The case lines of the module `libpoisson2`. -/
def lines : IO Unit := do
  for c in cases do
    let r := poissonCheck2 c.a.toArray c.v.toArray c.g.toArray c.x.toArray c.y.toArray c.n c.Lx
      c.Ly c.tol
    line "libpoisson2" "poissonCheck2" "list:i64,f64,f64,f64"
      [arrF c.a, arrF c.v, arrF c.g, arrF c.x, arrF c.y, u c.n, fl c.Lx, fl c.Ly, fl c.tol]
      s!"{repOut r}{stats c}"

end Library.Numerics.Poisson.Rectangle.Checker.Cases
