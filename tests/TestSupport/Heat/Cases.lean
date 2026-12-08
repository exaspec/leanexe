module

public import Library.Numerics.Heat.Program
public import TestSupport.Host

@[expose] public section

/-! The cases of the module `heat`: each line calls `heatCheck` with `κ`, `L`, `T`, `tol`, the
counts `m`, `n`, `nx`, `nt`, and the arrays `v`, `f`, `g`, and the expected result is native
Lean's `status resid init side bound`.  The inputs hold the known solution `x² + 2t` with the
candidate `x² + 2t + 2^-8 x (1 - x)` on several meshes and tolerances, the heat polynomial
`x³ + 6κxt` exactly and shifted, a solution with a source, a residual that vanishes at the grid
points of two cells, a long horizon with a small `κ`, coefficients of both zeros, subnormal and
large coefficients, a subnormal `κ` and a large `L` for which `L² / (8κ)` overflows, input that
overflows an interval operation, and each kind of invalid input. -/

namespace TestSupport.Heat.Cases

open TestSupport.Host Library.Numerics.Heat

/-- One input of `heatCheck`. -/
structure Input where
  kappa : Float
  len : Float
  horizon : Float
  tol : Float
  m : UInt64
  n : UInt64
  nx : UInt64
  nt : UInt64
  v : List Float
  f : List Float
  g : List Float

def run (c : Input) : Result :=
  heatCheck c.kappa c.len c.horizon c.tol c.m c.n c.nx c.nt c.v.toArray c.f.toArray c.g.toArray

def zeros (k : Nat) : List Float := List.replicate k 0.0

/-- `g = x² + 2t` and `v = g + 2^-8 x (1 - x)` with `m = 3`, `n = 2`, `κ = L = T = 1`. -/
def square (tol : Float) (nx nt : UInt64) : Input :=
  ⟨1.0, 1.0, 1.0, tol, 3, 2, nx, nt, [0.0, 2.0, 0.00390625, 0.0, 0.99609375, 0.0], zeros 6,
    [0.0, 2.0, 0.0, 0.0, 1.0, 0.0]⟩

/-- `x³ + 6κxt` with `κ = 0.5` on `[0, 2] × [0, 0.75]` (`m = 4`, `n = 2`): coefficients of `x t`
and `x³`, shifted by `c` in the candidate. -/
def cubic (c tol : Float) (nx nt : UInt64) : Input :=
  ⟨0.5, 2.0, 0.75, tol, 4, 2, nx, nt, [c, 0.0, 0.0, 3.0, 0.0, 0.0, 1.0, 0.0], zeros 8,
    [0.0, 0.0, 0.0, 3.0, 0.0, 0.0, 1.0, 0.0]⟩

/-- `u = x (1 - x)(1 + t)` with `κ = 1` and the source `f = x (1 - x) + 2 (1 + t)`, on
`[0, 1] × [0, 2]` (`m = 3`, `n = 2`), with the candidate `u + q t`. -/
def sourced (q tol : Float) (nx nt : UInt64) : Input :=
  ⟨1.0, 1.0, 2.0, tol, 3, 2, nx, nt, [0.0, q, 1.0, 1.0, -1.0, -1.0], [2.0, 2.0, 1.0, 0.0, -1.0, 0.0],
    [0.0, 0.0, 1.0, 1.0, -1.0, -1.0]⟩

/-- `v = w(x)` with `-w'' = x (2x - 1)(x - 1)/64`, a residual that vanishes at the grid points
`0`, `1/2`, and `1` of two cells, with `f = 0`, `g = 0`, `κ = 1`, `L = T = 1`. -/
def hidden (nx : UInt64) : Input :=
  ⟨1.0, 1.0, 1.0, 1.0, 6, 1, nx, 2,
    [0.0, 0.0, 0.0, -1.0 / 384.0, 1.0 / 256.0, -1.0 / 640.0], zeros 6, zeros 6⟩

/-- The candidate `c t x (1 - x)` with `c = 2^-12` for `f = 0` and `g = 0` over the horizon
`T = 64` with `κ = 2^-10` on `[0, 1]`, where `min(T, L² / (8κ)) = 64`: the residual
`c x (1 - x) + 2κ c t` stays below `0.375 c` while the error `c t x (1 - x)` reaches `16 c`. -/
def longHorizon (tol : Float) : Input :=
  ⟨0.0009765625, 1.0, 64.0, tol, 3, 2, 4, 8, [0.0, 0.0, 0.0, 0.000244140625, 0.0, -0.000244140625],
    zeros 6, zeros 6⟩

def inputs : List Input :=
  [square 0.0078125 1 1, square 0.0078125 4 4, square 0.0078125 16 8, square 0.001 4 4,
    square 0.0 1 1, square 1.0 2 3,
    cubic 0.0 0.001 1 1, cubic 0.0 0.001 4 4, cubic 0.0 0.0 4 4, cubic 0.25 0.5 4 4,
    cubic (-0.0) 0.001 2 2,
    sourced 0.0 0.001 3 3, sourced 0.0001220703125 0.001 3 3, sourced (-0.0001220703125) 1.0 8 2,
    hidden 2, hidden 16,
    longHorizon 0.01, longHorizon 0.004,
    -- subnormal and signed-zero coefficients, and a large exact coefficient
    ⟨1.0, 1.0, 1.0, 1.0, 2, 2, 2, 2, [5e-324, -0.0, 2.2250738585072014e-308, -5e-324], zeros 4,
      zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 1e300, 2, 2, 2, 2, [1e200, -1e200, 1e200, 0.0], zeros 4, zeros 4⟩,
    -- `L² / (8κ)` overflows and the program takes `T` in its place
    ⟨5e-324, 1.0, 1.0, 1.0, 1, 1, 1, 1, [1.0], [0.0], [1.0]⟩,
    ⟨1.0, 1e160, 1.0, 1.0, 1, 1, 2, 2, [1.0], [0.0], [1.0]⟩,
    -- an interval operation overflows: status 3
    ⟨1.0, 1e10, 1.0, 1.0, 2, 1, 1, 1, [0.0, 1e300], zeros 2, zeros 2⟩,
    ⟨1e300, 1.0, 1.0, 1.0, 3, 1, 1, 1, [0.0, 0.0, 1e300], zeros 3, zeros 3⟩,
    -- invalid input: status 1
    ⟨0.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, zeros 6, zeros 6⟩,
    ⟨-1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, zeros 6, zeros 6⟩,
    ⟨1.0, -0.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, zeros 6, zeros 6⟩,
    ⟨1.0, 1.0, nan, 1.0, 3, 2, 1, 1, zeros 6, zeros 6, zeros 6⟩,
    ⟨1.0, 1.0, 1.0, inf, 3, 2, 1, 1, zeros 6, zeros 6, zeros 6⟩,
    ⟨inf, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, zeros 6, zeros 6⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 0, 2, 1, 1, [], [], []⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 0, 1, 1, [], [], []⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 0, 1, zeros 6, zeros 6, zeros 6⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 1, 0, zeros 6, zeros 6, zeros 6⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 65537, 1, 1, 1, [], [], []⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 1, 1, 65537, 1, [0.0], [0.0], [0.0]⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 5, zeros 6, zeros 6⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, zeros 7, zeros 6⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, zeros 6, zeros 5⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, [0.0, 0.0, nan, 0.0, 0.0, 0.0], zeros 6, zeros 6⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, [0.0, inf, 0.0, 0.0, 0.0, 0.0], zeros 6⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 3, 2, 1, 1, zeros 6, zeros 6, [0.0, 0.0, 0.0, 0.0, 0.0, -inf]⟩,
    ⟨1.0, 1.0, 1.0, 1.0, 4294967296, 4294967296, 1, 1, [], [], []⟩]

def args (c : Input) : List String :=
  [fl c.kappa, fl c.len, fl c.horizon, fl c.tol, u c.m, u c.n, u c.nx, u c.nt, arrF c.v, arrF c.f,
    arrF c.g]

def result (r : Result) : String :=
  s!"{r.status} {r.resid.toBits} {r.init.toBits} {r.side.toBits} {r.bound.toBits}"

/-- The case lines of the module `heat`. -/
def lines : IO Unit :=
  for c in inputs do
    line "heat" "heatCheck" "list:i64,f64,f64,f64,f64" (args c) s!"{result (run c)}|3|3"

end TestSupport.Heat.Cases
