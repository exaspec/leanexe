module

public import Library.Numerics.Burgers.Budget
public import TestSupport.Host

@[expose] public section

/-! Original calls to `burgersCheck` and budgeted calls below, at and above the reservation.
The inputs are `ν`, `L`, `T`, `tol`, the counts `K`, `n`, `nx`, `nt`, the optional budget and the
arrays `v`, `f`, `u0`. Admitted calls must return native Lean's `status resid init growth bound`.  The inputs hold the solution `1 + t/2` with a candidate
that drifts in time, the constant solution with a candidate perturbed by a sine on several meshes,
a candidate with a cosine and a time-dependent amplitude, a source, a slope whose factor
`exp (γ T)` is about `10^87` and one whose factor overflows, a subnormal viscosity with zeros of
both signs and subnormal coefficients, an overflow, and each kind of invalid input. -/

namespace TestSupport.Burgers.Cases

open TestSupport.Host Library.Numerics.Burgers

/-- One input of `burgersCheck`. -/
structure Input where
  nu : Float
  len : Float
  horizon : Float
  tol : Float
  K : UInt64
  n : UInt64
  nx : UInt64
  nt : UInt64
  v : List Float
  f : List Float
  u0 : List Float

def run (c : Input) : Result :=
  burgersCheck c.nu c.len c.horizon c.tol c.K c.n c.nx c.nt c.v.toArray c.f.toArray c.u0.toArray

def zeros (k : Nat) : List Float := List.replicate k 0.0

/-- `u = 1 + t/2` with `f = 1/2`, and the candidate `1 + (1/2 + q) t`. -/
def drift (q tol : Float) (nt : UInt64) : Input :=
  ⟨0.5, 1.0, 1.0, tol, 1, 2, 1, nt, [1.0, 0.5 + q, 0.0, 0.0], [0.5, 0.0, 0.0, 0.0], [1.0, 0.0]⟩

/-- `u = 1` with `f = 0`, and the candidate `1 + q sin(2πx)` on `nx × nt` cells. -/
def bump (q tol : Float) (nx nt : UInt64) : Input :=
  ⟨0.5, 1.0, 1.0, tol, 2, 1, nx, nt, [1.0, 0.0, 0.0, q], zeros 4, [1.0, 0.0, 0.0, 0.0]⟩

def inputs : List Input :=
  [drift 0.00390625 0.0078125 1, drift 0.00390625 0.0078125 4, drift (-0.00390625) 0.001 2,
    drift 0.0 0.0 1,
    bump 0.00390625 0.5 1 1, bump 0.00390625 0.5 4 2, bump 0.00390625 0.1 8 2,
    bump (-0.0) 0.1 2 2,
    -- a cosine mode with amplitude `(1 - t)/16` on `L = 2`, `T = 0.5`, `ν = 0.1`, `u0 = 1 + cos/16`
    ⟨0.1, 2.0, 0.5, 1.0, 2, 2, 4, 2, [1.0, 0.0, 0.0, 0.0, 0.0625, -0.0625, 0.0, 0.0], zeros 8,
      [1.0, 0.0, 0.0625, 0.0]⟩,
    -- a source `sin(πx)` with `L = 2`
    ⟨0.25, 2.0, 0.25, 1.0, 2, 1, 4, 2, [0.0, 0.0, 0.0, 0.125], [0.0, 0.0, 0.0, 1.0],
      [0.0, 0.0, 0.0, 0.125]⟩,
    -- a subnormal viscosity, and subnormal and signed-zero coefficients
    ⟨5e-324, 1.0, 0.25, 1.0, 2, 1, 2, 1, [5e-324, -0.0, -0.0, 5e-324], zeros 4, zeros 4⟩,
    -- a slope of 64 π on one slab of `T = 1`: the factor `exp (γ T)` is about `10^87`
    ⟨0.01, 1.0, 1.0, 1.0, 2, 1, 2, 1, [0.0, 0.0, 0.0, 64.0], zeros 4, [0.0, 0.0, 0.0, 64.0]⟩,
    -- a slope of 512 π: `exp (γ T)` overflows and the status is 3
    ⟨0.01, 1.0, 1.0, 1.0, 2, 1, 2, 1, [0.0, 0.0, 0.0, 512.0], zeros 4, [0.0, 0.0, 0.0, 512.0]⟩,
    -- overflow
    ⟨1.0, 1.0, 1.0, 1.0, 2, 1, 1, 1, [0.0, 0.0, 0.0, 1e300], zeros 4, zeros 4⟩,
    -- invalid input: status 1
    ⟨-1.0, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨0.0, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨-0.0, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨nan, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨0.5, 0.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨0.5, 1.0, -0.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨0.5, 1.0, 1.0, inf, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 0, 1, 1, 1, [], [], []⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 0, 1, 1, [], [], zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 4097, 1, 1, 1, [], [], []⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 0, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 1, 65537, zeros 4, zeros 4, zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 3, zeros 4, zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 5, zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 3⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 1, 1, [0.0, nan, 0.0, 0.0], zeros 4, zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, [inf, 0.0, 0.0, 0.0], zeros 4⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, [0.0, 0.0, -inf, 0.0]⟩,
    ⟨0.5, 1.0, 1.0, 1.0, 4294967296, 4294967296, 1, 1, [], [], []⟩]

def args (c : Input) : List String :=
  [fl c.nu, fl c.len, fl c.horizon, fl c.tol, u c.K, u c.n, u c.nx, u c.nt, arrF c.v, arrF c.f,
    arrF c.u0]

def result (r : Result) : String :=
  s!"{r.status} {r.resid.toBits} {r.init.toBits} {r.growth.toBits} {r.bound.toBits}"

/-- The case lines of the module `burgers`. -/
def lines : IO Unit := do
  for c in inputs do
    line "burgers" "burgersCheck" "list:i64,f64,f64,f64,f64" (args c) s!"{result (run c)}|3|3"
    let budget := if budgetDimensions c.K c.n c.nx c.nt then budgetCost c.K c.n c.nx c.nt else 0
    let a := args c
    for b in [budget, budget + 1] do
      line "burgers" "burgersCheckBudget" "list:i64,f64,f64,f64,f64"
        (a.take 8 ++ [u b] ++ a.drop 8) s!"{result (run c)}|3|3"
    if budget != 0 then
      line "burgers" "burgersCheckBudget" "list:i64,f64,f64,f64,f64"
        (a.take 8 ++ [u (budget - 1)] ++ a.drop 8) "4 0 0 0 0|3|3"
  let largest := bump 0.0 1.0 65536 65536
  let a := args largest
  line "burgers" "burgersCheckBudget" "list:i64,f64,f64,f64,f64"
    (a.take 8 ++ [u (budgetCost 2 1 65536 65536 - 1)] ++ a.drop 8) "4 0 0 0 0|3|3"

end TestSupport.Burgers.Cases
