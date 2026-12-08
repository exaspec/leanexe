module

public import Library.Numerics.KuramotoSivashinsky.Program
public import TestSupport.Host

@[expose] public section

/-! The cases of the module `ks`: each line calls `ksCheck` with `L`, `T`, `tol`, the counts `K`,
`n`, `nx`, `nt`, and the arrays `v`, `f`, `u0`, and the expected result is native Lean's
`status resid init growth bound`.  The inputs hold the solution `1 + t/2` with a candidate that
drifts in time on short and long horizons, the constant solution with a candidate perturbed by a
sine on several meshes and periods, a candidate with a cosine and a time-dependent amplitude, a
source, a slope whose factor `exp (λ T)` is about `10^87` and one whose factor overflows, zeros of
both signs and subnormal coefficients, an overflow of the residual, and each kind of invalid
input. -/

namespace TestSupport.KuramotoSivashinsky.Cases

open TestSupport.Host Library.Numerics.KuramotoSivashinsky

/-- One input of `ksCheck`. -/
structure Input where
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
  ksCheck c.len c.horizon c.tol c.K c.n c.nx c.nt c.v.toArray c.f.toArray c.u0.toArray

def zeros (k : Nat) : List Float := List.replicate k 0.0

/-- The word nearest `2π`. -/
def twoPi : Float := 6.283185307179586

/-- `u = 1 + t/2` with `f = 1/2`, and the candidate `1 + (1/2 + q) t` on `L = 1`. -/
def drift (q horizon tol : Float) (nt : UInt64) : Input :=
  ⟨1.0, horizon, tol, 1, 2, 1, nt, [1.0, 0.5 + q, 0.0, 0.0], [0.5, 0.0, 0.0, 0.0], [1.0, 0.0]⟩

/-- `u = 1` with `f = 0`, and the candidate `1 + q sin(2πx/L)` on `nx × nt` cells. -/
def bump (len q tol : Float) (nx nt : UInt64) : Input :=
  ⟨len, 1.0, tol, 2, 1, nx, nt, [1.0, 0.0, 0.0, q], zeros 4, [1.0, 0.0, 0.0, 0.0]⟩

def inputs : List Input :=
  [drift 0.00390625 1.0 0.0078125 1, drift 0.00390625 1.0 0.0078125 4,
    drift (-0.0009765625) 4.0 0.01 2, drift 0.00390625 64.0 1.0 1, drift 0.00390625 64.0 1.0 16,
    drift 0.0 1.0 0.0 1,
    bump twoPi 0.00390625 0.25 1 1, bump twoPi 0.00390625 0.03125 16 4, bump 1.0 0.00390625 1.0 8 2,
    bump twoPi (-0.0) 0.1 2 2,
    -- a cosine mode with amplitude `(1 - t)/16` on `L = 8`, `T = 0.5`, `u0 = 1 + cos/16`
    ⟨8.0, 0.5, 1.0, 2, 2, 4, 2, [1.0, 0.0, 0.0, 0.0, 0.0625, -0.0625, 0.0, 0.0], zeros 8,
      [1.0, 0.0, 0.0625, 0.0]⟩,
    -- a source `sin(πx/2)` with `L = 4`
    ⟨4.0, 0.25, 1.0, 2, 1, 4, 2, [0.0, 0.0, 0.0, 0.125], [0.0, 0.0, 0.0, 1.0],
      [0.0, 0.0, 0.0, 0.125]⟩,
    -- zeros of both signs and subnormal coefficients
    ⟨twoPi, 0.25, 1.0, 2, 1, 2, 1, [5e-324, -0.0, -0.0, 5e-324], zeros 4, zeros 4⟩,
    -- a slope of 64 π on one slab of `T = 1`: the factor `exp (λ T)` is about `10^87`
    ⟨1.0, 1.0, 1.0, 2, 1, 2, 1, [0.0, 0.0, 0.0, 64.0], zeros 4, [0.0, 0.0, 0.0, 64.0]⟩,
    -- a slope of 512 π: `exp (λ T)` overflows and the status is 3
    ⟨1.0, 1.0, 1.0, 2, 1, 2, 1, [0.0, 0.0, 0.0, 512.0], zeros 4, [0.0, 0.0, 0.0, 512.0]⟩,
    -- overflow of the residual
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 1, [0.0, 0.0, 0.0, 1e300], zeros 4, zeros 4⟩,
    -- invalid input: status 1
    ⟨0.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨-1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨nan, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨1.0, -0.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨1.0, inf, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨1.0, 1.0, nan, 2, 1, 1, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 0, 1, 1, 1, [], [], []⟩,
    ⟨1.0, 1.0, 1.0, 2, 0, 1, 1, [], [], zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 4097, 1, 1, 1, [], [], []⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 0, 1, zeros 4, zeros 4, zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 65537, zeros 4, zeros 4, zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 3, zeros 4, zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 5, zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, zeros 3⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 1, [0.0, nan, 0.0, 0.0], zeros 4, zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, [inf, 0.0, 0.0, 0.0], zeros 4⟩,
    ⟨1.0, 1.0, 1.0, 2, 1, 1, 1, zeros 4, zeros 4, [0.0, 0.0, -inf, 0.0]⟩,
    ⟨1.0, 1.0, 1.0, 4294967296, 4294967296, 1, 1, [], [], []⟩]

def args (c : Input) : List String :=
  [fl c.len, fl c.horizon, fl c.tol, u c.K, u c.n, u c.nx, u c.nt, arrF c.v, arrF c.f, arrF c.u0]

def result (r : Result) : String :=
  s!"{r.status} {r.resid.toBits} {r.init.toBits} {r.growth.toBits} {r.bound.toBits}"

/-- The case lines of the module `ks`. -/
def lines : IO Unit :=
  for c in inputs do
    line "ks" "ksCheck" "list:i64,f64,f64,f64,f64" (args c) s!"{result (run c)}|3|3"

end TestSupport.KuramotoSivashinsky.Cases
