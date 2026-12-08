module

public import Library.Numerics.Poisson.Checker.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the Poisson checker, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Poisson.Checker.Cases

open TestSupport.Host

/-- The nodes `k L / n` for `k` from 0 to `n`, with the last node `L` itself. -/
def grid (L : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun k =>
    if k == n then L else k.toUInt64.toFloat * L / n.toUInt64.toFloat

/-- The candidate `x (1 - x) + q x (1 - x)` for the solution `x (1 - x)` of `-u'' = 2`. -/
def scaled (q : Float) : List Float := [0.0, 1.0 + q, -(1.0 + q)]

/-- A case: the forcing's coefficients, the candidate's coefficients, the mesh, `L`, `g₀`, `g₁`,
and the tolerance. -/
structure Case where
  a : List Float
  v : List Float
  x : List Float
  L : Float
  g₀ : Float
  g₁ : Float
  tol : Float

/-- The case of the candidate `scaled q` for the forcing 2 with the tolerance and `n` cells of
`[0, 1]`. -/
def ex (q tol : Float) (n : Nat) : Case := ⟨[2.0], scaled q, grid 1.0 n, 1.0, 0.0, 0.0, tol⟩

/-- The candidate `x (1 - x) + q x (1 - x)` with `q = 1/8` and the forcing 2 on the mesh `x`, with
`L`, `g₀`, `g₁`, and the tolerance. -/
def bad (x : List Float) (L g₀ g₁ tol : Float) : Case := ⟨[2.0], scaled 0.125, x, L, g₀, g₁, tol⟩

/-- The candidate `-6t⁵ + 15t⁴ - 10t³ - t² + 2t`, whose residual for `a = 2` is
`120 t (t - 1/2) (t - 1)`, zero at the nodes 0, 1/2, and 1 and about 5.77 at its extremes. -/
def missed : List Float := [0.0, 2.0, -1.0, -10.0, 15.0, -6.0]

def examples : List Case :=
  [ex 0.125 0.0313 1, ex 0.125 0.03125 1, ex 0.125 0.0313 4, ex 0.125 0.0313 16,
    ex (-0.125) 0.0313 4, ex 0.0009765625 0.00025 8, ex 3.0 0.75 4, ex 3.0 0.751 4,
    ex 0.0 0.0 1, ex 0.0 1e-300 2]

def candidates : List Case :=
  [⟨[2.0], [0.0625, 1.0, -1.0], grid 1.0 4, 1.0, 0.0, 0.0, 0.0626⟩,
    ⟨[2.0], [0.0, 1.0, -1.0], grid 1.0 4, 1.0, -0.0625, 0.0625, 0.0626⟩,
    ⟨[2.0], [0.0, 0.5, -0.5], grid 1.0 4, 1.0, 0.0, 0.0, 0.2⟩,
    ⟨[2.0], [0.0, -1.0, 1.0], grid 1.0 4, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], missed, grid 1.0 2, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], missed, grid 1.0 64, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], missed, grid 1.0 1, 1.0, 0.0, 0.0, 2.0⟩,
    ⟨[2.0], missed, grid 1.0 256, 1.0, 0.0, 0.0, 2.0⟩,
    ⟨[2.0], scaled 0.5, grid 2.0 8, 2.0, 0.0, -1.0, 2.0⟩,
    ⟨[1.0, -3.0, 0.5], [0.25, -0.5, -0.5, 0.5, -0.03125], grid 3.0 32, 3.0, 0.25, -2.0, 10.0⟩]

def edges : List Case :=
  [⟨[], [], grid 1.0 1, 1.0, 0.0, 0.0, 0.0⟩,
    ⟨[], [], [-0.0, 1.0], 1.0, -0.0, 0.0, 0.0⟩,
    ⟨[2.0], scaled 0.125, [0.0, 0.5, 0.5, 1.0], 1.0, 0.0, 0.0, 0.0313⟩,
    ⟨[5e-324], [5e-324, 0.0, -5e-324], grid 1.0 2, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [0.0, 1e300, -1e300], grid 1.0 2, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [0.0, 1.0, -1.0, 1e200], grid 1e100 2, 1e100, 0.0, 0.0, 1.0⟩,
    ⟨[], [], [0.0, 1e160], 1e160, 0.0, 0.0, 1.0⟩]

def invalid : List Case :=
  [bad (grid 1.0 4) 0.0 0.0 0.0 1.0, bad (grid 1.0 4) (-1.0) 0.0 0.0 1.0,
    bad (grid 1.0 4) nan 0.0 0.0 1.0, bad [0.0, 0.5, 1.0] 2.0 0.0 0.0 1.0,
    bad [0.25, 0.5, 1.0] 1.0 0.0 0.0 1.0, bad [0.0, 0.75, 0.5, 1.0] 1.0 0.0 0.0 1.0,
    bad [0.0] 1.0 0.0 0.0 1.0, bad [] 1.0 0.0 0.0 1.0, bad [0.0, nan, 1.0] 1.0 0.0 0.0 1.0,
    ⟨[nan], scaled 0.125, grid 1.0 4, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [0.0, inf, -1.0], grid 1.0 4, 1.0, 0.0, 0.0, 1.0⟩,
    bad (grid 1.0 4) 1.0 inf 0.0 1.0, bad (grid 1.0 4) 1.0 0.0 nan 1.0,
    bad (grid 1.0 4) 1.0 0.0 0.0 nan, bad (grid 1.0 4) 1.0 0.0 0.0 inf,
    bad (grid 1.0 4) 1.0 0.0 0.0 (-1.0)]

/-- The cases: the candidate `scaled q` with dyadic `q` on meshes of 1, 2, 4, 8, and 16 cells, at
tolerances above and exactly at `|q|/4`; the exact solution; a constant shift; boundary values off
the candidate; a candidate of another forcing and one of the wrong sign; the residual that
vanishes at the nodes 0, 1/2, 1, on 2 and on 64 cells; a coarse and a fine mesh against one
tolerance; other lengths and forcings; zero polynomials, signed zeros, a zero-width cell,
subnormal and large coefficients, the zero problem on `[0, 10^160]`, whose `L²` alone would
overflow; and invalid input. -/
def cases : List Case := examples ++ candidates ++ edges ++ invalid

def repOut (r : Report) : String :=
  s!"{r.status} {r.bound.toBits} {r.residual.toBits} {r.boundary.toBits}"

/-- The blocks that a call leaves allocated and the most it allocates: the host's three arrays,
and on valid input the arrays of the residual's coefficients, the node intervals, and the slope
bounds, and the arrays of the ends when every cell is accepted. -/
def stats (a v x : Array Float) (L g₀ g₁ tol : Float) : String :=
  if inputOk a v x L g₀ g₁ tol then
    let n := x.size.toUInt64 - 1
    let R := LeanExe.build (residualSize a v) fun k => residualCoeff a v k
    let nodes := LeanExe.build n fun i => nodeI R x[i.toNat]!
    let ms := LeanExe.build n fun i => slopeOn R x[i.toNat]! x[(i + 1).toNat]!
    if LeanExe.loop n true fun i ok => ok && (nodes[i.toNat]!.status == 0 && 0.0 ≤ ms[i.toNat]!)
    then "|3|8" else "|3|6"
  else "|3|3"

/-- The case lines of the module `libpoisson`. -/
def lines : IO Unit := do
  for c in cases do
    let r := poissonCheck c.a.toArray c.v.toArray c.x.toArray c.L c.g₀ c.g₁ c.tol
    line "libpoisson" "poissonCheck" "list:i64,f64,f64,f64"
      [arrF c.a, arrF c.v, arrF c.x, fl c.L, fl c.g₀, fl c.g₁, fl c.tol]
      s!"{repOut r}{stats c.a.toArray c.v.toArray c.x.toArray c.L c.g₀ c.g₁ c.tol}"

end Library.Numerics.Poisson.Checker.Cases
