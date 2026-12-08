module

public import Library.Numerics.Helmholtz.Checker.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the Helmholtz checker, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Helmholtz.Checker.Cases

open TestSupport.Host
open Library.Numerics.Poisson.Checker (nodeI slopeOn)

/-- The nodes `k L / n` for `k` from 0 to `n`, with the last node `L` itself. -/
def grid (L : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun k =>
    if k == n then L else k.toUInt64.toFloat * L / n.toUInt64.toFloat

/-- The forcing `-u'' - κ² u` of `u = x² (1 - x)²` for `κ² = k2`. -/
def bumpForcing (k2 : Float) : List Float := [-2.0, 12.0, -12.0 - k2, 2.0 * k2, -k2]

/-- The candidate `s x² (1 - x)²`. -/
def bump (s : Float) : List Float := [0.0, 0.0, s, -2.0 * s, s]

/-- A case: the forcing's coefficients, the candidate's coefficients, the mesh, `κ`, `L`, and the
tolerance. -/
structure Case where
  a : List Float
  v : List Float
  x : List Float
  κ : Float
  L : Float
  tol : Float

/-- The example with `κ = 3` on `[0, 1]`, the candidate `s u`, `n` cells, and the tolerance. -/
def ex (s tol : Float) (n : Nat) : Case := ⟨bumpForcing 9.0, bump s, grid 1.0 n, 3.0, 1.0, tol⟩

def examples : List Case :=
  [ex 1.125 0.25 2, ex 1.125 0.2 2, ex 1.125 0.25 8, ex 1.0 0.0 1, ex 1.0 1e-12 4,
    ex 0.875 0.25 16, ex 4.0 10.0 4,
    ⟨bumpForcing 9.0, bump 1.0009765625, grid 1.0 8, 3.0, 1.0, 0.0009765625⟩,
    ⟨[-2.0, 12.0, -51.0625, 78.125, -39.0625], bump 1.0009765625, grid 1.0 8, 6.25, 1.0,
      0.001953125⟩,
    ⟨[1.0], [-0.1111111111111111], grid 1.0 4, 3.0, 1.0, 1e-3⟩,
    ⟨[1.0], [-0.1111111111111111, 0.125, -0.125], grid 1.0 4, 3.0, 1.0, 1.0⟩,
    ⟨[1.0], [-0.1111111111111111], grid 2.0 4, 3.0, 2.0, 1.0⟩]

def resonance : List Case :=
  [⟨[1.0], [-0.025330295910584444], grid 1.0 4, 6.283185307179586, 1.0, 1.0⟩,
    ⟨[1.0], [-0.025330295910584444], grid 1.0 4, 6.28, 1.0, 1.0⟩,
    ⟨[1.0], [-0.025330295910584444], grid 1.0 4, 6.2831, 1.0, 1.0⟩,
    ⟨[1.0], [-0.006332573977646111], grid 1.0 4, 12.566370614359172, 1.0, 1.0⟩,
    ⟨bumpForcing 39.4, bump 1.125, grid 1.0 8, 6.276942, 1.0, 1.0⟩]

def edges : List Case :=
  [⟨[], [], grid 1.0 1, 3.0, 1.0, 0.0⟩, ⟨[], [], [-0.0, 1.0], 3.0, 1.0, 0.0⟩,
    ⟨[1.0], [-0.1111111111111111], [0.0, 0.5, 0.5, 1.0], 3.0, 1.0, 1.0⟩,
    ⟨[5e-324], [5e-324, 0.0, -5e-324], grid 1.0 2, 3.0, 1.0, 1.0⟩,
    ⟨[1.0], [0.0, 1e300, -1e300], grid 1.0 2, 3.0, 1.0, 1.0⟩,
    ⟨[1.0], [-0.1111111111111111], grid 1e200 2, 3.0, 1e200, 1.0⟩,
    ⟨[1.0], [-1e-6], grid 1.0 2, 1000.0, 1.0, 1.0⟩]

def invalid : List Case :=
  [⟨[1.0], [0.0], grid 1.0 4, 0.0, 1.0, 1.0⟩, ⟨[1.0], [0.0], grid 1.0 4, -3.0, 1.0, 1.0⟩,
    ⟨[1.0], [0.0], grid 1.0 4, nan, 1.0, 1.0⟩, ⟨[1.0], [0.0], grid 1.0 4, inf, 1.0, 1.0⟩,
    ⟨[1.0], [0.0], grid 1.0 4, 3.0, 0.0, 1.0⟩, ⟨[1.0], [0.0], grid 1.0 4, 3.0, -1.0, 1.0⟩,
    ⟨[1.0], [0.0], grid 1.0 4, 3.0, 1.0, nan⟩, ⟨[nan], [0.0], grid 1.0 4, 3.0, 1.0, 1.0⟩,
    ⟨[1.0], [inf], grid 1.0 4, 3.0, 1.0, 1.0⟩, ⟨[1.0], [0.0], [0.25, 1.0], 3.0, 1.0, 1.0⟩,
    ⟨[1.0], [0.0], [0.0, 0.75, 0.5, 1.0], 3.0, 1.0, 1.0⟩, ⟨[1.0], [0.0], [0.0], 3.0, 1.0, 1.0⟩,
    ⟨[1.0], [0.0], [], 3.0, 1.0, 1.0⟩, ⟨[1.0], [0.0], [0.0, nan, 1.0], 3.0, 1.0, 1.0⟩,
    ⟨[1.0], [0.0], [0.0, 0.5, 0.9999999999999999], 3.0, 1.0, 1.0⟩]

/-- The cases: the example `u = x² (1 - x)²` with `κ = 3` and the candidates `s u` on 1 to 16
cells at several tolerances, the two kernel examples with `κ = 3` and `κ = 6.25`, the constant
forcing with its constant solution and a perturbation, and a period of 2; the resonances `κ = 2π`
and `4π` as words, where the checker returns status 4, and wave numbers just below `2π`; zero
polynomials with signed zeros, a zero-width cell, subnormal and huge coefficients, a huge period,
and a large `κ`; and invalid input. -/
def cases : List Case := examples ++ resonance ++ edges ++ invalid

def repOut (r : HReport) : String :=
  s!"{r.status} {r.bound.toBits} {r.residual.toBits} {r.jump0.toBits} {r.jump1.toBits} " ++
    s!"{r.gain.toBits}"

/-- The blocks that a call leaves allocated and the most it allocates: the host's three arrays,
and on valid input away from a resonance the residual's coefficients, the node intervals, the slope
bounds, the arrays of ends when every cell is accepted, and the candidate's points. -/
def stats (c : Case) : String :=
  let a := c.a.toArray
  let v := c.v.toArray
  let x := c.x.toArray
  if inputOkH a v x c.κ c.L c.tol then
    if 0.0 < sinGap Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi c.κ c.L
    then
      let R := LeanExe.build (helmSize a v) fun k =>
        helmCoeff a v (Library.Numerics.Interval.mul (Library.Numerics.Interval.point c.κ)
          (Library.Numerics.Interval.point c.κ)) k
      let n := x.size.toUInt64 - 1
      let nodes := LeanExe.build n fun i => nodeI R x[i.toNat]!
      let ms := LeanExe.build n fun i => slopeOn R x[i.toNat]! x[(i + 1).toNat]!
      if LeanExe.loop n true fun i ok =>
          ok && (nodes[i.toNat]!.status == 0 && 0.0 ≤ ms[i.toNat]!) then "|3|9" else "|3|7"
    else "|3|3"
  else "|3|3"

/-- The case lines of the module `libhelmholtz`. -/
def lines : IO Unit := do
  for c in cases do
    let r := helmholtzCheck c.a.toArray c.v.toArray c.x.toArray c.κ c.L c.tol
    line "libhelmholtz" "helmholtzCheck" "list:i64,f64,f64,f64,f64,f64"
      [arrF c.a, arrF c.v, arrF c.x, fl c.κ, fl c.L, fl c.tol]
      s!"{repOut r}{stats c}"

end Library.Numerics.Helmholtz.Checker.Cases
