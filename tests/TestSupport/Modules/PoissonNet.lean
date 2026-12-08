module

public import Library.Numerics.Poisson.Network.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the network checker, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Poisson.Network.Cases

open TestSupport.Host

/-- The nodes `k L / n` for `k` from 0 to `n`, with the last node `L` itself. -/
def grid (L : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun k =>
    if k == n then L else k.toUInt64.toFloat * L / n.toUInt64.toFloat

/-- A case: the forcing's coefficients, the network's `c`, `w`, and `b`, the mesh, `d`, `L`, the
boundary values, and the tolerance. -/
structure Case where
  a : List Float
  c : List Float
  w : List Float
  b : List Float
  x : List Float
  d : Float
  L : Float
  g₀ : Float
  g₁ : Float
  tol : Float

def fitC : List Float := [-1.8896484375, -0.7138671875, 1.0595703125]
def fitW : List Float := [2.830078125, 1.8271484375, 1.732421875]
def fitB : List Float := [2.517578125, -2.287109375, 0.6796875]

/-- The fit of `x (1 - x)` for the forcing 2 on `n` cells at a tolerance. -/
def fit (n : Nat) (tol : Float) : Case :=
  ⟨[2.0], fitC, fitW, fitB, grid 1.0 n, 0.5396347045898438, 1.0, 0.0, 0.0, tol⟩

def examples : List Case :=
  [fit 1 1.0, fit 2 0.5, fit 4 0.25, fit 8 0.125, fit 8 0.1, fit 16 0.0625,
    ⟨[], [1.0, -1.0], [16.0, 16.0], [0.0, 0.0], grid 1.0 8, 0.0, 1.0, 0.0, 0.0, 0.0009765625⟩,
    ⟨[], [1.0, -1.0], [16.0, 16.0], [0.0, 0.0], grid 1.0 16, 0.0, 1.0, 0.0, 0.0, 100.0⟩,
    ⟨[], [1.0], [16.0], [0.0], grid 1.0 8, 0.0, 1.0, 0.0, 1.0, 100.0⟩,
    ⟨[2.0, -6.0], [0.5], [1.0], [-0.5], grid 2.0 4, 1.0, 2.0, 0.75, 1.25, 1.0⟩,
    ⟨[], [], [], [], grid 1.0 2, 0.25, 1.0, 0.25, 0.25, 0.0⟩,
    ⟨[1.0], [], [], [], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, 1.0⟩]

def edges : List Case :=
  [⟨[2.0], [1.0], [1000.0], [-500.0], grid 1.0 4, 0.0, 1.0, -1.0, 1.0, 1e9⟩,
    ⟨[2.0], [1.0], [1e200], [0.0], grid 1.0 2, 0.0, 1.0, 0.0, 1.0, 1.0⟩,
    ⟨[2.0], [1e300], [1.0], [0.0], grid 1.0 2, 0.0, 1.0, 0.0, 1.0, 1.0⟩,
    ⟨[2.0], [1e300, 1e300], [1.0, 1.0], [0.0, 0.0], grid 1.0 2, 0.0, 1.0, 0.0, 1.0, 1.0⟩,
    ⟨[5e-324], [5e-324], [5e-324], [-5e-324], grid 1.0 2, 5e-324, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[], [-0.0], [-0.0], [-0.0], [-0.0, 1.0], -0.0, 1.0, -0.0, 0.0, 0.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], [0.0, 0.5, 0.5, 1.0], 0.0, 1.0, 0.0, 1.0, 10.0⟩,
    ⟨[2.0], [0.25], [3.0], [-1.5], grid 1e10 2, 0.0, 1e10, 0.0, 0.0, 1.0⟩]

def invalid : List Case :=
  [⟨[2.0], [1.0], [1.0], [0.0], grid 1.0 2, 0.0, 0.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], grid 1.0 2, 0.0, -1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], grid 1.0 2, nan, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], grid 1.0 2, 0.0, 1.0, inf, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, nan⟩,
    ⟨[nan], [1.0], [1.0], [0.0], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [inf], [1.0], [0.0], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [nan], [0.0], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [-inf], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0, 2.0], [1.0], [0.0, 0.0], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0, 0.0], grid 1.0 2, 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], [0.25, 1.0], 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], [0.0, 0.75, 0.5, 1.0], 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], [0.0], 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], [], 0.0, 1.0, 0.0, 0.0, 1.0⟩,
    ⟨[2.0], [1.0], [1.0], [0.0], [0.0, 0.5, 0.9999999999999999], 0.0, 1.0, 0.0, 0.0, 1.0⟩]

/-- The cases: the fit of `x (1 - x)` on 1 to 16 cells at several tolerances, the cancelling pair
and a single steep neuron, a network on `[0, 2]` with boundary values, the network without neurons
and a constant forcing; a saturated neuron, an overflowing weight, coefficient, and sum, subnormal
parameters, signed zeros, a zero-width cell, and a long interval; and invalid input of each kind,
among it arrays of unequal lengths. -/
def cases : List Case := examples ++ edges ++ invalid

/-- The blocks that a call leaves allocated and the most it allocates: the host's five arrays, since
the call allocates nothing. -/
def stats (_ : Case) : String := "|5|5"

/-- The case lines of the module `libpoissonnet`. -/
def lines : IO Unit := do
  for c in cases do
    let r := poissonNetCheck c.a.toArray c.c.toArray c.w.toArray c.b.toArray c.x.toArray c.d c.L
      c.g₀ c.g₁ c.tol
    line "libpoissonnet" "poissonNetCheck" "list:i64,f64,f64,f64"
      [arrF c.a, arrF c.c, arrF c.w, arrF c.b, arrF c.x, fl c.d, fl c.L, fl c.g₀, fl c.g₁,
        fl c.tol]
      s!"{r.status} {r.bound.toBits} {r.residual.toBits} {r.boundary.toBits}{stats c}"

end Library.Numerics.Poisson.Network.Cases
