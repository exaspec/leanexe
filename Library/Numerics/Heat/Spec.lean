module

public import Library.Numerics.Heat.Stability
public import Library.Numerics.Heat.Program
public import CodeLib.IEEE64.Roundoff

@[expose] public section

/-!
The specification of the heat checker against Mathlib.  `bpoly m n c` is the polynomial
`Σ_{i<m} Σ_{j<n} c_{ij} x^i t^j` whose coefficient `c_{ij}` is the value of the word `c[i n + j]`,
and `residual κ m n v f` is `v_t - κ v_xx - f` with Mathlib's `deriv`.  `Valid` states valid input
without the program's functions, `Bounds` states the residual, boundary, and solution-error
bounds, and `Certifies` gives each status its meaning.
-/

namespace Library.Numerics.Heat

open CodeLib.IEEE64 (value Finite)
open Set

/-- The polynomial `Σ_{i<m} Σ_{j<n} c_{ij} x^i t^j`, with `c_{ij}` the value of the word
`c[i n + j]`. -/
noncomputable def bpoly (m n : ℕ) (c : Array Float) (x t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, value c[i * n + j]!.toBits * x ^ i * t ^ j

/-- The residual `v_t - κ v_xx - f` of the polynomials of `v` and `f`, with Mathlib's
derivatives. -/
noncomputable def residual (κ : ℝ) (m n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  deriv (fun s => bpoly m n v x s) t - κ * deriv (fun y => deriv (fun z => bpoly m n v z t) y) x -
    bpoly m n f x t

/-- Valid input of the checker: finite `κ`, `L`, `T`, and `tol`, with `κ`, `L`, and `T`
positive; `m`, `n`, `nx`, and `nt` between 1 and `2^16`; and arrays `v`, `f`, `g` of `m n` finite
words each. -/
def Valid (kappa len horizon tol : Float) (m n nx nt : UInt64) (v f g : Array Float) : Prop :=
  Finite kappa.toBits ∧ Finite len.toBits ∧ Finite horizon.toBits ∧ Finite tol.toBits ∧
    0 < value kappa.toBits ∧ 0 < value len.toBits ∧ 0 < value horizon.toBits ∧
    1 ≤ m.toNat ∧ m.toNat ≤ 2 ^ 16 ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 2 ^ 16 ∧
    1 ≤ nx.toNat ∧ nx.toNat ≤ 2 ^ 16 ∧ 1 ≤ nt.toNat ∧ nt.toNat ≤ 2 ^ 16 ∧
    v.size = m.toNat * n.toNat ∧ f.size = m.toNat * n.toNat ∧ g.size = m.toNat * n.toNat ∧
    (∀ w ∈ v, Finite w.toBits) ∧ (∀ w ∈ f, Finite w.toBits) ∧ (∀ w ∈ g, Finite w.toBits)

/-- The bounds of a certificate for the problem `u_t - κ u_xx = f` on `[0, L] × [0, T]` with
`u = g` on the parabolic boundary, where `f` and `g` are the polynomials of the arrays `f` and `g`,
and the candidate `v` is the polynomial of the array `v`: the residual is at most `ε` in
magnitude on the closed rectangle; `|v - g| ≤ δ0` on the bottom and `|v - g| ≤ δb` on the sides;
`max δ0 δb + ε min(T, L² / (8κ)) ≤ B`; and `|v - u| ≤ B` on the closed rectangle for every
classical solution `u`.  The last clause asserts no existence of a solution; `heat_unique` makes
a solution, when one exists, the only one. -/
def Bounds (κ L T : ℝ) (m n : ℕ) (v f g : Array Float) (ε δ0 δb B : ℝ) : Prop :=
  (∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, |residual κ m n v f x t| ≤ ε) ∧
    (∀ x ∈ Icc 0 L, |bpoly m n v x 0 - bpoly m n g x 0| ≤ δ0) ∧
    (∀ t ∈ Icc 0 T, |bpoly m n v 0 t - bpoly m n g 0 t| ≤ δb ∧
      |bpoly m n v L t - bpoly m n g L t| ≤ δb) ∧
    max δ0 δb + ε * min T (L ^ 2 / (8 * κ)) ≤ B ∧
    ∀ u, IsHeatSolution κ L T (bpoly m n f) (bpoly m n g) u →
      ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, |bpoly m n v x t - u x t| ≤ B

/-- The meaning of each status of `heatCheck` on its arguments.  The status is 0, 1, 2, or 3; it
is 1 exactly for invalid input; for 0 and 2 the four floats of the result are finite and `Bounds`
holds with their values, `ε = resid`, `δ0 = init`, `δb = side`, and `B = bound`; for 0 also
`B ≤ tol`, and for 2 `tol < B`.  Status 3 states only valid input, and the specification does
not limit when it occurs.  A negative `tol` is valid, and no `B` meets it. -/
def Certifies (kappa len horizon tol : Float) (m n nx nt : UInt64) (v f g : Array Float)
    (r : Result) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
    (r.status = 1 ↔ ¬ Valid kappa len horizon tol m n nx nt v f g) ∧
    ((r.status = 0 ∨ r.status = 2) →
      Finite r.resid.toBits ∧ Finite r.init.toBits ∧ Finite r.side.toBits ∧
        Finite r.bound.toBits ∧
        Bounds (value kappa.toBits) (value len.toBits) (value horizon.toBits) m.toNat n.toNat v f g
          (value r.resid.toBits) (value r.init.toBits) (value r.side.toBits)
          (value r.bound.toBits)) ∧
    (r.status = 0 → value r.bound.toBits ≤ value tol.toBits) ∧
    (r.status = 2 → value tol.toBits < value r.bound.toBits)

end Library.Numerics.Heat
