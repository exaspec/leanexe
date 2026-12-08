module

public import Library.Numerics.Burgers.Energy
public import Library.Numerics.Burgers.Program
public import CodeLib.IEEE64.Roundoff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
The specification of the Burgers checker against Mathlib.  `tpoly K n L c` is the trigonometric
polynomial `Σ_{k<K} Σ_{j<n} (c_{2k,j} cos(k ω x) + c_{2k+1,j} sin(k ω x)) tʲ` with `ω = 2π/L` and
`c_{i,j}` the value of the word `c[i n + j]`, `tpoly0 K L c` the polynomial
`Σ_{k<K} (c_{2k} cos(k ω x) + c_{2k+1} sin(k ω x))`, and `residual` is
`v_t + v v_x - ν v_xx - f` with Mathlib's `deriv`.  `Valid` states valid input, `Bounds` the
residual, initial, slope, and solution-error bounds, and `Certifies` the meaning of each status.
-/

namespace Library.Numerics.Burgers

open CodeLib.IEEE64 (value Finite)
open Set

/-- `ω = 2π / L`. -/
noncomputable def omega (L : ℝ) : ℝ := 2 * Real.pi / L

/-- `Σ_{k<K} Σ_{j<n} (c[2k n + j] cos(k ω x) + c[(2k + 1) n + j] sin(k ω x)) tʲ` with
`ω = 2π/L`. -/
noncomputable def tpoly (K n : ℕ) (L : ℝ) (c : Array Float) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range n,
    (value c[2 * k * n + j]!.toBits * Real.cos (k * omega L * x) +
      value c[(2 * k + 1) * n + j]!.toBits * Real.sin (k * omega L * x)) * t ^ j

/-- `Σ_{k<K} (c[2k] cos(k ω x) + c[2k + 1] sin(k ω x))` with `ω = 2π/L`. -/
noncomputable def tpoly0 (K : ℕ) (L : ℝ) (c : Array Float) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K,
    (value c[2 * k]!.toBits * Real.cos (k * omega L * x) +
      value c[2 * k + 1]!.toBits * Real.sin (k * omega L * x))

/-- The residual `v_t + v v_x - ν v_xx - f` of the candidate `v` for the source `f`, with
Mathlib's derivatives. -/
noncomputable def residual (ν L : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  deriv (fun s => tpoly K n L v x s) t +
    tpoly K n L v x t * deriv (fun y => tpoly K n L v y t) x -
    ν * deriv (fun y => deriv (fun z => tpoly K n L v z t) y) x - tpoly K n L f x t

/-- Valid input of the checker: finite `ν`, `L`, `T`, `tol` with `ν`, `L`, and `T` positive;
`K` and `n` between 1 and `2^12`; `nx` and `nt` between 1 and `2^16`; arrays `v` and `f` of
`2 K n` finite words and `u0` of `2 K` finite words. -/
def Valid (nu len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float) : Prop :=
  Finite nu.toBits ∧ Finite len.toBits ∧ Finite horizon.toBits ∧ Finite tol.toBits ∧
    0 < value nu.toBits ∧ 0 < value len.toBits ∧ 0 < value horizon.toBits ∧
    1 ≤ K.toNat ∧ K.toNat ≤ 2 ^ 12 ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 2 ^ 12 ∧
    1 ≤ nx.toNat ∧ nx.toNat ≤ 2 ^ 16 ∧ 1 ≤ nt.toNat ∧ nt.toNat ≤ 2 ^ 16 ∧
    v.size = 2 * K.toNat * n.toNat ∧ f.size = 2 * K.toNat * n.toNat ∧ u0.size = 2 * K.toNat ∧
    (∀ w ∈ v, Finite w.toBits) ∧ (∀ w ∈ f, Finite w.toBits) ∧ (∀ w ∈ u0, Finite w.toBits)

/-- The bounds of a certificate for the problem `u_t + u u_x - ν u_xx = f` with period `L` on
`[0, T]` and `u(x, 0) = u0(x)`, where `f` is `tpoly` of the array `f`, `u0` is `tpoly0` of the
array `u0`, and the candidate is `tpoly` of the array `v`: `ρ ≥ 0` and the residual has
`∫₀ᴸ r² ≤ ρ²` at every time of `[0, T]`; `δ ≥ 0` and `∫₀ᴸ (v(x, 0) - u0(x))² ≤ δ²`; `γ ≥ 0` and
`-v_x ≤ 2γ` on `[0, L] × [0, T]`; and `B ≥ 0` and `∫₀ᴸ (v - u)² ≤ B²` at every time of `[0, T]`
for every classical solution `u`.  The last clause asserts no existence of a solution. -/
def Bounds (ν L T : ℝ) (K n : ℕ) (v f u0 : Array Float) (ρ δ γ B : ℝ) : Prop :=
  (0 ≤ ρ ∧ ∀ t ∈ Icc 0 T, ∫ x in (0 : ℝ)..L, residual ν L K n v f x t ^ 2 ≤ ρ ^ 2) ∧
    (0 ≤ δ ∧ ∫ x in (0 : ℝ)..L, (tpoly K n L v x 0 - tpoly0 K L u0 x) ^ 2 ≤ δ ^ 2) ∧
    (0 ≤ γ ∧ ∀ x ∈ Icc 0 L, ∀ t ∈ Icc 0 T, -deriv (fun y => tpoly K n L v y t) x ≤ 2 * γ) ∧
    0 ≤ B ∧
    ∀ u, IsBurgersSolution ν L T (tpoly K n L f) (tpoly0 K L u0) u →
      ∀ t ∈ Icc 0 T, ∫ x in (0 : ℝ)..L, (tpoly K n L v x t - u x t) ^ 2 ≤ B ^ 2

/-- The meaning of each status of `burgersCheck`.  The status is 0, 1, 2, or 3; it is 1 exactly
for invalid input; for 0 and 2 the four floats of the result are finite and `Bounds` holds with
`ρ = resid`, `δ = init`, `γ = growth`, and `B = bound`; for 0 also `B ≤ tol`, and for 2
`tol < B`.  Status 3 states only valid input, and the specification does not limit when it
occurs. -/
def Certifies (nu len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (r : Result) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
    (r.status = 1 ↔ ¬ Valid nu len horizon tol K n nx nt v f u0) ∧
    ((r.status = 0 ∨ r.status = 2) →
      Finite r.resid.toBits ∧ Finite r.init.toBits ∧ Finite r.growth.toBits ∧
        Finite r.bound.toBits ∧
        Bounds (value nu.toBits) (value len.toBits) (value horizon.toBits) K.toNat n.toNat v f u0
          (value r.resid.toBits) (value r.init.toBits) (value r.growth.toBits)
          (value r.bound.toBits)) ∧
    (r.status = 0 → value r.bound.toBits ≤ value tol.toBits) ∧
    (r.status = 2 → value tol.toBits < value r.bound.toBits)

end Library.Numerics.Burgers
