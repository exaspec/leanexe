module

public import Library.Numerics.Heat.Master
import all Init.Data.Nat.Fold

@[expose] public section

/-!
A known solution, checked.  On `[0, 1] × [0, 1]` with `κ = 1`, source `f = 0`, and data
`g = x² + 2t` on the parabolic boundary, `u = x² + 2t` is a classical solution
(`example_solution`).  The candidate `v = u + 2^-8 x (1 - x)` has the residual `2^-7`, no error on
the sides, and the error `2^-8 x (1 - x)`, at most `2^-10` (`example_true_error`).  The kernel
evaluates `heatCheck` on one cell in each direction: status 0 at the tolerance `2^-7` with the
bound `0.0048828125…` (`example_check`), which bounds the error against the solution `u` by
`heatCheck_sound` (`example_error`), and status 2 at the tolerance `2^-9` (`example_tight`).
`heatCheck_example` states `Certifies` with the result of `example_check` for the compiled
export.
-/

namespace Library.Numerics.Heat.Example

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Set

set_option exponentiation.threshold 4096

/-- The candidate `x² + 2t + 2^-8 x (1 - x)`, with the coefficient of `x^i t^j` at `2 i + j`. -/
def exV : Array Float := #[0.0, 2.0, 0.00390625, 0.0, 0.99609375, 0.0]

/-- The source `f = 0`. -/
def exF : Array Float := #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0]

/-- The data `g = x² + 2t`. -/
def exG : Array Float := #[0.0, 2.0, 0.0, 0.0, 1.0, 0.0]

/-- The checker on the example: `κ = L = T = 1`, tolerance `2^-7`, one cell in each direction. -/
def exResult : Result := heatCheck 1.0 1.0 1.0 0.0078125 3 2 1 1 exV exF exG

/-- The kernel's evaluation of the checker on the example. -/
theorem example_check : exResult.status = 0 ∧ exResult.bound.toBits = 4572279521687896202 := by
  decide +kernel

/-- The same input with the tolerance `2^-9`, on one cell in each direction: status 2.  On every
mesh `Bounds` forces the bound to be at least `2^-9`, since the bottom bound is at least the
bottom error `2^-10` and the residual bound at least the residual `2^-7`, so status 0 at this
tolerance would need a bound of exactly `2^-9`. -/
theorem example_tight : (heatCheck 1.0 1.0 1.0 0.001953125 3 2 1 1 exV exF exG).status = 2 := by
  decide +kernel

/-- The arguments of the example as the export takes them. -/
def exInput : Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 × Array Float ×
    Array Float × Array Float :=
  (1.0, 1.0, 1.0, 0.0078125, 3, 2, 1, 1, exV, exF, exG)

/-- The compiled export on the example's arguments returns, without a trap and without
allocating, a result that meets `Certifies` with status 0 and the bound of `example_check`. -/
theorem heatCheck_example :
    Verified.Master compiled.module compiled.tables "heatCheck" (fun _ => 0) (· = exInput)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2 r ∧ r.status = 0 ∧ r.bound.toBits = 4572279521687896202) :=
  .of_trapFree (.ofA compiled.heatCheck.trapFree) nofun heatCheck_export
    (fun _ _ _ _ _ => trivial) (fun x _ _ _ _ h => by rwa [heatCheck_bound] at h)
    fun _ _ _ x _ hx => by
      subst hx
      exact ⟨heatCheck_sound 1.0 1.0 1.0 0.0078125 3 2 1 1 exV exF exG (by decide) (by decide)
        (by decide), example_check⟩

theorem two_value : value (2.0 : Float).toBits = 2 := by
  have hb : (2.0 : Float).toBits = 0x4000000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 ^ 1075 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

theorem q_value : value (0.00390625 : Float).toBits = 1 / 256 := by
  have hb : (0.00390625 : Float).toBits = 0x3F70000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3F70000000000000 = 2 ^ 1066 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

theorem p_value : value (0.99609375 : Float).toBits = 255 / 256 := by
  have hb : (0.99609375 : Float).toBits = 0x3FEFE00000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FEFE00000000000 = 255 * 2 ^ 1066 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

theorem bpoly_exF (x t : ℝ) : bpoly 3 2 exF x t = 0 := by
  simp only [bpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exF[0 * 2 + 0]! = 0.0 from rfl, show exF[0 * 2 + 1]! = 0.0 from rfl,
    show exF[1 * 2 + 0]! = 0.0 from rfl, show exF[1 * 2 + 1]! = 0.0 from rfl,
    show exF[2 * 2 + 0]! = 0.0 from rfl, show exF[2 * 2 + 1]! = 0.0 from rfl, zero_lit_value.2]
  ring

theorem bpoly_exG (x t : ℝ) : bpoly 3 2 exG x t = x ^ 2 + 2 * t := by
  simp only [bpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exG[0 * 2 + 0]! = 0.0 from rfl, show exG[0 * 2 + 1]! = 2.0 from rfl,
    show exG[1 * 2 + 0]! = 0.0 from rfl, show exG[1 * 2 + 1]! = 0.0 from rfl,
    show exG[2 * 2 + 0]! = 1.0 from rfl, show exG[2 * 2 + 1]! = 0.0 from rfl, zero_lit_value.2,
    two_value, one_value.2]
  ring

theorem bpoly_exV (x t : ℝ) : bpoly 3 2 exV x t = x ^ 2 + 2 * t + x * (1 - x) / 256 := by
  simp only [bpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exV[0 * 2 + 0]! = 0.0 from rfl, show exV[0 * 2 + 1]! = 2.0 from rfl,
    show exV[1 * 2 + 0]! = 0.00390625 from rfl, show exV[1 * 2 + 1]! = 0.0 from rfl,
    show exV[2 * 2 + 0]! = 0.99609375 from rfl, show exV[2 * 2 + 1]! = 0.0 from rfl,
    zero_lit_value.2, two_value, q_value, p_value]
  ring

/-- `u = x² + 2t` is a classical solution of `u_t - u_xx = 0` on `[0, 1] × [0, 1]` with
`u = x² + 2t` on the parabolic boundary. -/
theorem example_solution :
    IsHeatSolution 1 1 1 (bpoly 3 2 exF) (bpoly 3 2 exG) (fun x t => x ^ 2 + 2 * t) := by
  refine ⟨fun _ _ => 2, fun x _ => 2 * x, fun _ _ => 2, ⟨by fun_prop, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ t _
    exact ((hasDerivAt_id' t).const_mul 2).const_add (x ^ 2) |>.congr_deriv (by ring)
  · intro x _ t _
    exact ((hasDerivAt_pow 2 x).add_const (2 * t)).congr_deriv (by push_cast; ring)
  · intro x _ _ _
    exact ((hasDerivAt_id' x).const_mul 2).congr_deriv (by ring)
  · intro x _ t _
    rw [bpoly_exF]; ring
  · intro x _
    rw [bpoly_exG]
  · intro t _
    rw [bpoly_exG, bpoly_exG]
    exact ⟨rfl, rfl⟩

/-- The true error of the candidate: `|v - u| = x (1 - x) / 256`, at most `2^-10` on the square
and equal to it at `x = 1/2`, against the bound `0.0048828…` of `example_check`. -/
theorem example_true_error :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |bpoly 3 2 exV x t - (x ^ 2 + 2 * t)| ≤ 1 / 1024) ∧
      ∀ t : ℝ, |bpoly 3 2 exV (1 / 2) t - ((1 / 2) ^ 2 + 2 * t)| = 1 / 1024 := by
  refine ⟨fun x hx t => ?_, fun t => ?_⟩
  · rw [bpoly_exV, show x ^ 2 + 2 * t + x * (1 - x) / 256 - (x ^ 2 + 2 * t) = x * (1 - x) / 256
      by ring, abs_of_nonneg (by nlinarith [hx.1, hx.2])]
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [bpoly_exV]
    norm_num

/-- The certificate for the example: the candidate lies within the bound of `example_check` of the
solution `u = x² + 2t` on the whole square, and that bound is at most `2^-7`. -/
theorem example_error :
    value exResult.bound.toBits ≤ 1 / 128 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |bpoly 3 2 exV x t - (x ^ 2 + 2 * t)| ≤ value exResult.bound.toBits := by
  have hs := heatCheck_sound 1.0 1.0 1.0 0.0078125 3 2 1 1 exV exF exG (by decide) (by decide)
    (by decide)
  obtain ⟨-, -, hb, h0, -⟩ := hs
  have hst : exResult.status = 0 := example_check.1
  obtain ⟨-, -, -, -, -, -, -, -, hsol⟩ := hb (Or.inl hst)
  have htol : value (0.0078125 : Float).toBits = 1 / 128 := by
    have hb : (0.0078125 : Float).toBits = 0x3F80000000000000 := by decide +kernel
    have hs : Wasm.IEEE64.scaledValue 0x3F80000000000000 = 2 ^ 1067 := by decide +kernel
    simp only [hb, value, hs]; push_cast; norm_num
  refine ⟨htol ▸ h0 hst, fun x hx t ht => ?_⟩
  rw [one_value.2] at hsol
  exact hsol _ example_solution x hx t ht

end Library.Numerics.Heat.Example
