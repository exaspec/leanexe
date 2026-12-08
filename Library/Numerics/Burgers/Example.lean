module

public import Library.Numerics.Burgers.Master
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
Two examples with known solutions on the period `L = 1` and the times `[0, 1]` with `ν = 1/2`.

In the first, the source is `f = 1/2` and the initial data `u0 = 1`, and `u = 1 + t/2` is the
solution (`exampleA_solution`).  The candidate `v = 1 + (129/256) t` has the residual `2^-8` and no
initial error, and its error at time `t` is `t/256` at every `x`.  The kernel evaluates the checker
on one cell (`exampleA_check`): status 0 at the tolerance `2^-7` with the bound
`0.00390625000000…`, `2^-8` and the outward roundings, which equals the error at `t = 1` to
rounding (`exampleA_error`).  `burgersCheck_example` states the result for the compiled export.

In the second, `f = 0` and `u0 = 1`, and `u = 1` is the solution (`exampleB_solution`).  The
candidate `v = 1 + 2^-8 sin(2πx)` has the error `2^-8 sin(2πx)`, whose norm stays
`2^-8 / √2 ≈ 0.0028` (`exampleB_true_error`), while its residual
`2^-8 (2π cos + 2π 2^-8 sin cos + 2π² sin)(2πx)` reaches about `0.081`.  On one cell the kernel's
evaluation gives status 0 at the tolerance `1/2` with the bound `0.3527…` (`exampleB_check`), which
bounds the error (`exampleB_error`) about 128 times too loosely: the estimate integrates `‖r‖ ‖e‖`
although this error does not grow.  At the tolerance `2^-7`, twice the error's maximum `2^-8`, the
checker returns status 2 with the same bound (`exampleB_tight`), and `burgersCheck_exampleB` states
that result for the compiled export.  The single cell does not cause the gap: on 64 × 4 cells the
check `tests/burgers/check.py` reports the bound `0.0859`, above `2^-7` and 31 times the error,
since the estimate drops the viscosity, which damps this error.
-/

namespace Library.Numerics.Burgers.Example

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Set

set_option exponentiation.threshold 4096

/-! ### Literals -/

theorem half_value : value (0.5 : Float).toBits = 1 / 2 := by
  have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

theorem slopeA_value : value (0.50390625 : Float).toBits = 129 / 256 := by
  have hb : (0.50390625 : Float).toBits = 0x3FE0200000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0200000000000 = 129 * 2 ^ 1066 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

theorem q_value : value (0.00390625 : Float).toBits = 1 / 256 := by
  have hb : (0.00390625 : Float).toBits = 0x3F70000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3F70000000000000 = 2 ^ 1066 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

/-! ### The first example -/

/-- The candidate `1 + (129/256) t`. -/
def exAv : Array Float := #[1.0, 0.50390625, 0.0, 0.0]

/-- The source `1/2`. -/
def exAf : Array Float := #[0.5, 0.0, 0.0, 0.0]

/-- The initial data `1`. -/
def exAu0 : Array Float := #[1.0, 0.0]

/-- The checker on the first example: `ν = 1/2`, `L = T = 1`, tolerance `2^-7`, one cell. -/
def exAResult : Result := burgersCheck 0.5 1.0 1.0 0.0078125 1 2 1 1 exAv exAf exAu0

theorem exampleA_check : exAResult.status = 0 ∧ exAResult.bound.toBits = 4571153621781054922 := by
  decide +kernel

theorem tpoly_exAv (x t : ℝ) : tpoly 1 2 1 exAv x t = 1 + 129 / 256 * t := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exAv[2 * 0 * 2 + 0]! = 1.0 from rfl, show exAv[2 * 0 * 2 + 1]! = 0.50390625 from rfl,
    show exAv[(2 * 0 + 1) * 2 + 0]! = 0.0 from rfl, show exAv[(2 * 0 + 1) * 2 + 1]! = 0.0 from rfl,
    one_value.2, slopeA_value, zero_lit_value.2]
  simp

theorem tpoly_exAf (x t : ℝ) : tpoly 1 2 1 exAf x t = 1 / 2 := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exAf[2 * 0 * 2 + 0]! = 0.5 from rfl, show exAf[2 * 0 * 2 + 1]! = 0.0 from rfl,
    show exAf[(2 * 0 + 1) * 2 + 0]! = 0.0 from rfl, show exAf[(2 * 0 + 1) * 2 + 1]! = 0.0 from rfl,
    half_value, zero_lit_value.2]
  simp

theorem tpoly0_exAu0 (x : ℝ) : tpoly0 1 1 exAu0 x = 1 := by
  simp only [tpoly0, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exAu0[2 * 0]! = 1.0 from rfl, show exAu0[2 * 0 + 1]! = 0.0 from rfl,
    one_value.2, zero_lit_value.2]
  simp

/-- `u = 1 + t/2` solves `u_t + u u_x - u_xx/2 = 1/2` with `u(x, 0) = 1`. -/
theorem exampleA_solution :
    IsBurgersSolution (value (0.5 : Float).toBits) (value (1.0 : Float).toBits)
      (value (1.0 : Float).toBits) (tpoly 1 2 (value (1.0 : Float).toBits) exAf)
      (tpoly0 1 (value (1.0 : Float).toBits) exAu0) (fun _ t => 1 + t / 2) := by
  rw [one_value.2]
  refine ⟨fun _ _ => 1 / 2, fun _ _ => 0, fun _ _ => 0, ⟨by fun_prop, continuousOn_const,
    continuousOn_const, continuousOn_const, fun x t _ => ?_, fun x t _ => hasDerivAt_const x _,
    fun x t _ => hasDerivAt_const x _⟩, fun x t _ => rfl, fun x t _ => ?_, fun x => ?_⟩
  · exact ((hasDerivAt_id' t).div_const 2).const_add 1 |>.congr_deriv (by ring)
  · rw [tpoly_exAf]; ring
  · rw [tpoly0_exAu0]; ring

/-- The certificate: the candidate lies within the bound of `exampleA_check` of the solution in
the energy norm at every time of `[0, 1]`, and that bound is at most `2^-7`. -/
theorem exampleA_error :
    value exAResult.bound.toBits ≤ 1 / 128 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, (tpoly 1 2 1 exAv x t - (1 + t / 2)) ^ 2 ≤
        value exAResult.bound.toBits ^ 2 := by
  have hs := burgersCheck_sound 0.5 1.0 1.0 0.0078125 1 2 1 1 exAv exAf exAu0 (by decide)
    (by decide) (by decide)
  obtain ⟨-, -, hb, h0, -⟩ := hs
  have hst : exAResult.status = 0 := exampleA_check.1
  obtain ⟨-, -, -, -, -, -, -, -, hsol⟩ := hb (Or.inl hst)
  have htol : value (0.0078125 : Float).toBits = 1 / 128 := by
    have hb : (0.0078125 : Float).toBits = 0x3F80000000000000 := by decide +kernel
    have hs : Wasm.IEEE64.scaledValue 0x3F80000000000000 = 2 ^ 1067 := by decide +kernel
    simp only [hb, value, hs]; push_cast; norm_num
  refine ⟨htol ▸ h0 hst, fun t ht => ?_⟩
  have := hsol _ exampleA_solution t (by rw [one_value.2]; exact ht)
  rwa [one_value.2] at this

/-- The error of the first candidate is `t/256` at every `x`: at `t = 1` its norm is `2^-8`. -/
theorem exampleA_true_error (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (tpoly 1 2 1 exAv x t - (1 + t / 2)) ^ 2 = (t / 256) ^ 2 := by
  simp_rw [tpoly_exAv]
  rw [show (1 + 129 / 256 * t - (1 + t / 2)) ^ 2 = (t / 256) ^ 2 by ring]
  simp

/-- The arguments of the first example as the export takes them. -/
def exAInput : Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 × Array Float ×
    Array Float × Array Float :=
  (0.5, 1.0, 1.0, 0.0078125, 1, 2, 1, 1, exAv, exAf, exAu0)

/-- The compiled export on the first example's arguments returns, without a trap, a result that
meets `Certifies` with status 0 and the bound of `exampleA_check`. -/
theorem burgersCheck_example :
    Verified.Master compiled.module compiled.tables "burgersCheck" (fun _ => 0)
      (· = exAInput)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2 r ∧ r.status = 0 ∧ r.bound.toBits = 4571153621781054922) :=
  .of_trapFree compiled.burgersCheck.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    burgersCheck_export (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [burgersCheck_bound] at h)
    fun _ _ _ x _ hx => by
      subst hx
      exact ⟨burgersCheck_sound 0.5 1.0 1.0 0.0078125 1 2 1 1 exAv exAf exAu0 (by decide)
        (by decide) (by decide), exampleA_check⟩

/-! ### The second example -/

/-- The candidate `1 + 2^-8 sin(2πx)`. -/
def exBv : Array Float := #[1.0, 0.0, 0.0, 0.00390625]

/-- The source `0`. -/
def exBf : Array Float := #[0.0, 0.0, 0.0, 0.0]

/-- The initial data `1`. -/
def exBu0 : Array Float := #[1.0, 0.0, 0.0, 0.0]

/-- The checker on the second example: `ν = 1/2`, `L = T = 1`, tolerance `1/2`, one cell. -/
def exBResult : Result := burgersCheck 0.5 1.0 1.0 0.5 2 1 1 1 exBv exBf exBu0

theorem exampleB_check : exBResult.status = 0 ∧ exBResult.bound.toBits = 4600025243322875604 := by
  decide +kernel

/-- The checker on the second example at the tolerance `2^-7`. -/
def exBTightResult : Result := burgersCheck 0.5 1.0 1.0 0.0078125 2 1 1 1 exBv exBf exBu0

theorem exampleB_tight :
    exBTightResult.status = 2 ∧ exBTightResult.bound.toBits = 4600025243322875604 := by
  decide +kernel

theorem tpoly_exBf (x t : ℝ) : tpoly 2 1 1 exBf x t = 0 := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exBf[2 * 0 * 1 + 0]! = 0.0 from rfl, show exBf[(2 * 0 + 1) * 1 + 0]! = 0.0 from rfl,
    show exBf[2 * 1 * 1 + 0]! = 0.0 from rfl, show exBf[(2 * 1 + 1) * 1 + 0]! = 0.0 from rfl,
    zero_lit_value.2]
  simp

theorem tpoly0_exBu0 (x : ℝ) : tpoly0 2 1 exBu0 x = 1 := by
  simp only [tpoly0, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exBu0[2 * 0]! = 1.0 from rfl, show exBu0[2 * 0 + 1]! = 0.0 from rfl,
    show exBu0[2 * 1]! = 0.0 from rfl, show exBu0[2 * 1 + 1]! = 0.0 from rfl,
    one_value.2, zero_lit_value.2]
  simp

theorem tpoly_exBv (x t : ℝ) :
    tpoly 2 1 1 exBv x t = 1 + 1 / 256 * Real.sin (2 * Real.pi * x) := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exBv[2 * 0 * 1 + 0]! = 1.0 from rfl, show exBv[(2 * 0 + 1) * 1 + 0]! = 0.0 from rfl,
    show exBv[2 * 1 * 1 + 0]! = 0.0 from rfl,
    show exBv[(2 * 1 + 1) * 1 + 0]! = 0.00390625 from rfl, one_value.2, zero_lit_value.2, q_value]
  simp [omega]

/-- `u = 1` solves `u_t + u u_x - u_xx/2 = 0` with `u(x, 0) = 1`. -/
theorem exampleB_solution :
    IsBurgersSolution (value (0.5 : Float).toBits) (value (1.0 : Float).toBits)
      (value (1.0 : Float).toBits) (tpoly 2 1 (value (1.0 : Float).toBits) exBf)
      (tpoly0 2 (value (1.0 : Float).toBits) exBu0) (fun _ _ => 1) := by
  rw [one_value.2]
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ⟨continuousOn_const, continuousOn_const,
    continuousOn_const, continuousOn_const, fun x t _ => hasDerivAt_const t _,
    fun x t _ => hasDerivAt_const x _, fun x t _ => hasDerivAt_const x _⟩, fun x t _ => rfl,
    fun x t _ => ?_, fun x => ?_⟩
  · rw [tpoly_exBf]; ring
  · rw [tpoly0_exBu0]

/-- The certificate: at every time of `[0, 1]` the candidate lies within the bound of
`exampleB_check` of the solution `u = 1` in the energy norm. -/
theorem exampleB_error : ∀ t ∈ Icc (0 : ℝ) 1,
    ∫ x in (0 : ℝ)..1, (tpoly 2 1 1 exBv x t - 1) ^ 2 ≤ value exBResult.bound.toBits ^ 2 := by
  have hs := burgersCheck_sound 0.5 1.0 1.0 0.5 2 1 1 1 exBv exBf exBu0 (by decide) (by decide)
    (by decide)
  obtain ⟨-, -, hb, -, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, hsol⟩ := hb (Or.inl exampleB_check.1)
  intro t ht
  have := hsol _ exampleB_solution t (by rw [one_value.2]; exact ht)
  simp only [one_value.2, show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 1 = 1 from rfl]
    at this
  exact this

/-- The error of the second candidate is `2^-8 sin(2πx)` at every time: its squared norm is
`2^-17`, so its norm is `2^-8 / √2`. -/
theorem exampleB_true_error (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (tpoly 2 1 1 exBv x t - 1) ^ 2 = 1 / 131072 := by
  simp_rw [tpoly_exBv, add_sub_cancel_left, mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2)
      (mul_ne_zero two_ne_zero Real.pi_ne_zero), integral_sin_sq]
  simp
  field_simp
  norm_num

/-- The arguments of the second example at the tolerance `2^-7` as the export takes them. -/
def exBTightInput : Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 ×
    Array Float × Array Float × Array Float :=
  (0.5, 1.0, 1.0, 0.0078125, 2, 1, 1, 1, exBv, exBf, exBu0)

/-- The compiled export on the second example at the tolerance `2^-7` returns, without a trap, a
result that meets `Certifies` with status 2 and the bound of `exampleB_tight`. -/
theorem burgersCheck_exampleB :
    Verified.Master compiled.module compiled.tables "burgersCheck" (fun _ => 0)
      (· = exBTightInput)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2 r ∧ r.status = 2 ∧ r.bound.toBits = 4600025243322875604) :=
  .of_trapFree compiled.burgersCheck.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    burgersCheck_export (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [burgersCheck_bound] at h)
    fun _ _ _ x _ hx => by
      subst hx
      exact ⟨burgersCheck_sound 0.5 1.0 1.0 0.0078125 2 1 1 1 exBv exBf exBu0 (by decide)
        (by decide) (by decide), exampleB_tight⟩

end Library.Numerics.Burgers.Example
