module

public import Library.Numerics.KuramotoSivashinsky.Master
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
Examples with known solutions of `u_t + u u_x + u_xx + u_xxxx = f`.

In the first, the source is `f = 1/2` and the initial data `u0 = 1`, and `u = 1 + t/2` solves the
equation on every period and every interval of times (`drift_solution`).  The candidate
`v = 1 + (129/256) t` has the residual `2^-8`, no initial error, and no slope, so the rate is
`λ = 1/4`, and its error at time `t` is `t/256` at every `x` (`exampleA_true_error`).  On
`L = T = 1` the kernel evaluates the checker on one cell (`exampleA_check`): status 0 at the
tolerance `2^-7` with the bound `0.0044379…`, which is `2^-8 · 4 (e^{1/4} - 1)`, the estimate's
bound for this residual, against the error `2^-8` at `t = 1` (`exampleA_error`).
`ksCheck_example` states the result for the compiled export.

The stress test checks the same candidate on the times `[0, 64]`.  The error is at most `1/4`
(`stress_true_error`), while the estimate's constant grows as `e^{T/4}`: the kernel's evaluation
gives status 2 at the tolerance 1 with the bound `138845.46…` (`stress_check`,
`stress_bound_large`), more than `5 · 10⁵` times the error, and `ksCheck_stress` states that result
for the compiled export.

In the second example, `f = 0` and `u0 = 1`, and `u = 1` is the solution on every period
(`exampleB_solution`).  On the period `L`, the binary64 word nearest `2π`, the candidate
`v = 1 + 2^-8 sin(ωx)` with `ω = 2π/L` has the error `2^-8 sin(ωx)`, whose squared norm is
`L/2^17` (`exampleB_true_error`), and its slope gives `γ = 2^-9`, so the run exercises the
nonlinear term and the slope.  On one cell the kernel's evaluation gives status 0 at the tolerance
`1/4` with the bound `0.1289…` (`exampleB_check`), which bounds the error (`exampleB_error`), and
`ksCheck_exampleB` states that result for the compiled export.
-/

namespace Library.Numerics.KuramotoSivashinsky.Example

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Set
open Library.Numerics.Burgers (tpoly tpoly0 omega)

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

theorem tol_value : value (0.0078125 : Float).toBits = 1 / 128 := by
  have hb : (0.0078125 : Float).toBits = 0x3F80000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3F80000000000000 = 2 ^ 1067 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

theorem sixtyfour_value : value (64.0 : Float).toBits = 64 := by
  have hb : (64.0 : Float).toBits = 0x4050000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4050000000000000 = 2 ^ 1080 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

/-! ### The first example and the stress test -/

/-- The candidate `1 + (129/256) t`. -/
def exAv : Array Float := #[1.0, 0.50390625, 0.0, 0.0]

/-- The source `1/2`. -/
def exAf : Array Float := #[0.5, 0.0, 0.0, 0.0]

/-- The initial data `1`. -/
def exAu0 : Array Float := #[1.0, 0.0]

theorem tpoly_exAv (L x t : ℝ) : tpoly 1 2 L exAv x t = 1 + 129 / 256 * t := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exAv[2 * 0 * 2 + 0]! = 1.0 from rfl, show exAv[2 * 0 * 2 + 1]! = 0.50390625 from rfl,
    show exAv[(2 * 0 + 1) * 2 + 0]! = 0.0 from rfl, show exAv[(2 * 0 + 1) * 2 + 1]! = 0.0 from rfl,
    one_value.2, slopeA_value, zero_lit_value.2]
  simp

theorem tpoly_exAf (L x t : ℝ) : tpoly 1 2 L exAf x t = 1 / 2 := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exAf[2 * 0 * 2 + 0]! = 0.5 from rfl, show exAf[2 * 0 * 2 + 1]! = 0.0 from rfl,
    show exAf[(2 * 0 + 1) * 2 + 0]! = 0.0 from rfl, show exAf[(2 * 0 + 1) * 2 + 1]! = 0.0 from rfl,
    half_value, zero_lit_value.2]
  simp

theorem tpoly0_exAu0 (L x : ℝ) : tpoly0 1 L exAu0 x = 1 := by
  simp only [tpoly0, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exAu0[2 * 0]! = 1.0 from rfl, show exAu0[2 * 0 + 1]! = 0.0 from rfl,
    one_value.2, zero_lit_value.2]
  simp

/-- `u = 1 + t/2` solves `u_t + u u_x + u_xx + u_xxxx = 1/2` with `u(x, 0) = 1` on every period
and every interval of times. -/
theorem drift_solution (L T : ℝ) :
    IsKSSolution L T (tpoly 1 2 L exAf) (tpoly0 1 L exAu0) (fun _ t => 1 + t / 2) := by
  refine ⟨fun _ _ => 1 / 2, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    ⟨by fun_prop, continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const, fun x t _ => ?_, fun x t _ => hasDerivAt_const x _,
      fun x t _ => hasDerivAt_const x _, fun x t _ => hasDerivAt_const x _,
      fun x t _ => hasDerivAt_const x _⟩, fun x t _ => rfl, fun x t _ => ?_, fun x => ?_⟩
  · exact ((hasDerivAt_id' t).div_const 2).const_add 1 |>.congr_deriv (by ring)
  · rw [tpoly_exAf]; ring
  · rw [tpoly0_exAu0]; ring

/-- The error of the first candidate is `t/256` at every `x`. -/
theorem exampleA_true_error (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (tpoly 1 2 1 exAv x t - (1 + t / 2)) ^ 2 = (t / 256) ^ 2 := by
  simp_rw [tpoly_exAv]
  rw [show (1 + 129 / 256 * t - (1 + t / 2)) ^ 2 = (t / 256) ^ 2 by ring]
  simp

/-- The checker on the first example: `L = T = 1`, tolerance `2^-7`, one cell. -/
def exAResult : Result := ksCheck 1.0 1.0 0.0078125 1 2 1 1 exAv exAf exAu0

theorem exampleA_check : exAResult.status = 0 ∧ exAResult.bound.toBits = 4571766569196719431 := by
  decide +kernel

/-- The certificate: the candidate lies within the bound of `exampleA_check` of the solution in
the energy norm at every time of `[0, 1]`, and that bound is at most `2^-7`. -/
theorem exampleA_error :
    value exAResult.bound.toBits ≤ 1 / 128 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, (tpoly 1 2 1 exAv x t - (1 + t / 2)) ^ 2 ≤
        value exAResult.bound.toBits ^ 2 := by
  have hs := ksCheck_sound 1.0 1.0 0.0078125 1 2 1 1 exAv exAf exAu0 (by decide) (by decide)
    (by decide)
  obtain ⟨-, -, hb, h0, -⟩ := hs
  have hst : exAResult.status = 0 := exampleA_check.1
  obtain ⟨-, -, -, -, -, -, -, -, hsol⟩ := hb (Or.inl hst)
  refine ⟨tol_value ▸ h0 hst, fun t ht => ?_⟩
  have := hsol _ (drift_solution _ _) t (by rw [one_value.2]; exact ht)
  rwa [one_value.2] at this

/-- The arguments of the first example as the export takes them. -/
def exAInput : Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 × Array Float ×
    Array Float × Array Float :=
  (1.0, 1.0, 0.0078125, 1, 2, 1, 1, exAv, exAf, exAu0)

/-- The compiled export on the first example's arguments returns, without a trap, a result that
meets `Certifies` with status 0 and the bound of `exampleA_check`. -/
theorem ksCheck_example :
    Verified.Master compiled.module compiled.tables "ksCheck" (fun _ => 0) (· = exAInput)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 r ∧
        r.status = 0 ∧ r.bound.toBits = 4571766569196719431) :=
  .of_trapFree compiled.ksCheck.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    ksCheck_export (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [ksCheck_bound] at h)
    fun _ _ _ x _ hx => by
      subst hx
      exact ⟨ksCheck_sound 1.0 1.0 0.0078125 1 2 1 1 exAv exAf exAu0 (by decide)
        (by decide) (by decide), exampleA_check⟩

/-- The checker on the stress test: the first example's candidate on `L = 1`, `T = 64`, tolerance
1, one cell. -/
def exSResult : Result := ksCheck 1.0 64.0 1.0 1 2 1 1 exAv exAf exAu0

theorem stress_check : exSResult.status = 2 ∧ exSResult.bound.toBits = 4684010706560354045 := by
  decide +kernel

/-- The stress test's bound exceeds `10^5`. -/
theorem stress_bound_large : 100000 < value exSResult.bound.toBits := by
  rw [stress_check.2]
  have hi : (100000 : ℤ) * 2 ^ 1074 < Wasm.IEEE64.scaledValue 4684010706560354045 := by
    decide +kernel
  have hr : (100000 : ℝ) * 2 ^ 1074 < (Wasm.IEEE64.scaledValue 4684010706560354045 : ℝ) := by
    exact_mod_cast hi
  unfold value
  rw [lt_div_iff₀ (by positivity)]
  exact hr

/-- The stress test's certificate holds, and the candidate's error stays at most `1/4` on
`[0, 64]`, while the bound exceeds `10^5`. -/
theorem stress_true_error : ∀ t ∈ Icc (0 : ℝ) 64,
    ∫ x in (0 : ℝ)..1, (tpoly 1 2 1 exAv x t - (1 + t / 2)) ^ 2 ≤ (1 / 4) ^ 2 ∧
      ∫ x in (0 : ℝ)..1, (tpoly 1 2 1 exAv x t - (1 + t / 2)) ^ 2 ≤
        value exSResult.bound.toBits ^ 2 := by
  have hs := ksCheck_sound 1.0 64.0 1.0 1 2 1 1 exAv exAf exAu0 (by decide) (by decide)
    (by decide)
  obtain ⟨-, -, hb, -, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, hsol⟩ := hb (Or.inr stress_check.1)
  intro t ht
  refine ⟨?_, ?_⟩
  · rw [exampleA_true_error]
    exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
  · have := hsol _ (drift_solution _ _) t (by rw [sixtyfour_value]; exact ht)
    rwa [one_value.2] at this

/-- The arguments of the stress test as the export takes them. -/
def exSInput : Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 × Array Float ×
    Array Float × Array Float :=
  (1.0, 64.0, 1.0, 1, 2, 1, 1, exAv, exAf, exAu0)

/-- The compiled export on the stress test's arguments returns, without a trap, a result that
meets `Certifies` with status 2 and the bound of `stress_check`. -/
theorem ksCheck_stress :
    Verified.Master compiled.module compiled.tables "ksCheck" (fun _ => 0) (· = exSInput)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 r ∧
        r.status = 2 ∧ r.bound.toBits = 4684010706560354045) :=
  .of_trapFree compiled.ksCheck.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    ksCheck_export (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [ksCheck_bound] at h)
    fun _ _ _ x _ hx => by
      subst hx
      exact ⟨ksCheck_sound 1.0 64.0 1.0 1 2 1 1 exAv exAf exAu0 (by decide)
        (by decide) (by decide), stress_check⟩

/-! ### The second example -/

/-- The candidate `1 + 2^-8 sin(ωx)`. -/
def exBv : Array Float := #[1.0, 0.0, 0.0, 0.00390625]

/-- The source `0`. -/
def exBf : Array Float := #[0.0, 0.0, 0.0, 0.0]

/-- The initial data `1`. -/
def exBu0 : Array Float := #[1.0, 0.0, 0.0, 0.0]

theorem tpoly_exBf (L x t : ℝ) : tpoly 2 1 L exBf x t = 0 := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exBf[2 * 0 * 1 + 0]! = 0.0 from rfl, show exBf[(2 * 0 + 1) * 1 + 0]! = 0.0 from rfl,
    show exBf[2 * 1 * 1 + 0]! = 0.0 from rfl, show exBf[(2 * 1 + 1) * 1 + 0]! = 0.0 from rfl,
    zero_lit_value.2]
  simp

theorem tpoly0_exBu0 (L x : ℝ) : tpoly0 2 L exBu0 x = 1 := by
  simp only [tpoly0, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exBu0[2 * 0]! = 1.0 from rfl, show exBu0[2 * 0 + 1]! = 0.0 from rfl,
    show exBu0[2 * 1]! = 0.0 from rfl, show exBu0[2 * 1 + 1]! = 0.0 from rfl,
    one_value.2, zero_lit_value.2]
  simp

theorem tpoly_exBv (L x t : ℝ) :
    tpoly 2 1 L exBv x t = 1 + 1 / 256 * Real.sin (omega L * x) := by
  simp only [tpoly, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [show exBv[2 * 0 * 1 + 0]! = 1.0 from rfl, show exBv[(2 * 0 + 1) * 1 + 0]! = 0.0 from rfl,
    show exBv[2 * 1 * 1 + 0]! = 0.0 from rfl,
    show exBv[(2 * 1 + 1) * 1 + 0]! = 0.00390625 from rfl, one_value.2, zero_lit_value.2, q_value]
  simp

/-- `u = 1` solves `u_t + u u_x + u_xx + u_xxxx = 0` with `u(x, 0) = 1` on every period and every
interval of times. -/
theorem exampleB_solution (L T : ℝ) :
    IsKSSolution L T (tpoly 2 1 L exBf) (tpoly0 2 L exBu0) (fun _ _ => 1) := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const, continuousOn_const, fun x t _ => hasDerivAt_const t _,
      fun x t _ => hasDerivAt_const x _, fun x t _ => hasDerivAt_const x _,
      fun x t _ => hasDerivAt_const x _, fun x t _ => hasDerivAt_const x _⟩, fun x t _ => rfl,
    fun x t _ => ?_, fun x => ?_⟩
  · rw [tpoly_exBf]; ring
  · rw [tpoly0_exBu0]

/-- The error of the second candidate is `2^-8 sin(ωx)` at every time: its squared norm over a
period `L > 0` is `L/2^17`. -/
theorem exampleB_true_error {L : ℝ} (hL : 0 < L) (t : ℝ) :
    ∫ x in (0 : ℝ)..L, (tpoly 2 1 L exBv x t - 1) ^ 2 = L / 131072 := by
  have hω : omega L ≠ 0 := by unfold omega; positivity
  have hωL : omega L * L = 2 * Real.pi := by unfold omega; field_simp
  simp_rw [tpoly_exBv, add_sub_cancel_left, mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hω, integral_sin_sq, hωL]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, smul_eq_mul]
  unfold omega
  field_simp
  ring

/-- The checker on the second example: `L` the word nearest `2π`, `T = 1`, tolerance `1/4`, one
cell. -/
def exBResult : Result := ksCheck 6.283185307179586 1.0 0.25 2 1 1 1 exBv exBf exBu0

theorem exampleB_check : exBResult.status = 0 ∧ exBResult.bound.toBits = 4593814126952350388 := by
  decide +kernel

/-- The certificate: at every time of `[0, 1]` the candidate lies within the bound of
`exampleB_check` of the solution `u = 1` in the energy norm. -/
theorem exampleB_error : ∀ t ∈ Icc (0 : ℝ) 1,
    ∫ x in (0 : ℝ)..value (6.283185307179586 : Float).toBits,
      (tpoly 2 1 (value (6.283185307179586 : Float).toBits) exBv x t - 1) ^ 2 ≤
        value exBResult.bound.toBits ^ 2 := by
  have hs := ksCheck_sound 6.283185307179586 1.0 0.25 2 1 1 1 exBv exBf exBu0 (by decide)
    (by decide) (by decide)
  obtain ⟨-, -, hb, -, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, hsol⟩ := hb (Or.inl exampleB_check.1)
  intro t ht
  have := hsol _ (exampleB_solution _ _) t (by rw [one_value.2]; exact ht)
  simp only [show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 1 = 1 from rfl] at this
  exact this

/-- The arguments of the second example as the export takes them. -/
def exBInput : Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 × Array Float ×
    Array Float × Array Float :=
  (6.283185307179586, 1.0, 0.25, 2, 1, 1, 1, exBv, exBf, exBu0)

/-- The compiled export on the second example's arguments returns, without a trap, a result that
meets `Certifies` with status 0 and the bound of `exampleB_check`. -/
theorem ksCheck_exampleB :
    Verified.Master compiled.module compiled.tables "ksCheck" (fun _ => 0) (· = exBInput)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 r ∧
        r.status = 0 ∧ r.bound.toBits = 4593814126952350388) :=
  .of_trapFree compiled.ksCheck.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    ksCheck_export (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [ksCheck_bound] at h)
    fun _ _ _ x _ hx => by
      subst hx
      exact ⟨ksCheck_sound 6.283185307179586 1.0 0.25 2 1 1 1 exBv exBf exBu0 (by decide)
        (by decide) (by decide), exampleB_check⟩

end Library.Numerics.KuramotoSivashinsky.Example
