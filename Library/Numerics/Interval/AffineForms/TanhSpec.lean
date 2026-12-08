module

public import Library.Numerics.Interval.AffineForms.Tanh
public import Library.Numerics.Interval.AffineForms.Spec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
The specification of `formTanh`: an accepted result represents `t ↦ tanh (F j t)` coordinate by
coordinate whenever the input forms represent `F`, the relation `Represents` of `Spec.lean` applied
after the activation.
-/

namespace Library.Numerics.Interval.AffineForms

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval

/-- What `formTanh` returns on the `m` forms `c`, `g`, `r` over `h`: status 0, 1, or 3, with 3
exactly for invalid forms and empty arrays unless 0.  An accepted result has `m` finite centers,
`p m` finite coefficients, and `m` finite residual radii at least 0, and its forms represent
`t ↦ tanh (F j t)` whenever the input forms represent `F`.  Valid forms whose centers and radii have
`|cⱼ| + ρⱼ ≤ 2^400`, with coefficients and half-widths at most `2^400` in magnitude, are accepted.
The relation bounds no width: the forms with center 0, coefficients 0, and residual radius 1 meet
it. -/
def FormTanhSpec (c g r h : Array Float) (m p : ℕ) (out : FormVec) : Prop :=
  (out.status = 0 ∨ out.status = 1 ∨ out.status = 3) ∧
    (out.status = 3 ↔ ¬ValidForms c g r h m p) ∧
    (out.status ≠ 0 → out.c = #[] ∧ out.g = #[] ∧ out.r = #[]) ∧
    (out.status = 0 →
      ValidForms c g r h m p ∧ out.c.size = m ∧ out.g.size = p * m ∧ out.r.size = m ∧
        (∀ j < m, Finite out.c[j]!.toBits ∧ Finite out.r[j]!.toBits ∧
          0 ≤ value out.r[j]!.toBits) ∧
        (∀ e < p * m, Finite out.g[e]!.toBits) ∧
        ∀ F, RepresentsVec c g r h m p F →
          RepresentsVec out.c out.g out.r h m p fun j t => Real.tanh (F j t)) ∧
    (ValidForms c g r h m p → (∀ j : Fin m, |vec m c j| + radius g r h m p j ≤ 2 ^ 400) →
      (∀ e < p * m, |value g[e]!.toBits| ≤ 2 ^ 400) → (∀ i : Fin p, vec p h i ≤ 2 ^ 400) →
      out.status = 0)

end Library.Numerics.Interval.AffineForms
