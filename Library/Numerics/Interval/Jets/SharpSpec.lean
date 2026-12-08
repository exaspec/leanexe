module

public import Library.Numerics.Interval.Jets.Sharp
public import Library.Numerics.Interval.Jets.Spec

@[expose] public section

/-!
The specification of `jetTanhSharp`.  With `t = tanh z`, the first derivative of `tanh` is
`slopeOf t = 1 - t²` and the second is `curvOf t = -2t(1 - t²)`, so the jet of `tanh ∘ z` has
`y' = slopeOf t · z'` and `y'' = curvOf t · z'² + slopeOf t · z''`.  Besides soundness, the
relation bounds each interval of the result from outside: the value interval lies at most `2^-47`
beyond `[tanh l, tanh u]`, where `[l, u]` is the operand's value interval, and each end of a
derivative interval lies at most a stated distance beyond the range of the derivative's formula over
the result's value interval and the operand's derivative intervals.  In the second derivative the
two factors take their own points `t₁` and `t₂` of the value interval, since the program encloses
each factor over it separately.  The relation also compares the second derivative with that of
`jetTanh` on the same operand, the export of the same module whose relation is `JetTanhSpec`.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval

/-- `1 - t²`, the derivative `tanh' z` as a function of `t = tanh z`. -/
def slopeOf (t : ℝ) : ℝ := 1 - t ^ 2

/-- `-2t(1 - t²)`, the second derivative `tanh'' z` as a function of `t = tanh z`. -/
def curvOf (t : ℝ) : ℝ := -2 * t * (1 - t ^ 2)

/-- The relation of `jetTanhSharp`: every interval of the result has status 3 exactly when the
operand is not `JetWellFormed`, and status 0 or 1 otherwise.  An accepted result has a valid operand
and encloses `t ↦ tanh (z t)` on every cell on which the operand encloses `z`.  Its value interval
lies within `[-1, 1]` and at most `2^-47` beyond `[tanh l, tanh u]`, where `[l, u]` is the operand's
value interval.  With `[yl, yh]` its value interval and `D₁ = [z'l, z'h]` and `D₂ = [z''l, z''h]`
the operand's derivative intervals, the lower end of its first derivative is at least
`slopeOf t · w - E₁` and the upper end at most `slopeOf t' · w' + E₁` for some `t`, `t'` of
`[yl, yh]` and `w`, `w'` of `D₁`, with `E₁ = mag D₁ / 2^48 + 2^-1072`, so that the interval lies at
most `E₁` beyond the range of `slopeOf t · w`.  The ends of its second derivative lie in the same
way at most `E₂ = (mag D₁² + mag D₂) / 2^45 + 2^-1066` beyond values of
`curvOf t₁ · w² + slopeOf t₂ · v` for `t₁`, `t₂` of `[yl, yh]`, `w` of `D₁`, and `v` of `D₂`, and
when `jetTanh`'s second derivative on the same operand is accepted, each end of the second derivative
is at least as tight as the corresponding end of `jetTanh`'s.  A valid operand whose derivative
intervals have magnitude at most `2^200` gives an accepted result, whatever its value interval. -/
def JetTanhSharpSpec (Z R : Jet2) : Prop :=
  (Invalid R ↔ ¬JetWellFormed Z) ∧
  (JetWellFormed Z → ∀ I ∈ [R.val, R.d1, R.d2], I.status = 0 ∨ I.status = 1) ∧
  (Accepted R → JetValid Z ∧
    (∀ a b z, JetOn Z a b z → JetOn R a b fun t => Real.tanh (z t)) ∧
    -1 ≤ lo R.val ∧ hi R.val ≤ 1 ∧
    Real.tanh (lo Z.val) - 1 / 2 ^ 47 ≤ lo R.val ∧ hi R.val ≤ Real.tanh (hi Z.val) + 1 / 2 ^ 47 ∧
    (∃ t ∈ Set.Icc (lo R.val) (hi R.val), ∃ w ∈ Set.Icc (lo Z.d1) (hi Z.d1),
      slopeOf t * w - (mag Z.d1 / 2 ^ 48 + 1 / 2 ^ 1072) ≤ lo R.d1) ∧
    (∃ t ∈ Set.Icc (lo R.val) (hi R.val), ∃ w ∈ Set.Icc (lo Z.d1) (hi Z.d1),
      hi R.d1 ≤ slopeOf t * w + (mag Z.d1 / 2 ^ 48 + 1 / 2 ^ 1072)) ∧
    (∃ t₁ ∈ Set.Icc (lo R.val) (hi R.val), ∃ t₂ ∈ Set.Icc (lo R.val) (hi R.val),
      ∃ w ∈ Set.Icc (lo Z.d1) (hi Z.d1), ∃ v ∈ Set.Icc (lo Z.d2) (hi Z.d2),
      curvOf t₁ * w ^ 2 + slopeOf t₂ * v - ((mag Z.d1 ^ 2 + mag Z.d2) / 2 ^ 45 + 1 / 2 ^ 1066) ≤
        lo R.d2) ∧
    (∃ t₁ ∈ Set.Icc (lo R.val) (hi R.val), ∃ t₂ ∈ Set.Icc (lo R.val) (hi R.val),
      ∃ w ∈ Set.Icc (lo Z.d1) (hi Z.d1), ∃ v ∈ Set.Icc (lo Z.d2) (hi Z.d2),
      hi R.d2 ≤ curvOf t₁ * w ^ 2 + slopeOf t₂ * v +
        ((mag Z.d1 ^ 2 + mag Z.d2) / 2 ^ 45 + 1 / 2 ^ 1066)) ∧
    ((jetTanh Z).d2.status = 0 → lo (jetTanh Z).d2 ≤ lo R.d2 ∧ hi R.d2 ≤ hi (jetTanh Z).d2)) ∧
  (JetValid Z → mag Z.d1 ≤ 2 ^ 200 → mag Z.d2 ≤ 2 ^ 200 → Accepted R)

end Library.Numerics.Interval.Jets
