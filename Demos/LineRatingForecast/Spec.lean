module

public import Library.Numerics.Trajectory.Spec
public import Demos.LineRating.Spec

@[expose] public section

/-!
The specification of the line rating forecast.  A forecast certifies the conductor temperature at
the snapshot's time from a measurement at an earlier time, so that the start premise of the line
rating demo's model, `ModelUntil.temp_start`, follows from the forecast's premises instead of a
sensor's bound.

`ForecastUntil x f hi t0 t1` states the environment and model assumptions over the forecast
interval `[t0, t1]`: the temperature at `t0` is at most the measured bound `hi`; the temperature is
continuous on `[t0, t1]` and has the right derivative `rate` at every time before `t1`; and before
`t1`, the demo's heat balance holds and its heating less its cooling at the conductor's
temperature is at most `C F(T)` for the polynomial `F` of the binary64 coefficients `f`.  The
premises stop before `t1`, so that the current and the weather may change at the snapshot's
time.  `GateClaim` is the claim about a result of the forecast gate, and `ModelAfterStart` states
the premises of `ModelUntil` other than its start as an implication from the start.
-/

namespace Demos.LineRatingForecast

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)
open Library.Numerics.Trajectory (Valid Solves)
open Demos.LineRating.Spec

/-- The length of a forecast of `c.size / n` segments of length `h`, s. -/
noncomputable def horizon (c : Array Float) (n : UInt64) (h : Float) : ℝ :=
  ((c.size / n.toNat : ℕ) : ℝ) * value h.toBits

/-- The environment and model assumptions of a forecast over `[t0, t1]`. -/
structure ForecastUntil (x : Trajectory) (f : Array Float) (hi : Float) (t0 t1 : ℝ) : Prop where
  /-- The conductor temperature at the forecast's start is at most the measured bound `hi`. -/
  start : x.temp t0 ≤ value hi.toBits
  /-- The conductor temperature is continuous over the forecast. -/
  continuous : ContinuousOn x.temp (Icc t0 t1)
  /-- `rate` is the right derivative of the temperature before `t1`. -/
  deriv : ∀ u ∈ Ico t0 t1, HasDerivWithinAt x.temp (x.rate u) (Ici u) u
  /-- The demo's heat balance holds before `t1`. -/
  balance : ∀ u ∈ Ico t0 t1, x.capacity * x.rate u =
    x.current u ^ 2 * x.resistance (x.temp u) + x.solar u - x.cooling u (x.temp u)
  /-- The forecast model: under the forecast's current and weather, the heating less the cooling
  at the conductor's temperature is at most the capacity times `F(T)`. -/
  heating : ∀ u ∈ Ico t0 t1,
    x.current u ^ 2 * x.resistance (x.temp u) + x.solar u - x.cooling u (x.temp u) ≤
      x.capacity * (poly f).eval (x.temp u)
  /-- The heat capacity is positive. -/
  capacity : 0 < x.capacity

/-- The premises of `ModelUntil` other than `temp_start`: every premise of the model holds once
the start premise does. -/
def ModelAfterStart (x : Trajectory) (p : Profile) (q : Snapshot) (t : ℝ) : Prop :=
  x.temp q.time ≤ q.tempHigh → x.ModelUntil p q t

/-- The claim about a result `(status, B)` of the forecast gate on the field `f`, the candidate
`c` of `n` coefficients to a segment of length `h`, the start interval `[lo, hi]`, the tube radius
`rad`, and the temperature bound `th`.  The status is 0, 1, 2, or 3, and it is 1 exactly when the
input fails `Valid` or `th` exceeds `2 ^ 53`.  With status 0 or 3, `B` is finite, from every start
in `[lo, hi]` a solution of `u' = F(u)` over the whole horizon exists, and every such solution is
at most `B` at the horizon's end.  With status 0, `B` is at most `th`, and with status 3 above it.
Status 2 claims nothing beyond a valid input. -/
def GateClaim (f c : Array Float) (n : UInt64) (h lo hi rad : Float) (th : UInt64)
    (g : UInt64 × Float) : Prop :=
  (g.1 = 0 ∨ g.1 = 1 ∨ g.1 = 2 ∨ g.1 = 3) ∧
    (g.1 = 1 ↔ ¬(Valid f c n h lo hi rad ∧ th.toNat ≤ 2 ^ 53)) ∧
    (g.1 = 0 ∨ g.1 = 3 → Finite g.2.toBits ∧
      (∀ x0 ∈ Icc (value lo.toBits) (value hi.toBits),
        ∃ u : ℝ → ℝ, u 0 = x0 ∧ Solves (poly f) u (horizon c n h)) ∧
      ∀ u : ℝ → ℝ, Solves (poly f) u (horizon c n h) →
        u 0 ∈ Icc (value lo.toBits) (value hi.toBits) →
        u (horizon c n h) ≤ value g.2.toBits) ∧
    (g.1 = 0 → value g.2.toBits ≤ th.toNat) ∧
    (g.1 = 3 → (th.toNat : ℝ) < value g.2.toBits)

end Demos.LineRatingForecast
