module

public import Library.Numerics.Interval.Jets.Program

@[expose] public section

/-!
A `tanh` jet whose second-derivative factor is computed as a function of the value interval.  With
`y = tanh z`, the chain rule gives `y' = (1 - y²) z'` and `y'' = -2y(1 - y²) z'² + (1 - y²) z''`.
`jetTanh` computes `y'' = s (z'' - 2 y z'²)` with interval arithmetic on `s = 1 - y²` and `y`, which
treats the two occurrences of `y` as independent.  Here the factor `-2t(1 - t²)` is enclosed over
the value interval `[yl, yh]` by its exact range: the hull of its values at `yl` and `yh` and, when
`[yl, yh]` holds the critical point `1/√3` or `-1/√3`, its values `∓4/(3√3)` there.  The critical
points are irrational, so the program tests them against the bracketing floats
`critLo < 1/√3 < critHi` and includes the critical values through the bracketing floats
`peakLo < 4/(3√3) < peakHi`.  The first factor `1 - t²` is `tanhSlope`, `1 - y²` with the interval
library's `sq`, which squares `|y|` and so is already the exact range of `1 - t²` over `y`.

Neither form of the second derivative is the narrower in general: `s (z'' - 2 y z'²)` has the
common factor `s` of both terms, which `q z'² + s z''` lacks.  Both enclose the true second
derivative, so the result is the interval library's `intersection` of the two when `jetTanh`'s form
is accepted, and the sharp form otherwise.
-/

namespace Library.Numerics.Interval.Jets

open Library.Numerics.Bounds Library.Numerics.Interval

/-- The hull of two accepted intervals, or `rejected`. -/
def hull2 (a b : Interval) : Interval :=
  if a.status == 0 && b.status == 0 then ⟨0, fmin a.lo b.lo, fmax a.hi b.hi⟩ else rejected

/-- An enclosure of `-2t(1 - t²) = (t + t)(t² - 1)` at the float `t`. -/
def curvAt (t : Float) : Interval :=
  mul (add (point t) (point t)) (sub (mul (point t) (point t)) (point 1.0))

/-- The float below `1/√3`, the critical point of `-2t(1 - t²)` in `(0, 1)`. -/
def critLo : Float := 0.5773502691896257

/-- The float above `1/√3`. -/
def critHi : Float := 0.5773502691896258

/-- The float below `4/(3√3)`, the largest value of `-2t(1 - t²)` on `[-1, 1]`. -/
def peakLo : Float := 0.7698003589195009

/-- The float above `4/(3√3)`. -/
def peakHi : Float := 0.769800358919501

/-- The interval of `-2t(1 - t²)` for `t` in the accepted interval `y`: the hull of its values at
the ends, of `[-peakHi, -peakLo]` when `y` meets `[critLo, critHi]`, and of `[peakLo, peakHi]` when
`y` meets `[-critHi, -critLo]`. -/
def sharpCurv (y : Interval) : Interval :=
  if y.status == 0 then
    let e := hull2 (curvAt y.lo) (curvAt y.hi)
    let e1 := if y.lo ≤ critHi && critLo ≤ y.hi then hull2 e ⟨0, -peakHi, -peakLo⟩ else e
    if y.lo ≤ -critLo && -critHi ≤ y.hi then hull2 e1 ⟨0, peakLo, peakHi⟩ else e1
  else rejected

/-- The jet of `tanh ∘ z` from the intervals `y` of `tanh z`, `s` of `1 - y²`, and `q` of
`-2y(1 - y²)`: `y' = s z'`, and `y''` the intersection of `q z'² + s z''` with `jetTanh`'s
`s (z'' - (y + y) z'²)` when the latter is accepted, and `q z'² + s z''` otherwise. -/
def jetTanhSharpOf (y s q : Interval) (Z : Jet2) : Jet2 :=
  let w := sq Z.d1
  let A := add (mul q w) (mul s Z.d2)
  let B := mul s (sub Z.d2 (mul (add y y) w))
  ⟨y, mul s Z.d1, if B.status == 0 then intersection A B else A⟩

/-- `jetTanhSharpOf` with the factor intervals of `y`. -/
def jetTanhSharpWith (y : Interval) (Z : Jet2) : Jet2 :=
  jetTanhSharpOf y (tanhSlope y) (sharpCurv y) Z

/-- The jet of `tanh ∘ z` with the derivative factors enclosed by their exact ranges over the value
interval `tanhVal Z.val`, `y' = s z'` and `y''` from `q z'² + s z''` intersected with `jetTanh`'s
second derivative, or `invalidJet` for an operand that is not `jetOk`. -/
def jetTanhSharp (Z : Jet2) : Jet2 :=
  if jetOk Z then jetTanhSharpWith (tanhVal Z.val) Z else invalidJet

end Library.Numerics.Interval.Jets
