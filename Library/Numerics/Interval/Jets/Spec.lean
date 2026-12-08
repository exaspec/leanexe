module

public import Library.Numerics.Interval.Jets.Program
public import Library.Numerics.Interval.Proof
public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec

@[expose] public section

/-!
The specification of the jet family.  `JetOn J a b f` relates a jet to a real function on the
closed cell `[a, b]`: around every point `x` of the cell `f` has the derivative `f₁ y` at every
point `y` of a neighborhood of `x`, `f₁` has the derivative `f₂ x` at `x`, and the three intervals
contain `f x`, `f₁ x`, and `f₂ x`.  `f` is defined on all of `ℝ`, so the derivatives at the cell's
ends are the two-sided derivatives of `f` and `f'` on a neighborhood of the cell, and `f₁` and `f₂`
are `f'` and `f''` at every point of the closed cell (`JetOn.deriv_mem`, `JetOn.deriv2_mem` of
`RealProof.lean`).  `JetBox` states the same for a
vector function and the boxes of a `JetVec`.  `Near` places an interval's ends within a distance of
exact ends, and `mulLo` and `mulHi` are the ends of the exact product of two intervals, so the
relations below state each result's distance from exact interval arithmetic on its operands.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open scoped Matrix

/-- All three intervals of the jet are accepted. -/
def Accepted (J : Jet2) : Prop := J.val.status = 0 ∧ J.d1.status = 0 ∧ J.d2.status = 0

/-- Every interval of the jet has status 3, the result for an invalid operand. -/
def Invalid (J : Jet2) : Prop := J.val.status = 3 ∧ J.d1.status = 3 ∧ J.d2.status = 3

/-- The jet `J` encloses the real function `f` on the closed cell `[a, b]`. -/
def JetOn (J : Jet2) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ, ∀ x ∈ Set.Icc a b, (∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y) ∧
    HasDerivAt f₁ (f₂ x) x ∧ Contains J.val (f x) ∧ Contains J.d1 (f₁ x) ∧ Contains J.d2 (f₂ x)

/-- The value of the lower end of an interval. -/
noncomputable def lo (I : Interval) : ℝ := value I.lo.toBits

/-- The value of the upper end of an interval. -/
noncomputable def hi (I : Interval) : ℝ := value I.hi.toBits

/-- The larger magnitude of the two ends. -/
noncomputable def mag (I : Interval) : ℝ := max |lo I| |hi I|

/-- The lower end of the exact product of two intervals, the least of the four corner products. -/
noncomputable def mulLo (I J : Interval) : ℝ :=
  min (min (lo I * lo J) (lo I * hi J)) (min (hi I * lo J) (hi I * hi J))

/-- The upper end of the exact product of two intervals. -/
noncomputable def mulHi (I J : Interval) : ℝ :=
  max (max (lo I * lo J) (lo I * hi J)) (max (hi I * lo J) (hi I * hi J))

/-- An accepted interval with finite ends in order. -/
def Proper (I : Interval) : Prop :=
  I.status = 0 ∧ Finite I.lo.toBits ∧ Finite I.hi.toBits ∧ lo I ≤ hi I

/-- A valid operand: three `Proper` intervals. -/
def JetValid (J : Jet2) : Prop := Proper J.val ∧ Proper J.d1 ∧ Proper J.d2

/-- An interval that is `Proper` or rejected with status 1. -/
def WellFormed (I : Interval) : Prop := Proper I ∨ I.status = 1

/-- An operand that the jet operations take: three `WellFormed` intervals. -/
def JetWellFormed (J : Jet2) : Prop := WellFormed J.val ∧ WellFormed J.d1 ∧ WellFormed J.d2

/-- `I` has finite ends whose values lie within `e` of `l` and `u`. -/
def Near (I : Interval) (l u e : ℝ) : Prop :=
  Finite I.lo.toBits ∧ Finite I.hi.toBits ∧ |lo I - l| ≤ e ∧ |hi I - u| ≤ e

/-- The three intervals of `J` are `Proper` with ends of magnitude at most `B`. -/
def Small (J : Jet2) (B : ℝ) : Prop :=
  ∀ I ∈ [J.val, J.d1, J.d2], Proper I ∧ mag I ≤ B

/-- The relation of `jetConst`: every interval of the result has status 3 exactly for a nonfinite
`c`; the result is accepted exactly for a finite `c`, and then holds the point intervals of `c`, 0,
and 0 and encloses the constant function `c` on every cell. -/
def JetConstSpec (c : Float) (R : Jet2) : Prop :=
  (Invalid R ↔ ¬Finite c.toBits) ∧
  (Accepted R ↔ Finite c.toBits) ∧
  (Accepted R → lo R.val = value c.toBits ∧ hi R.val = value c.toBits ∧ lo R.d1 = 0 ∧
    hi R.d1 = 0 ∧ lo R.d2 = 0 ∧ hi R.d2 = 0 ∧ ∀ a b, JetOn R a b fun _ => value c.toBits)

/-- The relation of `jetAdd`: every interval of the result has status 3 exactly when an operand is
not `JetWellFormed`, and status 0 or 1 otherwise; an accepted result has valid operands, encloses
`f + g` on every cell on which the operands enclose `f` and `g`, and each end lies within
`(mag + mag) / 2^51 + 2^-1074` of the exact sum of the operands' ends; valid operands of magnitude
at most `2^888` give an accepted result. -/
def JetAddSpec (A B R : Jet2) : Prop :=
  (Invalid R ↔ ¬(JetWellFormed A ∧ JetWellFormed B)) ∧
  (JetWellFormed A ∧ JetWellFormed B → ∀ I ∈ [R.val, R.d1, R.d2], I.status = 0 ∨ I.status = 1) ∧
  (Accepted R → JetValid A ∧ JetValid B ∧
    (∀ a b f g, JetOn A a b f → JetOn B a b g → JetOn R a b (f + g)) ∧
    (∀ p ∈ [(A.val, B.val, R.val), (A.d1, B.d1, R.d1), (A.d2, B.d2, R.d2)],
      Near p.2.2 (lo p.1 + lo p.2.1) (hi p.1 + hi p.2.1)
        ((mag p.1 + mag p.2.1) / 2 ^ 51 + 1 / 2 ^ 1074))) ∧
  (Small A (2 ^ 888) → Small B (2 ^ 888) → Accepted R)

/-- The relation of `jetMul`: every interval of the result has status 3 exactly when an operand is
not `JetWellFormed`, and status 0 or 1 otherwise; an accepted result has valid operands and encloses
`f g` on every cell on which the operands enclose `f` and `g`; its value lies within
`|f| |g| / 2^51 + 2^-1073` of the exact interval product, its first derivative within
`(|f'| |g| + |f| |g'|) / 2^49 + 2^-1071` of the exact interval sum `f' g + f g'`, and its second
derivative within `(|f''| |g| + 2 |f'| |g'| + |f| |g''|) / 2^48 + 2^-1068` of the exact
`f'' g + 2 f' g' + f g''`, each magnitude `mag` of the operand's interval; valid operands of
magnitude at most `2^200` give an accepted result. -/
def JetMulSpec (A B R : Jet2) : Prop :=
  (Invalid R ↔ ¬(JetWellFormed A ∧ JetWellFormed B)) ∧
  (JetWellFormed A ∧ JetWellFormed B → ∀ I ∈ [R.val, R.d1, R.d2], I.status = 0 ∨ I.status = 1) ∧
  (Accepted R → JetValid A ∧ JetValid B ∧
    (∀ a b f g, JetOn A a b f → JetOn B a b g → JetOn R a b (f * g)) ∧
    Near R.val (mulLo A.val B.val) (mulHi A.val B.val)
      (mag A.val * mag B.val / 2 ^ 51 + 1 / 2 ^ 1073) ∧
    Near R.d1 (mulLo A.d1 B.val + mulLo A.val B.d1) (mulHi A.d1 B.val + mulHi A.val B.d1)
      ((mag A.d1 * mag B.val + mag A.val * mag B.d1) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
    Near R.d2 (mulLo A.d2 B.val + 2 * mulLo A.d1 B.d1 + mulLo A.val B.d2)
      (mulHi A.d2 B.val + 2 * mulHi A.d1 B.d1 + mulHi A.val B.d2)
      ((mag A.d2 * mag B.val + 2 * (mag A.d1 * mag B.d1) + mag A.val * mag B.d2) / 2 ^ 48 +
        1 / 2 ^ 1068)) ∧
  (Small A (2 ^ 200) → Small B (2 ^ 200) → Accepted R)

/-- The vector function `z` has its values and derivatives in the boxes of the six arrays on the
closed cell `[a, b]`, as `JetOn` for each coordinate. -/
def JetBox (n : ℕ) (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (a b : ℝ)
    (z : ℝ → Fin n → ℝ) : Prop :=
  ∃ z₁ z₂ : ℝ → Fin n → ℝ, ∀ x ∈ Set.Icc a b, (∀ᶠ y in nhds x, HasDerivAt z (z₁ y) y) ∧
    HasDerivAt z₁ (z₂ x) x ∧
    z x ∈ Set.Icc (vec n vlo) (vec n vhi) ∧ z₁ x ∈ Set.Icc (vec n d1lo) (vec n d1hi) ∧
    z₂ x ∈ Set.Icc (vec n d2lo) (vec n d2hi)

/-- Valid input of `jetAffine`: `ValidAffine` of the interval affine maps for the values and
`ValidMatVec` for each derivative box. -/
def ValidJetAffine (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : ℕ) : Prop :=
  ValidAffine W b vlo vhi m n ∧ ValidMatVec W d1lo d1hi m n ∧ ValidMatVec W d2lo d2hi m n

/-- The relation of `jetAffine`: the status is 0, 1, or 3, and 3 exactly for invalid input; an
accepted result has six arrays of `m` finite ends and encloses `t ↦ W z(t) + b` on every cell on
which the input boxes enclose `z`; each end of the values lies within the distance of the interval
affine map `(n + 1) ((Sᵢ + |bᵢ|) / 2^49 + 2^-1071)` of `W⁺ l + W⁻ u + b` or `W⁺ u + W⁻ l + b`, and
each end of a derivative within `n (Sᵢ / 2^49 + 2^-1071)` of the same bounds without `b`, where
`Sᵢ` is the magnitude of row `i` on the value box for the values and on the derivative's box for a
derivative; valid input whose rows have magnitudes at most `2^898` with `|bᵢ|` added for the values
is accepted. -/
def JetAffineSpec (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : ℕ) (r : JetVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n) ∧
  (r.status = 0 → ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n ∧
    (∀ xs ∈ [r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi],
      xs.size = m ∧ ∀ i < m, Finite xs[i]!.toBits) ∧
    (∀ a c z, JetBox n vlo vhi d1lo d1hi d2lo d2hi a c z →
      JetBox m r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi a c fun t => mat m n W *ᵥ z t + vec m b) ∧
    ∀ i : Fin m,
      |vec m r.vlo i - affLower (mat m n W) (vec m b) (vec n vlo) (vec n vhi) i| ≤
        (n + 1) * ((magnitude (mat m n W i) (vec n vlo) (vec n vhi) + |vec m b i|) / 2 ^ 49 +
          1 / 2 ^ 1071) ∧
      |vec m r.vhi i - affUpper (mat m n W) (vec m b) (vec n vlo) (vec n vhi) i| ≤
        (n + 1) * ((magnitude (mat m n W i) (vec n vlo) (vec n vhi) + |vec m b i|) / 2 ^ 49 +
          1 / 2 ^ 1071) ∧
      |vec m r.d1lo i - affLower (mat m n W) 0 (vec n d1lo) (vec n d1hi) i| ≤
        n * (magnitude (mat m n W i) (vec n d1lo) (vec n d1hi) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |vec m r.d1hi i - affUpper (mat m n W) 0 (vec n d1lo) (vec n d1hi) i| ≤
        n * (magnitude (mat m n W i) (vec n d1lo) (vec n d1hi) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |vec m r.d2lo i - affLower (mat m n W) 0 (vec n d2lo) (vec n d2hi) i| ≤
        n * (magnitude (mat m n W i) (vec n d2lo) (vec n d2hi) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |vec m r.d2hi i - affUpper (mat m n W) 0 (vec n d2lo) (vec n d2hi) i| ≤
        n * (magnitude (mat m n W i) (vec n d2lo) (vec n d2hi) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
  (ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n →
    (∀ i : Fin m, magnitude (mat m n W i) (vec n vlo) (vec n vhi) + |vec m b i| ≤ 2 ^ 898 ∧
      magnitude (mat m n W i) (vec n d1lo) (vec n d1hi) ≤ 2 ^ 898 ∧
      magnitude (mat m n W i) (vec n d2lo) (vec n d2hi) ≤ 2 ^ 898) →
    r.status = 0)

/-- The relation of `jetTanh`: every interval of the result has status 3 exactly when the operand
is not `JetWellFormed`, and status 0 or 1 otherwise; an accepted result has a valid operand, encloses
`t ↦ tanh (z t)` on every cell on which the operand encloses `z`, and has a value interval within
the range `[-1, 1]` of `tanh`; a valid operand of magnitude at most `2^200` gives an accepted
result. -/
def JetTanhSpec (Z R : Jet2) : Prop :=
  (Invalid R ↔ ¬JetWellFormed Z) ∧
  (JetWellFormed Z → ∀ I ∈ [R.val, R.d1, R.d2], I.status = 0 ∨ I.status = 1) ∧
  (Accepted R → JetValid Z ∧
    (∀ a b z, JetOn Z a b z → JetOn R a b fun t => Real.tanh (z t)) ∧
    -1 ≤ lo R.val ∧ hi R.val ≤ 1) ∧
  (Small Z (2 ^ 200) → Accepted R)

end Library.Numerics.Interval.Jets
