module

public import Library.Numerics.Fourier.Functional.Spec
public import Library.Numerics.Fourier.Functional.Program
public import Library.Numerics.Interval.Proof

@[expose] public section

/-!
The statements over the words of a call.  Each word stands for its exact real `val`, the value of
its binary64 bit pattern.  `Input.Valid` states that the twelve words are finite and `zlo ≤ zhi` in
value, `Input.G x z t` is the functional of the layer at the input's reals applied to `z` at the
point `t`, and `Input.Admissible x z` states that `z` is integrable on `[0, 1]` with values between
the reals of `zlo` and `zhi` there.  `Input.center` and `Input.radius` are the ideal enclosure of
`Spec.lean` at the composed coefficients, and `ContainsIdeal` states that a result contains it, the
property of this method.  `EnclosesAll` states the inclusion of the functional for every admissible
function and point.  `Input.scale` and `Input.slack` give the range and the rounding slack of the
acceptance and distance clauses.  `LayerSpec` is the relation of the master theorem.
-/

namespace Library.Numerics.Fourier.Functional

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval MeasureTheory Set

/-- The exact real of a binary64 word. -/
noncomputable abbrev val (f : Float) : ℝ := value f.toBits

/-- The twelve words of an input. -/
def Input.words (x : Input) : List Float :=
  [x.zlo, x.zhi, x.b, x.w, x.r, x.a, x.c, x.d, x.p, x.q0, x.q1, x.q2]

/-- Finite words with `zlo ≤ zhi` in value. -/
def Input.Valid (x : Input) : Prop :=
  (∀ f ∈ x.words, Finite f.toBits) ∧ val x.zlo ≤ val x.zhi

/-- The functional's coefficients at the input's reals. -/
noncomputable def Input.coeffs (x : Input) : Coeffs :=
  ⟨val x.d, val x.p, val x.q0, val x.q1, val x.q2⟩

/-- The layer at the input's reals. -/
noncomputable def Input.layerOf (x : Input) (z : ℝ → ℝ) : ℝ → ℝ :=
  layer (val x.b) (val x.w) (val x.r) (val x.a) (val x.c) z

/-- The quantity to enclose: the functional of the layer of `z` at the point `t`. -/
noncomputable def Input.G (x : Input) (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  functional x.coeffs (x.layerOf z) t

/-- The composed coefficients at the input's reals. -/
noncomputable def Input.composed (x : Input) : Coeffs :=
  compose x.coeffs (val x.b) (val x.w) (val x.r) (val x.a) (val x.c)

/-- The center of the ideal enclosure. -/
noncomputable def Input.center (x : Input) : ℝ := Functional.center (val x.zlo) (val x.zhi) x.composed

/-- The radius of the ideal enclosure. -/
noncomputable def Input.radius (x : Input) : ℝ := Functional.radius (val x.zlo) (val x.zhi) x.composed

/-- A function integrable on `[0, 1]` with values between the input's bounds there. -/
def Input.Admissible (x : Input) (z : ℝ → ℝ) : Prop :=
  IntervalIntegrable z volume 0 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, val x.zlo ≤ z s ∧ z s ≤ val x.zhi

/-- **The property of this method**: the result contains the ideal interval
`[center - radius, center + radius]`. -/
def ContainsIdeal (x : Input) (R : Interval) : Prop :=
  val R.lo ≤ x.center - x.radius ∧ x.center + x.radius ≤ val R.hi

/-- **The inclusion**: the result contains the functional of the layer of every admissible function
at every point of `[0, 1]`. -/
def EnclosesAll (x : Input) (R : Interval) : Prop :=
  ∀ z, x.Admissible z → ∀ t ∈ Icc (0 : ℝ) 1, val R.lo ≤ x.G z t ∧ x.G z t ≤ val R.hi

/-- The sum of the magnitudes of the parameters, plus one. -/
noncomputable def Input.mass (x : Input) : ℝ :=
  1 + |val x.b| + |val x.w| + |val x.r| + |val x.a| + |val x.c| + |val x.d| + |val x.p| +
    |val x.q0| + |val x.q1| + |val x.q2|

/-- The scale of the calculation: `(1 + |zlo| + |zhi|)` times the square of `mass`, which bounds
every product of the program and every product of an absolute rounding floor with the factors that
multiply it later. -/
noncomputable def Input.scale (x : Input) : ℝ := (1 + |val x.zlo| + |val x.zhi|) * x.mass ^ 2

/-- The sum of the magnitudes of the terms of the four composed coefficients. -/
noncomputable def Input.terms (x : Input) : ℝ :=
  |val x.p| * |val x.w| + |val x.p| * |val x.r| + |val x.w + val x.r| * |val x.q0| +
    |val x.p| * |val x.a| + |val x.w| * |val x.q1| +
    (|val x.a| * |val x.q1| + |val x.c| * |val x.q2|) / 2 +
    |val x.p| * |val x.c| + |val x.w| * |val x.q2| +
    (|val x.a| * |val x.q2| + |val x.c| * |val x.q1|) / 2

/-- The rounding slack: a relative part in the magnitudes of the center's terms and of the radius's
terms, and an absolute part in the scale, which covers the outward step of an exact zero
multiplied by the coefficients and the offset. -/
noncomputable def Input.slack (x : Input) : ℝ :=
  (|val x.d| + |val x.p + val x.q0| *
      (|val x.b| + |val x.w + val x.r| * (|val x.zlo| + |val x.zhi|)) +
    (val x.zhi - val x.zlo) / 2 * x.terms) / 2 ^ 44 + x.scale / 2 ^ 1050

/-- The relation of the master theorem: the statuses and their meaning, the zero words of a
failure, the finite ordered ends, the ideal containment and the inclusion of a success, and on the
range `scale ≤ 2^880` acceptance and the distance of each end from the ideal interval. -/
def LayerSpec (x : Input) (R : Interval) : Prop :=
  (R.status = 0 ∨ R.status = 1 ∨ R.status = 3) ∧
  (R.status = 3 ↔ ¬ x.Valid) ∧
  (R.status = 1 ↔ x.Valid ∧ (core x).status ≠ 0) ∧
  (R.status = 1 → x.Valid ∧ 2 ^ 880 < x.scale) ∧
  (R.status ≠ 0 → R.lo.toBits = 0 ∧ R.hi.toBits = 0) ∧
  (R.status = 0 → x.Valid ∧ Finite R.lo.toBits ∧ Finite R.hi.toBits ∧ val R.lo ≤ val R.hi ∧
    ContainsIdeal x R ∧ EnclosesAll x R) ∧
  (x.Valid → x.scale ≤ 2 ^ 880 →
    R.status = 0 ∧ x.center - x.radius - x.slack ≤ val R.lo ∧
      val R.hi ≤ x.center + x.radius + x.slack)

end Library.Numerics.Fourier.Functional
