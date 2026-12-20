module

public import Library.Numerics.Fourier.Functional.Claims
public import Library.Numerics.Interval.ArithEncloses
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
Soundness and statuses of `layerFunctional`.  The inclusion theorems of the interval library carry
the points of the input to the program's intervals: `enc_coeffP` to `enc_coeffQ2` enclose the
composed coefficients, `enc_center` the center, and `enc_spread` the radius of the ideal interval.
`core_sound` adds `[-e, e]` for the upper end `e` of the radius to the center, so an accepted core
holds every real within the radius of the center: the ideal interval (`ContainsIdeal`) and, by
`functional_layer_bound`, the functional of every admissible function at every point
(`EnclosesAll`).  `valid_iff` is the converse of the input check, and `layerFunctional_sound` states
the status clauses of `LayerSpec`.
-/

namespace Library.Numerics.Fourier.Functional

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval MeasureTheory Set

set_option exponentiation.threshold 4096

theorem encloses_of_eq {i : Interval} {a b : ℝ} (h : Encloses i a) (e : a = b) : Encloses i b :=
  e ▸ h

theorem enc_point (f : Float) : Encloses (point f) (val f) := fun h => (point_sound h).2

theorem enc_half : Encloses (point 0.5) (1 / 2) :=
  encloses_of_eq (enc_point 0.5) Library.Numerics.Polynomial.half_value.2

theorem enc_coeffP (x : Input) : Encloses (coeffP x) x.composed.p :=
  encloses_of_eq (encloses_mul (enc_point x.p) (enc_point x.w)) (by
    simp only [Input.composed, compose, Input.coeffs])

theorem enc_coeffQ0 (x : Input) : Encloses (coeffQ0 x) x.composed.q₀ :=
  encloses_of_eq (encloses_add (encloses_mul (enc_point x.p) (enc_point x.r))
    (encloses_mul (encloses_add (enc_point x.w) (enc_point x.r)) (enc_point x.q0))) (by
    simp only [Input.composed, compose, Input.coeffs])

theorem enc_coeffQ1 (x : Input) : Encloses (coeffQ1 x) x.composed.q₁ :=
  encloses_of_eq (encloses_add (encloses_add (encloses_mul (enc_point x.p) (enc_point x.a))
      (encloses_mul (enc_point x.w) (enc_point x.q1)))
    (encloses_mul (encloses_add (encloses_mul (enc_point x.a) (enc_point x.q1))
      (encloses_mul (enc_point x.c) (enc_point x.q2))) enc_half)) (by
    simp only [Input.composed, compose, Input.coeffs]; ring)

theorem enc_coeffQ2 (x : Input) : Encloses (coeffQ2 x) x.composed.q₂ :=
  encloses_of_eq (encloses_add (encloses_sub (encloses_mul (enc_point x.w) (enc_point x.q2))
      (encloses_mul (enc_point x.p) (enc_point x.c)))
    (encloses_mul (encloses_sub (encloses_mul (enc_point x.a) (enc_point x.q2))
      (encloses_mul (enc_point x.c) (enc_point x.q1))) enc_half)) (by
    simp only [Input.composed, compose, Input.coeffs]; ring)

theorem enc_halfWidth (x : Input) : Encloses (halfWidth x) ((val x.zhi - val x.zlo) / 2) :=
  encloses_of_eq (encloses_mul (encloses_sub (enc_point x.zhi) (enc_point x.zlo)) enc_half) (by ring)

theorem enc_center (x : Input) : Encloses (centerWith x (halfWidth x)) x.center :=
  encloses_of_eq (encloses_add (enc_point x.d) (encloses_mul (encloses_add (enc_point x.p) (enc_point x.q0))
    (encloses_add (enc_point x.b) (encloses_mul (encloses_add (enc_point x.w) (enc_point x.r))
      (encloses_add (enc_point x.zlo) (enc_halfWidth x)))))) (by
    simp only [Input.center, Input.composed, center_compose, Input.coeffs]; ring)

theorem enc_spread (x : Input) : Encloses (spread x) x.radius :=
  encloses_of_eq (encloses_mul (enc_halfWidth x)
    (encloses_add (encloses_add (encloses_abs (enc_coeffP x)) (encloses_abs (enc_coeffQ0 x)))
      (encloses_add (encloses_abs (enc_coeffQ1 x)) (encloses_abs (enc_coeffQ2 x))))) (by
    simp only [Input.radius, radius]; ring)

theorem radius_nonneg {x : Input} (hle : val x.zlo ≤ val x.zhi) : 0 ≤ x.radius := by
  unfold Input.radius radius
  apply mul_nonneg
  · linarith
  · positivity

theorem core_eq (x : Input) : core x =
    if (spread x).status == 0 then
      add (centerWith x (halfWidth x)) (make (-(spread x).hi) (spread x).hi)
    else rejected := rfl

/-- An accepted core holds every real within the radius of the center. -/
theorem core_sound {x : Input} (hle : val x.zlo ≤ val x.zhi) (h : (core x).status = 0) :
    Finite (core x).lo.toBits ∧ Finite (core x).hi.toBits ∧
      ∀ t, |t - x.center| ≤ x.radius → val (core x).lo ≤ t ∧ t ≤ val (core x).hi := by
  rw [core_eq] at h ⊢
  by_cases he : (spread x).status == 0
  · simp only [he, ite_true] at h ⊢
    obtain ⟨hcs, hms, hadd⟩ := add_sound h
    obtain ⟨-, -, -, hmk⟩ := make_sound hms
    have cE := enc_spread x (beq_iff_eq.mp he)
    have cC := enc_center x hcs
    obtain ⟨-, nv⟩ := neg_value cE.2.2.1
    have key : ∀ t, |t| ≤ x.radius →
        Contains (add (centerWith x (halfWidth x)) (make (-(spread x).hi) (spread x).hi))
          (x.center + t) := by
      intro t ht
      have h1 := abs_le.mp ht
      have h2 := cE.2.2.2.2
      exact hadd _ _ cC (hmk t (by rw [nv]; linarith) (by linarith))
    have r0 := radius_nonneg hle
    obtain ⟨-, fl, fh, -, -⟩ := key 0 (by simpa using r0)
    refine ⟨fl, fh, fun t ht => ?_⟩
    obtain ⟨-, -, -, l, u⟩ := key (t - x.center) ht
    constructor <;> linarith
  · simp only [he, Bool.false_eq_true, ite_false] at h
    exact absurd h (by decide)

/-- The converse of the input check. -/
theorem valid_iff (x : Input) : valid x = true ↔ x.Valid := by
  unfold valid
  simp only [Bool.and_eq_true]
  simp only [finite_iff]
  simp only [decide_eq_true_eq, Input.Valid, Input.words, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hle⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by simp⟩,
      (le_iff_value h1 h2).mp hle⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩, hle⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
      (le_iff_value h1 h2).mpr hle⟩

/-- The three outcomes of the export. -/
theorem layerFunctional_cases (x : Input) :
    (valid x = true ∧ (core x).status = 0 ∧ layerFunctional x = core x) ∨
      (valid x = true ∧ (core x).status ≠ 0 ∧ layerFunctional x = ⟨1, 0, 0⟩) ∨
      (valid x = false ∧ layerFunctional x = ⟨3, 0, 0⟩) := by
  unfold layerFunctional
  by_cases hv : valid x = true
  · by_cases hc : (core x).status = 0
    · exact Or.inl ⟨hv, hc, by simp [hv, hc]⟩
    · exact Or.inr (Or.inl ⟨hv, hc, by simp [hv, hc]⟩)
  · simp only [Bool.not_eq_true] at hv
    exact Or.inr (Or.inr ⟨hv, by simp [hv]⟩)

theorem zero_float_bits : (0 : Float).toBits = 0 := by decide +kernel

/-- The inclusion of the functional for every admissible function from an accepted core. -/
theorem core_enclosesAll {x : Input} (hle : val x.zlo ≤ val x.zhi) (h : (core x).status = 0) :
    EnclosesAll x (core x) := by
  obtain ⟨-, -, hin⟩ := core_sound hle h
  intro z ⟨hz, hzb⟩ t ht
  apply hin
  exact functional_layer_bound hz hzb ht x.coeffs _ _ _ _ _

/-- The ideal interval from an accepted core. -/
theorem core_containsIdeal {x : Input} (hle : val x.zlo ≤ val x.zhi) (h : (core x).status = 0) :
    ContainsIdeal x (core x) := by
  obtain ⟨-, -, hin⟩ := core_sound hle h
  have r0 := radius_nonneg hle
  have a := hin (x.center - x.radius) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg r0])
  have b := hin (x.center + x.radius) (by rw [add_sub_cancel_left, abs_of_nonneg r0])
  exact ⟨a.1, b.2⟩

/-- **The status clauses of `LayerSpec`.**  The status is 0, 1, or 3; 3 exactly for an invalid
input; 1 exactly for a valid input whose interval calculation rejects an operation; a failure has
the ends `+0`; and a success has a valid input, finite ordered ends, the ideal interval, and the
inclusion of the functional for every admissible function and point. -/
theorem layerFunctional_sound (x : Input) :
    let R := layerFunctional x
    (R.status = 0 ∨ R.status = 1 ∨ R.status = 3) ∧
    (R.status = 3 ↔ ¬ x.Valid) ∧
    (R.status = 1 ↔ x.Valid ∧ (core x).status ≠ 0) ∧
    (R.status ≠ 0 → R.lo.toBits = 0 ∧ R.hi.toBits = 0) ∧
    (R.status = 0 → x.Valid ∧ Finite R.lo.toBits ∧ Finite R.hi.toBits ∧ val R.lo ≤ val R.hi ∧
      ContainsIdeal x R ∧ EnclosesAll x R) := by
  intro R
  rcases layerFunctional_cases x with ⟨hv, hc, e⟩ | ⟨hv, hc, e⟩ | ⟨hv, e⟩
  · have hV := (valid_iff x).mp hv
    obtain ⟨fl, fh, hin⟩ := core_sound hV.2 hc
    have ord := hin x.center (by simpa using radius_nonneg hV.2)
    simp only [R, e]
    refine ⟨by simp [hc], by simp [hc, hV], by simp [hc], by simp [hc], fun _ =>
      ⟨hV, fl, fh, ord.1.trans ord.2, core_containsIdeal hV.2 hc, core_enclosesAll hV.2 hc⟩⟩
  · have hV := (valid_iff x).mp hv
    simp only [R, e]
    refine ⟨by simp, by simp [hV], by simp [hV, hc], fun _ =>
      ⟨zero_float_bits, zero_float_bits⟩, by simp⟩
  · have hV : ¬ x.Valid := fun h => by rw [(valid_iff x).mpr h] at hv; exact absurd hv (by decide)
    simp only [R, e]
    refine ⟨by simp, by simp [hV], by simp [hV], fun _ =>
      ⟨zero_float_bits, zero_float_bits⟩, by simp⟩

end Library.Numerics.Fourier.Functional
