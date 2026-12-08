module

public import Library.Numerics.Interval.Jets.SharpRange
public import Library.Numerics.Interval.Elementary.SetProof

@[expose] public section

/-!
`jetTanhSharp` against `JetTanhSharpSpec`.  The calculus is `jetOn_tanh` of `RealProof.lean`, with
`(1 - t²)(z'' - 2t z'²) = curvOf t · z'² + slopeOf t · z''`.  The second derivative is `pick` of the
two forms, which encloses what both enclose, and `d2_common` shows that their intersection is not
empty when both are accepted.  The distances combine the factors'
witnesses of `SharpRange.lean` through the corners of the interval products (`corner_witness`) with
the interval library's rounding (`mul_near`, `add_near`), and the value interval's distance is
`tanhVal_near`.  The acceptance proof applies the polynomial family's `Bounded` at each step, from
the factors' bounds `|s|, |q| ≤ 1`, whatever the operand's value interval.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded Bounded.mono point_bounded)

set_option exponentiation.threshold 4096

/-! ### Corners -/

theorem min4_cases (p q r s : ℝ) :
    min (min p q) (min r s) = p ∨ min (min p q) (min r s) = q ∨
      min (min p q) (min r s) = r ∨ min (min p q) (min r s) = s := by
  rcases min_choice p q with h1 | h1 <;> rcases min_choice r s with h2 | h2 <;>
    rcases min_choice (min p q) (min r s) with h3 | h3 <;> rw [h3] <;> simp [h1, h2]

theorem max4_cases (p q r s : ℝ) :
    max (max p q) (max r s) = p ∨ max (max p q) (max r s) = q ∨
      max (max p q) (max r s) = r ∨ max (max p q) (max r s) = s := by
  rcases max_choice p q with h1 | h1 <;> rcases max_choice r s with h2 | h2 <;>
    rcases max_choice (max p q) (max r s) with h3 | h3 <;> rw [h3] <;> simp [h1, h2]

/-- When the ends of `I` lie within `eI` of `a₁` and `a₂` and those of `J` within `eJ` of `b₁` and
`b₂`, each end of the exact product of `I` and `J` lies within `eI BJ + BA eJ` of a product
`a b` of one of the `aᵢ` with one of the `bⱼ`. -/
theorem corner_witness {I J : Interval} {a₁ a₂ b₁ b₂ eI eJ BJ BA : ℝ}
    (h1 : |lo I - a₁| ≤ eI) (h2 : |hi I - a₂| ≤ eI) (h3 : |lo J - b₁| ≤ eJ)
    (h4 : |hi J - b₂| ≤ eJ) (hJ1 : |lo J| ≤ BJ) (hJ2 : |hi J| ≤ BJ) (hA1 : |a₁| ≤ BA)
    (hA2 : |a₂| ≤ BA) :
    (∃ a b, (a = a₁ ∨ a = a₂) ∧ (b = b₁ ∨ b = b₂) ∧ |mulLo I J - a * b| ≤ eI * BJ + BA * eJ) ∧
      (∃ a b, (a = a₁ ∨ a = a₂) ∧ (b = b₁ ∨ b = b₂) ∧
        |mulHi I J - a * b| ≤ eI * BJ + BA * eJ) := by
  have c : ∀ x a y b : ℝ, |x - a| ≤ eI → |y - b| ≤ eJ → |y| ≤ BJ → |a| ≤ BA →
      |x * y - a * b| ≤ eI * BJ + BA * eJ := by
    intro x a y b hx hy hyB haB
    have e : x * y - a * b = (x - a) * y + a * (y - b) := by ring
    rw [e]
    have hBA : 0 ≤ BA := (abs_nonneg a).trans haB
    have heI : 0 ≤ eI := (abs_nonneg _).trans hx
    calc |(x - a) * y + a * (y - b)| ≤ |x - a| * |y| + |a| * |y - b| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ eI * BJ + BA * eJ :=
          add_le_add (mul_le_mul hx hyB (abs_nonneg _) heI)
            (mul_le_mul haB hy (abs_nonneg _) hBA)
  have k1 := c _ _ _ _ h1 h3 hJ1 hA1
  have k2 := c _ _ _ _ h1 h4 hJ2 hA1
  have k3 := c _ _ _ _ h2 h3 hJ1 hA2
  have k4 := c _ _ _ _ h2 h4 hJ2 hA2
  have dl := min4_dist k1 k2 k3 k4
  have dh := max4_dist k1 k2 k3 k4
  constructor
  · rcases min4_cases (a₁ * b₁) (a₁ * b₂) (a₂ * b₁) (a₂ * b₂) with e | e | e | e <;>
      rw [e] at dl <;> unfold mulLo
    · exact ⟨a₁, b₁, Or.inl rfl, Or.inl rfl, dl⟩
    · exact ⟨a₁, b₂, Or.inl rfl, Or.inr rfl, dl⟩
    · exact ⟨a₂, b₁, Or.inr rfl, Or.inl rfl, dl⟩
    · exact ⟨a₂, b₂, Or.inr rfl, Or.inr rfl, dl⟩
  · rcases max4_cases (a₁ * b₁) (a₁ * b₂) (a₂ * b₁) (a₂ * b₂) with e | e | e | e <;>
      rw [e] at dh <;> unfold mulHi
    · exact ⟨a₁, b₁, Or.inl rfl, Or.inl rfl, dh⟩
    · exact ⟨a₁, b₂, Or.inl rfl, Or.inr rfl, dh⟩
    · exact ⟨a₂, b₁, Or.inr rfl, Or.inl rfl, dh⟩
    · exact ⟨a₂, b₂, Or.inr rfl, Or.inr rfl, dh⟩

/-- A factor interval with witnesses and containment on `[a, b]`: each end lies within `ε` of the
factor at a point of `[a, b]`. -/
theorem ends_of_wit {F : Interval} {f : ℝ → ℝ} {a b ε : ℝ} (hW : Wit F f a b ε)
    (hc : ∀ t ∈ Set.Icc a b, lo F ≤ f t ∧ f t ≤ hi F) :
    (∃ t ∈ Set.Icc a b, |lo F - f t| ≤ ε) ∧ (∃ t ∈ Set.Icc a b, |hi F - f t| ≤ ε) := by
  obtain ⟨-, -, -, ⟨t1, m1, l1⟩, ⟨t2, m2, u2⟩⟩ := hW
  exact ⟨⟨t1, m1, abs_le.mpr ⟨by linarith, by linarith [(hc t1 m1).1]⟩⟩,
    ⟨t2, m2, abs_le.mpr ⟨by linarith [(hc t2 m2).2], by linarith⟩⟩⟩

/-! ### The two forms of the second derivative -/

/-- The sharp second derivative `q z'² + s z''`. -/
def sharpD2 (s q : Interval) (Z : Jet2) : Interval := add (mul q (sq Z.d1)) (mul s Z.d2)

/-- `jetTanh`'s second derivative `s (z'' - (y + y) z'²)`. -/
def tanhD2 (y s : Interval) (Z : Jet2) : Interval := mul s (sub Z.d2 (mul (add y y) (sq Z.d1)))

/-- The intersection of `A` with `B` when `B` is accepted, and `A` otherwise. -/
def pick (A B : Interval) : Interval := if B.status == 0 then intersection A B else A

theorem jetTanhSharpOf_d2_pick (y s q : Interval) (Z : Jet2) :
    (jetTanhSharpOf y s q Z).d2 = pick (sharpD2 s q Z) (tanhD2 y s Z) := rfl

theorem jetTanhOf_d2 (y s : Interval) (Z : Jet2) : (jetTanhOf y s Z).d2 = tanhD2 y s Z := rfl

/-- `pick` encloses every quantity that both operands enclose. -/
theorem encloses_pick {A B : Interval} {x : ℝ} (hA : Encloses A x) (hB : Encloses B x) :
    Encloses (pick A B) x := by
  unfold pick
  split
  · exact encloses_intersection hA hB
  · exact hA

/-- `pick` of an interval of status 0 or 1 with an accepted interval that shares a point with it
whenever both are accepted has status 0 or 1. -/
theorem pick_status01 {A B : Interval} (hA : A.status = 0 ∨ A.status = 1)
    (hc : A.status = 0 → B.status = 0 → ∃ x, Contains A x ∧ Contains B x) :
    (pick A B).status = 0 ∨ (pick A B).status = 1 := by
  unfold pick
  by_cases hB : B.status = 0
  · rw [ite_eq_left (by simpa using hB)]
    rcases hA with h0 | h1
    · obtain ⟨x, ca, cb⟩ := hc h0 hB
      exact Or.inl (intersection_accepted ca cb)
    · exact Or.inr (intersection_rejected (Or.inl (by rw [h1]; decide)))
  · rw [ite_eq_right (by simpa using hB)]
    exact hA

/-- An accepted `pick` comes from an accepted `A`, and its ends are at least as tight as those of
`A` and, when `B` is accepted, as those of `B`. -/
theorem pick_ends {A B : Interval}
    (hc : A.status = 0 → B.status = 0 → ∃ x, Contains A x ∧ Contains B x)
    (h : (pick A B).status = 0) :
    A.status = 0 ∧ lo A ≤ lo (pick A B) ∧ hi (pick A B) ≤ hi A ∧
      (B.status = 0 → lo B ≤ lo (pick A B) ∧ hi (pick A B) ≤ hi B) := by
  unfold pick at h ⊢
  by_cases hB : B.status = 0
  · rw [ite_eq_left (by simpa using hB)] at h ⊢
    obtain ⟨sA, -, -⟩ := intersection_sound h
    obtain ⟨x, ca, cb⟩ := hc sA hB
    obtain ⟨el, eh⟩ := intersection_values ca cb h
    unfold lo hi
    rw [el, eh]
    exact ⟨sA, le_max_left _ _, min_le_left _ _, fun _ => ⟨le_max_right _ _, min_le_right _ _⟩⟩
  · rw [ite_eq_right (by simpa using hB)] at h ⊢
    exact ⟨h, le_rfl, le_rfl, fun h' => absurd h' hB⟩

/-! ### Soundness -/

/-- The soundness of `jetTanhSharpOf` for intervals `y`, `s`, and `q` that enclose `tanh x`,
`1 - tanh² x`, and `curvOf (tanh x)` at every point `x` of the operand's value interval. -/
theorem jetTanhSharpOf_sound {y s q : Interval} {Z : Jet2}
    (hy : ∀ x, Contains Z.val x → Encloses y (Real.tanh x))
    (hs : ∀ x, Contains Z.val x → Encloses s (1 - Real.tanh x * Real.tanh x))
    (hq : ∀ x, Contains Z.val x → Encloses q (curvOf (Real.tanh x)))
    (h : Accepted (jetTanhSharpOf y s q Z)) :
    ∀ a b z, JetOn Z a b z → JetOn (jetTanhSharpOf y s q Z) a b fun t => Real.tanh (z t) := by
  obtain ⟨s0, s1, s2⟩ := h
  intro a b z hz
  refine jetOn_tanh (fun x cx => hy x cx s0) (fun x x₁ cx cx1 => ?_)
    (fun x x₁ x₂ cx cx1 cx2 => ?_) hz
  · have e : (1 - Real.tanh x ^ 2) * x₁ = (1 - Real.tanh x * Real.tanh x) * x₁ := by ring
    rw [e]
    exact encloses_mul (hs x cx) (fun _ => cx1) s1
  · have eA : (1 - Real.tanh x ^ 2) * (x₂ - 2 * Real.tanh x * x₁ ^ 2) =
        curvOf (Real.tanh x) * (x₁ * x₁) + (1 - Real.tanh x * Real.tanh x) * x₂ := by
      unfold curvOf; ring
    have eB : (1 - Real.tanh x ^ 2) * (x₂ - 2 * Real.tanh x * x₁ ^ 2) =
        (1 - Real.tanh x * Real.tanh x) * (x₂ - (Real.tanh x + Real.tanh x) * (x₁ * x₁)) := by
      ring
    have hA : Encloses (sharpD2 s q Z) ((1 - Real.tanh x ^ 2) * (x₂ - 2 * Real.tanh x * x₁ ^ 2)) := by
      rw [eA]
      exact encloses_add (encloses_mul (hq x cx) (encloses_sq (fun _ => cx1)))
        (encloses_mul (hs x cx) (fun _ => cx2))
    have hB : Encloses (tanhD2 y s Z) ((1 - Real.tanh x ^ 2) * (x₂ - 2 * Real.tanh x * x₁ ^ 2)) := by
      rw [eB]
      exact encloses_mul (hs x cx) (encloses_sub (fun _ => cx2)
        (encloses_mul (encloses_add (hy x cx) (hy x cx)) (encloses_sq (fun _ => cx1))))
    exact encloses_pick hA hB s2

/-! ### The jet's facts -/

theorem jetTanhSharp_eq_of (Z : Jet2) (h : jetOk Z = true) :
    jetTanhSharp Z = jetTanhSharpOf (tanhVal Z.val) (tanhSlope (tanhVal Z.val))
      (sharpCurv (tanhVal Z.val)) Z := by
  rw [jetTanhSharp, ite_eq_left h]; rfl

theorem jetTanhSharp_eq_not (Z : Jet2) (h : ¬jetOk Z = true) : jetTanhSharp Z = invalidJet := by
  rw [jetTanhSharp, ite_eq_right h]

/-- The value interval of a proper operand: accepted, proper, and within `[-1, 1]`. -/
theorem tanhVal_proper {v : Interval} (hv : Proper v) :
    Proper (tanhVal v) ∧ -1 ≤ lo (tanhVal v) ∧ hi (tanhVal v) ≤ 1 ∧ Bounded (tanhVal v) 1 := by
  obtain ⟨sv, fvl, fvh, hord⟩ := hv
  have cx : Contains v (lo v) := ⟨sv, fvl, fvh, le_rfl, hord⟩
  have ta := tanhI_accepted cx
  have ct : Contains (tanhI v) (Real.tanh (lo v)) := (tanhI_sound ta).2 _ cx
  have ht := abs_le.mp (abs_tanh_le_one (lo v))
  have hy : Bounded (tanhVal v) 1 :=
    clamp_bounded ct neg_one_lit.1 one_value.1 (by rw [neg_one_lit.2]; exact ht.1)
      (by rw [one_value.2]; exact ht.2) (by rw [neg_one_lit.2]; norm_num)
      (by rw [one_value.2]; norm_num)
  have cy : Contains (tanhVal v) (Real.tanh (lo v)) := encloses_tanhVal (fun _ => cx) hy.1
  obtain ⟨r1, r2⟩ := tanhVal_range cx hy.1
  obtain ⟨s0, f1, f2, c1, c2⟩ := cy
  exact ⟨⟨s0, f1, f2, c1.trans c2⟩, r1, r2, hy⟩

/-- The factor facts on the value interval of a proper operand. -/
theorem factors_of {v : Interval} (hv : Proper v) :
    let y := tanhVal v
    (tanhSlope y).status = 0 ∧ Bounded (tanhSlope y) 1 ∧
      (∀ t ∈ Set.Icc (lo y) (hi y), lo (tanhSlope y) ≤ slopeOf t ∧ slopeOf t ≤ hi (tanhSlope y)) ∧
      Wit (tanhSlope y) slopeOf (lo y) (hi y) (1 / 2 ^ 49) ∧
      (sharpCurv y).status = 0 ∧ Bounded (sharpCurv y) 1 ∧
      (∀ t ∈ Set.Icc (lo y) (hi y), lo (sharpCurv y) ≤ curvOf t ∧ curvOf t ≤ hi (sharpCurv y)) ∧
      Wit (sharpCurv y) curvOf (lo y) (hi y) (1 / 2 ^ 46) := by
  intro y
  obtain ⟨py, r1, r2, -⟩ := tanhVal_proper hv
  obtain ⟨sS, l0, u1, cS, wS⟩ := tanhSlope_facts py r1 r2
  obtain ⟨cQ, wQ⟩ := sharpCurv_facts py r1 r2
  obtain ⟨sQ, fQ1, fQ2, ⟨t1, m1, l1⟩, ⟨t2, m2, u2⟩⟩ := id wQ
  obtain ⟨-, fS1, fS2, -, -⟩ := id wS
  have pk : peak ≤ 1 - 1 / 2 ^ 46 := by
    have := brackets.2.2.2.2.1
    rw [peakHi_value.2] at this
    linarith [show (6933745219159078 : ℝ) / 2 ^ 53 ≤ 1 - 1 / 2 ^ 46 by norm_num]
  have q1 : -1 ≤ lo (sharpCurv y) := by
    have := curvOf_ge_neg_peak (r1.trans m1.1); linarith
  have q2 : lo (sharpCurv y) ≤ 1 := by
    have := (cQ t1 m1).1
    have := curvOf_le_peak (m1.2.trans r2); linarith
  have q3 : -1 ≤ hi (sharpCurv y) := by
    have := (cQ t2 m2).2
    have := curvOf_ge_neg_peak (r1.trans m2.1); linarith
  have q4 : hi (sharpCurv y) ≤ 1 := by
    have := curvOf_le_peak (m2.2.trans r2); linarith
  have bq : Bounded (sharpCurv y) 1 :=
    ⟨sQ, fQ1, fQ2, abs_le.mpr ⟨q1, q2⟩, abs_le.mpr ⟨q3, q4⟩⟩
  have ms := cS (lo y) ⟨le_rfl, py.2.2.2⟩
  have hs1 := slopeOf_le_one (lo y)
  have s1 : -1 ≤ lo (tanhSlope y) := by linarith
  have s2 : lo (tanhSlope y) ≤ 1 := by linarith [ms.1, ms.2]
  have s3 : -1 ≤ hi (tanhSlope y) := by linarith [ms.1, ms.2]
  have bs : Bounded (tanhSlope y) 1 :=
    ⟨sS, fS1, fS2, abs_le.mpr ⟨s1, s2⟩, abs_le.mpr ⟨s3, u1⟩⟩
  exact ⟨sS, bs, cS, wS, sQ, bq, cQ, wQ⟩

theorem sharpCurv_status {y : Interval} (h : (sharpCurv y).status = 0) : y.status = 0 := by
  unfold sharpCurv at h
  by_cases hy : (y.status == 0) = true
  · exact beq_iff_eq.mp hy
  · rw [ite_eq_right hy] at h
    exact absurd h (by decide)

/-- **The intersection is not empty.**  For a well-formed operand, when both forms of the second
derivative are accepted, both contain `curvOf t · w² + slopeOf t · v` at the lower ends `t`, `w`, and
`v` of the value interval and of the operand's derivative intervals. -/
theorem d2_common {Z : Jet2} (hW : JetWellFormed Z)
    (hA : (sharpD2 (tanhSlope (tanhVal Z.val)) (sharpCurv (tanhVal Z.val)) Z).status = 0)
    (hB : (tanhD2 (tanhVal Z.val) (tanhSlope (tanhVal Z.val)) Z).status = 0) :
    ∃ x, Contains (sharpD2 (tanhSlope (tanhVal Z.val)) (sharpCurv (tanhVal Z.val)) Z) x ∧
      Contains (tanhD2 (tanhVal Z.val) (tanhSlope (tanhVal Z.val)) Z) x := by
  obtain ⟨hX, hY, -⟩ := add_sound hA
  obtain ⟨q0, w0, -⟩ := mul_sound hX
  obtain ⟨-, z2, -⟩ := mul_sound hY
  have z1 : Z.d1.status = 0 := by
    unfold sq at w0
    exact (abs_sound (mul_sound w0).1).1
  obtain ⟨st0, -⟩ := clamp_sound (sharpCurv_status q0)
  obtain ⟨zv, -⟩ := tanhI_sound st0
  have hV : JetValid Z := hW.valid ⟨zv, z1, z2⟩
  obtain ⟨py, -, -, -⟩ := tanhVal_proper hV.1
  obtain ⟨sS, bs, cS, -, sQ, bq, cQ, -⟩ := factors_of hV.1
  set y := tanhVal Z.val with hyd
  have ht : lo y ∈ Set.Icc (lo y) (hi y) := ⟨le_rfl, py.2.2.2⟩
  have cy : Contains y (lo y) := ⟨py.1, py.2.1, py.2.2.1, le_rfl, py.2.2.2⟩
  have cs : Contains (tanhSlope y) (slopeOf (lo y)) :=
    ⟨sS, bs.2.1, bs.2.2.1, (cS _ ht).1, (cS _ ht).2⟩
  have cq : Contains (sharpCurv y) (curvOf (lo y)) :=
    ⟨sQ, bq.2.1, bq.2.2.1, (cQ _ ht).1, (cQ _ ht).2⟩
  obtain ⟨s1, f1l, f1h, o1⟩ := hV.2.1
  obtain ⟨s2, f2l, f2h, o2⟩ := hV.2.2
  have cw : Contains Z.d1 (lo Z.d1) := ⟨s1, f1l, f1h, le_rfl, o1⟩
  have cv : Contains Z.d2 (lo Z.d2) := ⟨s2, f2l, f2h, le_rfl, o2⟩
  have cA := encloses_add (encloses_mul (fun _ => cq) (encloses_sq (fun _ => cw)))
    (encloses_mul (fun _ => cs) (fun _ => cv)) hA
  have cB := encloses_mul (fun _ => cs) (encloses_sub (fun _ => cv)
    (encloses_mul (encloses_add (fun _ => cy) (fun _ => cy)) (encloses_sq (fun _ => cw)))) hB
  have e : slopeOf (lo y) * (lo Z.d2 - (lo y + lo y) * (lo Z.d1 * lo Z.d1)) =
      curvOf (lo y) * (lo Z.d1 * lo Z.d1) + slopeOf (lo y) * lo Z.d2 := by
    unfold curvOf slopeOf; ring
  rw [e] at cB
  exact ⟨_, cA, cB⟩

end Library.Numerics.Interval.Jets
