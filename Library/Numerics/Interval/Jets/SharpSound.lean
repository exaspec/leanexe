module

public import Library.Numerics.Interval.Jets.SharpProof

@[expose] public section

/-!
The distance clauses, acceptance, and the relation `JetTanhSharpSpec` of `jetTanhSharp`.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded Bounded.mono point_bounded)

set_option exponentiation.threshold 4096

theorem mag_nonneg (I : Interval) : 0 ≤ mag I := (abs_nonneg _).trans (le_max_left _ _)

theorem mag_le_of_bounded {I : Interval} {B : ℝ} (h : Bounded I B) : mag I ≤ B :=
  max_le h.2.2.2.1 h.2.2.2.2

theorem lo_le_mag (I : Interval) : |lo I| ≤ mag I := le_max_left _ _

theorem hi_le_mag (I : Interval) : |hi I| ≤ mag I := le_max_right _ _

theorem slopeOf_abs {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : |slopeOf t| ≤ 1 := by
  unfold slopeOf; rw [abs_le]; constructor <;> nlinarith

theorem curvOf_abs {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : |curvOf t| ≤ 1 := by
  have a := curvOf_ge_neg_peak h1
  have b := curvOf_le_peak h2
  have p : peak ≤ 1 := by
    have := brackets.2.2.2.2.1
    rw [peakHi_value.2] at this
    linarith [show (6933745219159078 : ℝ) / 2 ^ 53 ≤ 1 by norm_num]
  rw [abs_le]; constructor <;> linarith

/-! ### The first derivative -/

/-- The first derivative's ends lie at most `mag D / 2^48 + 2^-1072` beyond `slopeOf t · w` for
points `t` of `y` and `w` of `D`. -/
theorem d1_dist {y s D : Interval} (hD : Proper D) (hy1 : -1 ≤ lo y) (hy2 : hi y ≤ 1)
    (hc : ∀ t ∈ Set.Icc (lo y) (hi y), lo s ≤ slopeOf t ∧ slopeOf t ≤ hi s)
    (hW : Wit s slopeOf (lo y) (hi y) (1 / 2 ^ 49)) (hb : Bounded s 1)
    (h : (mul s D).status = 0) :
    (∃ t ∈ Set.Icc (lo y) (hi y), ∃ w ∈ Set.Icc (lo D) (hi D),
      slopeOf t * w - (mag D / 2 ^ 48 + 1 / 2 ^ 1072) ≤ lo (mul s D)) ∧
    (∃ t ∈ Set.Icc (lo y) (hi y), ∃ w ∈ Set.Icc (lo D) (hi D),
      hi (mul s D) ≤ slopeOf t * w + (mag D / 2 ^ 48 + 1 / 2 ^ 1072)) := by
  obtain ⟨⟨t1, m1, e1⟩, ⟨t2, m2, e2⟩⟩ := ends_of_wit hW hc
  have hle := hD.2.2.2
  have z0 : |lo D - lo D| ≤ 0 := by simp
  have z1 : |hi D - hi D| ≤ 0 := by simp
  obtain ⟨⟨a, b, ha, hb1, dl⟩, ⟨a', b', ha', hb2, dh⟩⟩ := corner_witness (I := s) (J := D) e1 e2 z0 z1
    (lo_le_mag D) (hi_le_mag D) (slopeOf_abs (hy1.trans m1.1) (m1.2.trans hy2))
    (slopeOf_abs (hy1.trans m2.1) (m2.2.trans hy2))
  obtain ⟨-, -, nl, nh⟩ := mul_near h
  have M := mag_nonneg D
  have ms : mag s * mag D / 2 ^ 51 ≤ mag D / 2 ^ 51 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith [mag_le_of_bounded hb, mag_nonneg s]
  have tot : 1 / 2 ^ 49 * mag D + 1 * 0 + mag D / 2 ^ 51 + 1 / 2 ^ 1073 ≤
      mag D / 2 ^ 48 + 1 / 2 ^ 1072 := by
    have : (1 : ℝ) / 2 ^ 49 * mag D + mag D / 2 ^ 51 ≤ mag D / 2 ^ 48 := by
      have : (1 : ℝ) / 2 ^ 49 * mag D + mag D / 2 ^ 51 = mag D * (1 / 2 ^ 49 + 1 / 2 ^ 51) := by
        ring
      rw [this, div_eq_mul_one_div (mag D)]
      exact mul_le_mul_of_nonneg_left (by norm_num) M
    linarith [show (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 1072 by norm_num]
  have bm : ∀ b, (b = lo D ∨ b = hi D) → b ∈ Set.Icc (lo D) (hi D) := fun b hb => by
    rcases hb with rfl | rfl
    exacts [⟨le_rfl, hle⟩, ⟨hle, le_rfl⟩]
  constructor
  · have k : a * b - (mag D / 2 ^ 48 + 1 / 2 ^ 1072) ≤ lo (mul s D) := by
      rw [abs_le] at dl nl; linarith [dl.1, nl.1]
    rcases ha with rfl | rfl
    exacts [⟨t1, m1, b, bm b hb1, k⟩, ⟨t2, m2, b, bm b hb1, k⟩]
  · have k : hi (mul s D) ≤ a' * b' + (mag D / 2 ^ 48 + 1 / 2 ^ 1072) := by
      rw [abs_le] at dh nh; linarith [dh.2, nh.2]
    rcases ha' with rfl | rfl
    exacts [⟨t1, m1, b', bm b' hb2, k⟩, ⟨t2, m2, b', bm b' hb2, k⟩]

/-! ### The second derivative -/

/-- The bound of the second derivative's distance. -/
theorem d2_total {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let ew := A / 2 ^ 51 + 1 / 2 ^ 1073
    let eX := 1 / 2 ^ 46 * (A + ew) + 1 * ew + ((A + ew) / 2 ^ 51 + 1 / 2 ^ 1073)
    let eY := 1 / 2 ^ 49 * B + 1 * 0 + (B / 2 ^ 51 + 1 / 2 ^ 1073)
    eX + eY + (A + B + eX + eY) / 2 ^ 51 + 1 / 2 ^ 1074 ≤ (A + B) / 2 ^ 45 + 1 / 2 ^ 1066 := by
  intro ew eX eY
  simp only [ew, eX, eY]
  have : (A + B) / 2 ^ 45 = A / 2 ^ 45 + B / 2 ^ 45 := by ring
  rw [this]
  ring_nf
  nlinarith

/-- The square of a valid interval near squares of its points, with bounds by `mag D²`. -/
theorem sq_bounds {D : Interval} (hD : Proper D) (h : (sq D).status = 0) :
    ∃ w₁ ∈ Set.Icc (lo D) (hi D), ∃ w₂ ∈ Set.Icc (lo D) (hi D),
      |lo (sq D) - w₁ ^ 2| ≤ mag D ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073 ∧
      |hi (sq D) - w₂ ^ 2| ≤ mag D ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073 ∧
      |lo (sq D)| ≤ mag D ^ 2 + (mag D ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073) ∧
      |hi (sq D)| ≤ mag D ^ 2 + (mag D ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073) ∧
      w₁ ^ 2 ≤ mag D ^ 2 ∧ w₂ ^ 2 ≤ mag D ^ 2 := by
  obtain ⟨-, -, ⟨w₁, m1, d1⟩, ⟨w₂, m2, d2⟩⟩ := sq_facts hD h
  have wb : ∀ w ∈ Set.Icc (lo D) (hi D), w ^ 2 ≤ mag D ^ 2 := fun w hw => by
    have h1 := lo_le_mag D
    have h2 := hi_le_mag D
    rw [abs_le] at h1 h2
    nlinarith [hw.1, hw.2]
  have b1 := wb w₁ m1
  have b2 := wb w₂ m2
  have a1 := abs_sub_abs_le_abs_sub (lo (sq D)) (w₁ ^ 2)
  have a2 := abs_sub_abs_le_abs_sub (hi (sq D)) (w₂ ^ 2)
  rw [abs_of_nonneg (sq_nonneg w₁)] at a1
  rw [abs_of_nonneg (sq_nonneg w₂)] at a2
  exact ⟨w₁, m1, w₂, m2, d1, d2, by linarith, by linarith, b1, b2⟩

/-- An accepted product whose operands' ends lie near `aᵢ` and `bⱼ` lies near products `a b`. -/
theorem mul_wit_near {I J : Interval} {a₁ a₂ b₁ b₂ eI eJ BJ BA BI : ℝ}
    (hm : (mul I J).status = 0) (h1 : |lo I - a₁| ≤ eI) (h2 : |hi I - a₂| ≤ eI)
    (h3 : |lo J - b₁| ≤ eJ) (h4 : |hi J - b₂| ≤ eJ) (hJ1 : |lo J| ≤ BJ) (hJ2 : |hi J| ≤ BJ)
    (hA1 : |a₁| ≤ BA) (hA2 : |a₂| ≤ BA) (hI : mag I ≤ BI) (hBI : 0 ≤ BI) :
    ∃ a b a' b', (a = a₁ ∨ a = a₂) ∧ (b = b₁ ∨ b = b₂) ∧ (a' = a₁ ∨ a' = a₂) ∧
      (b' = b₁ ∨ b' = b₂) ∧
      Near (mul I J) (a * b) (a' * b') (eI * BJ + BA * eJ + (BI * BJ / 2 ^ 51 + 1 / 2 ^ 1073)) := by
  obtain ⟨⟨a, b, ha, hb, dl⟩, ⟨a', b', ha', hb', dh⟩⟩ :=
    corner_witness (I := I) (J := J) h1 h2 h3 h4 hJ1 hJ2 hA1 hA2
  obtain ⟨f1, f2, nl, nh⟩ := mul_near hm
  have mJ : mag J ≤ BJ := max_le hJ1 hJ2
  have mm : mag I * mag J / 2 ^ 51 ≤ BI * BJ / 2 ^ 51 :=
    div_le_div_of_nonneg_right (mul_le_mul hI mJ (mag_nonneg J) hBI) (by norm_num)
  refine ⟨a, b, a', b', ha, hb, ha', hb', f1, f2, ?_, ?_⟩
  · have := abs_sub_le (lo (mul I J)) (mulLo I J) (a * b); linarith
  · have := abs_sub_le (hi (mul I J)) (mulHi I J) (a' * b'); linarith

/-- The second derivative's ends lie at most `(mag D₁² + mag D₂) / 2^45 + 2^-1066` beyond
`curvOf t₁ · w² + slopeOf t₂ · v` for points `t₁`, `t₂` of `y`, `w` of `D₁`, and `v` of `D₂`. -/
theorem d2_dist {y s q D1 D2 : Interval} (hD1 : Proper D1) (hD2 : Proper D2) (hy1 : -1 ≤ lo y)
    (hy2 : hi y ≤ 1)
    (hcs : ∀ t ∈ Set.Icc (lo y) (hi y), lo s ≤ slopeOf t ∧ slopeOf t ≤ hi s)
    (hWs : Wit s slopeOf (lo y) (hi y) (1 / 2 ^ 49)) (hbs : Bounded s 1)
    (hcq : ∀ t ∈ Set.Icc (lo y) (hi y), lo q ≤ curvOf t ∧ curvOf t ≤ hi q)
    (hWq : Wit q curvOf (lo y) (hi y) (1 / 2 ^ 46)) (hbq : Bounded q 1)
    (h : (add (mul q (sq D1)) (mul s D2)).status = 0) :
    (∃ t₁ ∈ Set.Icc (lo y) (hi y), ∃ t₂ ∈ Set.Icc (lo y) (hi y),
      ∃ w ∈ Set.Icc (lo D1) (hi D1), ∃ v ∈ Set.Icc (lo D2) (hi D2),
      curvOf t₁ * w ^ 2 + slopeOf t₂ * v - ((mag D1 ^ 2 + mag D2) / 2 ^ 45 + 1 / 2 ^ 1066) ≤
        lo (add (mul q (sq D1)) (mul s D2))) ∧
    (∃ t₁ ∈ Set.Icc (lo y) (hi y), ∃ t₂ ∈ Set.Icc (lo y) (hi y),
      ∃ w ∈ Set.Icc (lo D1) (hi D1), ∃ v ∈ Set.Icc (lo D2) (hi D2),
      hi (add (mul q (sq D1)) (mul s D2)) ≤ curvOf t₁ * w ^ 2 + slopeOf t₂ * v +
        ((mag D1 ^ 2 + mag D2) / 2 ^ 45 + 1 / 2 ^ 1066)) := by
  obtain ⟨hX, hY, -⟩ := add_sound h
  obtain ⟨-, hW0, -⟩ := mul_sound hX
  obtain ⟨w₁, mw1, w₂, mw2, dw1, dw2, W1, W2, b1, b2⟩ := sq_bounds hD1 hW0
  obtain ⟨⟨tq1, mq1, eq1⟩, ⟨tq2, mq2, eq2⟩⟩ := ends_of_wit hWq hcq
  have cq1 := curvOf_abs (hy1.trans mq1.1) (mq1.2.trans hy2)
  have cq2 := curvOf_abs (hy1.trans mq2.1) (mq2.2.trans hy2)
  obtain ⟨a, b, a', b', ha, hb, ha', hb', NX⟩ :=
    mul_wit_near hX eq1 eq2 dw1 dw2 W1 W2 cq1 cq2 (mag_le_of_bounded hbq) zero_le_one
  obtain ⟨⟨ts1, ms1, es1⟩, ⟨ts2, ms2, es2⟩⟩ := ends_of_wit hWs hcs
  have cs1 := slopeOf_abs (hy1.trans ms1.1) (ms1.2.trans hy2)
  have cs2 := slopeOf_abs (hy1.trans ms2.1) (ms2.2.trans hy2)
  have z0 : |lo D2 - lo D2| ≤ 0 := by simp
  have z1 : |hi D2 - hi D2| ≤ 0 := by simp
  obtain ⟨c, d, c', d', hc, hd, hc', hd', NY⟩ :=
    mul_wit_near hY es1 es2 z0 z1 (lo_le_mag D2) (hi_le_mag D2) cs1 cs2 (mag_le_of_bounded hbs)
      zero_le_one
  have M1p := mag_nonneg D1
  have M2p := mag_nonneg D2
  have ab : ∀ a b, (a = curvOf tq1 ∨ a = curvOf tq2) → (b = w₁ ^ 2 ∨ b = w₂ ^ 2) →
      |a * b| ≤ mag D1 ^ 2 := fun a b ha hb => by
    rw [abs_mul]
    have h1 : |a| ≤ 1 := by rcases ha with rfl | rfl <;> assumption
    have h2 : |b| ≤ mag D1 ^ 2 := by
      rcases hb with rfl | rfl <;> rw [abs_of_nonneg (sq_nonneg _)] <;> assumption
    nlinarith [abs_nonneg a, abs_nonneg b]
  have cd : ∀ c d, (c = slopeOf ts1 ∨ c = slopeOf ts2) → (d = lo D2 ∨ d = hi D2) →
      |c * d| ≤ mag D2 := fun c d hc hd => by
    rw [abs_mul]
    have h1 : |c| ≤ 1 := by rcases hc with rfl | rfl <;> assumption
    have h2 : |d| ≤ mag D2 := by
      rcases hd with rfl | rfl
      exacts [lo_le_mag D2, hi_le_mag D2]
    nlinarith [abs_nonneg c, abs_nonneg d]
  have hP : max |a * b + c * d| |a' * b' + c' * d'| ≤ mag D1 ^ 2 + mag D2 :=
    max_le ((abs_add_le _ _).trans (add_le_add (ab a b ha hb) (cd c d hc hd)))
      ((abs_add_le _ _).trans (add_le_add (ab a' b' ha' hb') (cd c' d' hc' hd')))
  obtain ⟨-, -, nl, nh⟩ := add_near NX NY hP h
  have tot := d2_total (sq_nonneg (mag D1)) M2p
  simp only at tot
  have hE := tot
  have hd2 : ∀ d, (d = lo D2 ∨ d = hi D2) → d ∈ Set.Icc (lo D2) (hi D2) := fun d hd => by
    rcases hd with rfl | rfl
    exacts [⟨le_rfl, hD2.2.2.2⟩, ⟨hD2.2.2.2, le_rfl⟩]
  have exA : ∀ a, (a = curvOf tq1 ∨ a = curvOf tq2) →
      ∃ t ∈ Set.Icc (lo y) (hi y), a = curvOf t := fun a ha => by
    rcases ha with rfl | rfl
    exacts [⟨tq1, mq1, rfl⟩, ⟨tq2, mq2, rfl⟩]
  have exB : ∀ b, (b = w₁ ^ 2 ∨ b = w₂ ^ 2) → ∃ w ∈ Set.Icc (lo D1) (hi D1), b = w ^ 2 :=
    fun b hb => by
      rcases hb with rfl | rfl
      exacts [⟨w₁, mw1, rfl⟩, ⟨w₂, mw2, rfl⟩]
  have exC : ∀ c, (c = slopeOf ts1 ∨ c = slopeOf ts2) →
      ∃ t ∈ Set.Icc (lo y) (hi y), c = slopeOf t := fun c hc => by
    rcases hc with rfl | rfl
    exacts [⟨ts1, ms1, rfl⟩, ⟨ts2, ms2, rfl⟩]
  constructor
  · obtain ⟨t₁, mt1, ea⟩ := exA a ha
    obtain ⟨w, mw, eb⟩ := exB b hb
    obtain ⟨t₂, mt2, ec⟩ := exC c hc
    refine ⟨t₁, mt1, t₂, mt2, w, mw, d, hd2 d hd, ?_⟩
    rw [← ea, ← eb, ← ec]
    rw [abs_le] at nl
    linarith [nl.1]
  · obtain ⟨t₁, mt1, ea⟩ := exA a' ha'
    obtain ⟨w, mw, eb⟩ := exB b' hb'
    obtain ⟨t₂, mt2, ec⟩ := exC c' hc'
    refine ⟨t₁, mt1, t₂, mt2, w, mw, d', hd2 d' hd', ?_⟩
    rw [← ea, ← eb, ← ec]
    rw [abs_le] at nh
    linarith [nh.2]

/-! ### Acceptance and the relation -/

theorem bounded_of_proper {D : Interval} {B : ℝ} (hD : Proper D) (h : mag D ≤ B) : Bounded D B :=
  ⟨hD.1, hD.2.1, hD.2.2.1, (lo_le_mag D).trans h, (hi_le_mag D).trans h⟩

/-- A valid operand with derivative intervals of magnitude at most `2^200` gives an accepted
`jetTanhSharp`, whatever its value interval. -/
theorem jetTanhSharp_accepts {Z : Jet2} (hV : JetValid Z) (h1 : mag Z.d1 ≤ 2 ^ 200)
    (h2 : mag Z.d2 ≤ 2 ^ 200) : Accepted (jetTanhSharp Z) := by
  rw [jetTanhSharp_eq_of Z ((jetOk_iff Z).mpr hV.wellFormed)]
  obtain ⟨-, -, -, hy⟩ := tanhVal_proper hV.1
  obtain ⟨-, bs, -, -, -, bq, -, -⟩ := factors_of hV.1
  have B1 := bounded_of_proper hV.2.1 h1
  have B2 := bounded_of_proper hV.2.2 h2
  have hd1 := bmul bs B1 (by norm_num)
  have hW : Bounded (sq Z.d1) (2 * (2 ^ 200 * 2 ^ 200) + 1) :=
    bmul (abs_bounded B1) (abs_bounded B1) (by norm_num)
  have hX := bmul bq hW (by norm_num)
  have hY := bmul bs B2 (by norm_num)
  have hd2 := badd hX hY (by norm_num)
  refine ⟨hy.1, hd1.1, ?_⟩
  rw [jetTanhSharpOf_d2_pick]
  unfold pick
  by_cases hB : (tanhD2 (tanhVal Z.val) (tanhSlope (tanhVal Z.val)) Z).status = 0
  · rw [ite_eq_left (by simpa using hB)]
    obtain ⟨x, ca, cb⟩ := d2_common hV.wellFormed hd2.1 hB
    exact intersection_accepted ca cb
  · rw [ite_eq_right (by simpa using hB)]
    exact hd2.1

theorem jetTanhSharpOf_val (y s q : Interval) (Z : Jet2) : (jetTanhSharpOf y s q Z).val = y := rfl

theorem jetTanhSharpOf_d1 (y s q : Interval) (Z : Jet2) :
    (jetTanhSharpOf y s q Z).d1 = mul s Z.d1 := rfl

theorem jetTanhSharpOf_status {y s q : Interval} {Z : Jet2} (hy : y.status = 0 ∨ y.status = 1)
    (hc : (sharpD2 s q Z).status = 0 → (tanhD2 y s Z).status = 0 →
      ∃ x, Contains (sharpD2 s q Z) x ∧ Contains (tanhD2 y s Z) x) :
    ∀ I ∈ [(jetTanhSharpOf y s q Z).val, (jetTanhSharpOf y s q Z).d1,
      (jetTanhSharpOf y s q Z).d2], I.status = 0 ∨ I.status = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  rw [jetTanhSharpOf_val, jetTanhSharpOf_d1, jetTanhSharpOf_d2_pick]
  exact ⟨hy, mul_status01 _ _, pick_status01 (add_status01 _ _) hc⟩

/-- **`jetTanhSharp` meets `JetTanhSharpSpec`.** -/
theorem jetTanhSharp_sound (Z : Jet2) : JetTanhSharpSpec Z (jetTanhSharp Z) := by
  unfold JetTanhSharpSpec
  by_cases hv : jetOk Z = true
  · have hW := (jetOk_iff Z).mp hv
    have hy01 : (tanhVal Z.val).status = 0 ∨ (tanhVal Z.val).status = 1 := clamp_status01 _ _ _
    have acc := fun hV h1 h2 => jetTanhSharp_accepts (Z := Z) hV h1 h2
    rw [jetTanhSharp_eq_of Z hv] at acc ⊢
    have st := jetTanhSharpOf_status (s := tanhSlope (tanhVal Z.val))
      (q := sharpCurv (tanhVal Z.val)) (Z := Z) hy01 (fun hA hB => d2_common hW hA hB)
    refine ⟨⟨fun h => absurd h (not_invalid_of_status hy01), fun h => absurd hW h⟩,
      fun _ => st, fun h => ?_, acc⟩
    obtain ⟨s0, s1, s2⟩ := h
    have hacc : Accepted (jetTanhSharpOf (tanhVal Z.val) (tanhSlope (tanhVal Z.val))
        (sharpCurv (tanhVal Z.val)) Z) := ⟨s0, s1, s2⟩
    rw [jetTanhSharpOf_val] at s0
    rw [jetTanhSharpOf_d1] at s1
    rw [jetTanhSharpOf_d2_pick] at s2
    rw [jetTanhSharpOf_val, jetTanhSharpOf_d1, jetTanhSharpOf_d2_pick, jetTanh_eq_of Z hv,
      jetTanhOf_d2]
    obtain ⟨sA, pl, ph, pB⟩ := pick_ends (fun hA hB => d2_common hW hA hB) s2
    obtain ⟨-, z1, -⟩ := mul_sound s1
    obtain ⟨-, hY, -⟩ := add_sound sA
    obtain ⟨-, z2, -⟩ := mul_sound hY
    obtain ⟨st0, -⟩ := clamp_sound s0
    obtain ⟨zv, -⟩ := tanhI_sound st0
    have hV : JetValid Z := hW.valid ⟨zv, z1, z2⟩
    obtain ⟨py, r1, r2, -⟩ := tanhVal_proper hV.1
    obtain ⟨sS, bs, cS, wS, sQ, bq, cQ, wQ⟩ := factors_of hV.1
    obtain ⟨sv, fvl, fvh, hord⟩ := hV.1
    have cx : Contains Z.val (lo Z.val) := ⟨sv, fvl, fvh, le_rfl, hord⟩
    have tin : ∀ x, Contains Z.val x →
        Real.tanh x ∈ Set.Icc (lo (tanhVal Z.val)) (hi (tanhVal Z.val)) := fun x cx => by
      obtain ⟨-, -, -, c1, c2⟩ := encloses_tanhVal (fun _ => cx) s0
      exact ⟨c1, c2⟩
    have hsE : ∀ x, Contains Z.val x →
        Encloses (tanhSlope (tanhVal Z.val)) (1 - Real.tanh x * Real.tanh x) := fun x cx _ => by
      obtain ⟨c1, c2⟩ := cS _ (tin x cx)
      have e : slopeOf (Real.tanh x) = 1 - Real.tanh x * Real.tanh x := by unfold slopeOf; ring
      rw [e] at c1 c2
      exact ⟨sS, bs.2.1, bs.2.2.1, c1, c2⟩
    have hqE : ∀ x, Contains Z.val x →
        Encloses (sharpCurv (tanhVal Z.val)) (curvOf (Real.tanh x)) := fun x cx _ => by
      obtain ⟨c1, c2⟩ := cQ _ (tin x cx)
      exact ⟨sQ, bq.2.1, bq.2.2.1, c1, c2⟩
    have sound := jetTanhSharpOf_sound (fun x cx => encloses_tanhVal (fun _ => cx)) hsE hqE hacc
    obtain ⟨n1, n2⟩ := tanhVal_near fvl fvh s0
    obtain ⟨d1l, d1h⟩ := d1_dist hV.2.1 r1 r2 cS wS bs s1
    obtain ⟨d2l, d2h⟩ := d2_dist hV.2.1 hV.2.2 r1 r2 cS wS bs cQ wQ bq sA
    obtain ⟨t₁, m1, t₂, m2, w, mw, v, mv, e1⟩ := d2l
    obtain ⟨u₁, k1, u₂, k2, w', kw, v', kv, e2⟩ := d2h
    exact ⟨hV, sound, r1, r2, n1, n2, d1l, d1h,
      ⟨t₁, m1, t₂, m2, w, mw, v, mv, e1.trans pl⟩, ⟨u₁, k1, u₂, k2, w', kw, v', kv, ph.trans e2⟩, pB⟩
  · rw [jetTanhSharp_eq_not Z hv]
    have hnv : ¬JetWellFormed Z := fun h => hv ((jetOk_iff Z).mpr h)
    exact ⟨⟨fun _ => hnv, fun _ => invalidJet_invalid⟩, fun h => absurd h hnv,
      fun h => absurd h not_accepted_invalidJet, fun hV => absurd hV.wellFormed hnv⟩

end Library.Numerics.Interval.Jets
