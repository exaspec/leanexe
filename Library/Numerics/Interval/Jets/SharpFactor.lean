module

public import Library.Numerics.Interval.Jets.SharpReal
public import Library.Numerics.Interval.Jets.ValueNear

@[expose] public section

/-!
The pieces of the factor intervals of `jetTanhSharp`: the values of the constants and their
brackets of `1/√3` and `4/(3√3)`, the hull `hull2`, the witness predicate `Wit`, which requires for
each end of an interval a point of the value interval at which the factor lies within `ε` on the
end's side and which `hull2` and `clamp` preserve, the distance of `sub` from exact interval
arithmetic (`sub_near`), the witnesses of the interval library's `sq` (`sq_facts`), and the
enclosure `curvAt` of `-2t(1 - t²)` at a float, within `2^-46` of the exact value (`curvAt_near`).
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded Bounded.mono point_bounded)

set_option exponentiation.threshold 4096

/-! ### Constants -/

theorem critLo_value :
    Finite critLo.toBits ∧ value critLo.toBits = 5200308914369308 / 2 ^ 53 := by
  have hb : critLo.toBits = 0x3FE279A74590331C := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE279A74590331C = 5200308914369308 * 2 ^ 1021 := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, CodeLib.IEEE64.value, hs]; push_cast; norm_num

theorem critHi_value :
    Finite critHi.toBits ∧ value critHi.toBits = 5200308914369309 / 2 ^ 53 := by
  have hb : critHi.toBits = 0x3FE279A74590331D := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE279A74590331D = 5200308914369309 * 2 ^ 1021 := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, CodeLib.IEEE64.value, hs]; push_cast; norm_num

theorem peakLo_value :
    Finite peakLo.toBits ∧ value peakLo.toBits = 6933745219159077 / 2 ^ 53 := by
  have hb : peakLo.toBits = 0x3FE8A2345CC04425 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE8A2345CC04425 = 6933745219159077 * 2 ^ 1021 := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, CodeLib.IEEE64.value, hs]; push_cast; norm_num

theorem peakHi_value :
    Finite peakHi.toBits ∧ value peakHi.toBits = 6933745219159078 / 2 ^ 53 := by
  have hb : peakHi.toBits = 0x3FE8A2345CC04426 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE8A2345CC04426 = 6933745219159078 * 2 ^ 1021 := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, CodeLib.IEEE64.value, hs]; push_cast; norm_num

/-- A positive real whose square lies below `1/3` lies below `crit`. -/
theorem lt_crit {a : ℝ} (ha : 0 < a) (h : a ^ 2 < 1 / 3) : a < crit := by
  by_contra hc
  have := mul_self_le_mul_self crit_pos.le (not_lt.mp hc)
  nlinarith [crit_sq]

theorem crit_lt {a : ℝ} (ha : 0 < a) (h : 1 / 3 < a ^ 2) : crit < a := by
  by_contra hc
  have := mul_self_le_mul_self ha.le (not_lt.mp hc)
  nlinarith [crit_sq]

/-- The brackets of `crit` and `peak`, one unit of `[1/2, 1)` wide. -/
theorem brackets :
    value critLo.toBits < crit ∧ crit < value critHi.toBits ∧
      value critHi.toBits - value critLo.toBits = 1 / 2 ^ 53 ∧
      value peakLo.toBits < peak ∧ peak < value peakHi.toBits ∧
      value peakHi.toBits - value peakLo.toBits = 1 / 2 ^ 53 := by
  rw [critLo_value.2, critHi_value.2, peakLo_value.2, peakHi_value.2]
  refine ⟨lt_crit (by norm_num) (by norm_num), crit_lt (by norm_num) (by norm_num), by norm_num,
    ?_, ?_, by norm_num⟩
  · have := lt_crit (a := 3 / 4 * (6933745219159077 / 2 ^ 53)) (by norm_num) (by norm_num)
    unfold peak; linarith
  · have := crit_lt (a := 3 / 4 * (6933745219159078 / 2 ^ 53)) (by norm_num) (by norm_num)
    unfold peak; linarith

/-! ### Hulls and witnesses -/

theorem hull2_ends {A B : Interval} (sA : A.status = 0) (fA1 : Finite A.lo.toBits)
    (fA2 : Finite A.hi.toBits) (sB : B.status = 0) (fB1 : Finite B.lo.toBits)
    (fB2 : Finite B.hi.toBits) :
    (hull2 A B).status = 0 ∧ Finite (hull2 A B).lo.toBits ∧ Finite (hull2 A B).hi.toBits ∧
      lo (hull2 A B) = min (lo A) (lo B) ∧ hi (hull2 A B) = max (hi A) (hi B) := by
  unfold hull2
  rw [ite_eq_left (by simp [sA, sB])]
  obtain ⟨f1, v1⟩ := fmin_value fA1 fB1
  obtain ⟨f2, v2⟩ := fmax_value fA2 fB2
  exact ⟨rfl, f1, f2, v1, v2⟩

theorem clamp_ends {E : Interval} {l h : Float} (sE : E.status = 0) (f1 : Finite E.lo.toBits)
    (f2 : Finite E.hi.toBits) (fl : Finite l.toBits) (fh : Finite h.toBits) :
    (clamp E l h).status = 0 ∧ Finite (clamp E l h).lo.toBits ∧ Finite (clamp E l h).hi.toBits ∧
      lo (clamp E l h) = max (lo E) (value l.toBits) ∧
      hi (clamp E l h) = min (hi E) (value h.toBits) := by
  unfold clamp
  rw [ite_eq_left (by simp [sE, (finite_iff _).mpr fl, (finite_iff _).mpr fh])]
  obtain ⟨g1, v1⟩ := fmax_value f1 fl
  obtain ⟨g2, v2⟩ := fmin_value f2 fh
  exact ⟨rfl, g1, g2, v1, v2⟩

/-- `E` is accepted with finite ends, and each end lies within `ε` of the value of `f` at a point of
`[a, b]`, on the side of the end. -/
def Wit (E : Interval) (f : ℝ → ℝ) (a b ε : ℝ) : Prop :=
  E.status = 0 ∧ Finite E.lo.toBits ∧ Finite E.hi.toBits ∧
    (∃ t ∈ Set.Icc a b, f t - ε ≤ lo E) ∧ (∃ t ∈ Set.Icc a b, hi E ≤ f t + ε)

theorem Wit.hull {A B : Interval} {f : ℝ → ℝ} {a b ε : ℝ} (hA : Wit A f a b ε)
    (hB : Wit B f a b ε) : Wit (hull2 A B) f a b ε := by
  obtain ⟨sA, fA1, fA2, ⟨t1, m1, l1⟩, ⟨t2, m2, u2⟩⟩ := hA
  obtain ⟨sB, fB1, fB2, ⟨t3, m3, l3⟩, ⟨t4, m4, u4⟩⟩ := hB
  obtain ⟨s, g1, g2, vl, vh⟩ := hull2_ends sA fA1 fA2 sB fB1 fB2
  refine ⟨s, g1, g2, ?_, ?_⟩
  · rw [vl]
    rcases le_total (lo A) (lo B) with h | h
    · exact ⟨t1, m1, by rw [min_eq_left h]; exact l1⟩
    · exact ⟨t3, m3, by rw [min_eq_right h]; exact l3⟩
  · rw [vh]
    rcases le_total (hi A) (hi B) with h | h
    · exact ⟨t4, m4, by rw [max_eq_right h]; exact u4⟩
    · exact ⟨t2, m2, by rw [max_eq_left h]; exact u2⟩

theorem Wit.clamp {E : Interval} {f : ℝ → ℝ} {a b ε : ℝ} {l h : Float} (hE : Wit E f a b ε)
    (fl : Finite l.toBits) (fh : Finite h.toBits) : Wit (clamp E l h) f a b ε := by
  obtain ⟨sE, f1, f2, ⟨t1, m1, l1⟩, ⟨t2, m2, u2⟩⟩ := hE
  obtain ⟨s, g1, g2, vl, vh⟩ := clamp_ends sE f1 f2 fl fh
  exact ⟨s, g1, g2, ⟨t1, m1, by rw [vl]; exact l1.trans (le_max_left _ _)⟩,
    ⟨t2, m2, by rw [vh]; exact (min_le_left _ _).trans u2⟩⟩

/-- An interval within `ε` of `f t` at a point `t` of `[a, b]` is a witness. -/
theorem Wit.of_near {E : Interval} {f : ℝ → ℝ} {a b ε t : ℝ} (s : E.status = 0)
    (hn : Near E (f t) (f t) ε) (ht : t ∈ Set.Icc a b) : Wit E f a b ε := by
  obtain ⟨f1, f2, d1, d2⟩ := hn
  exact ⟨s, f1, f2, ⟨t, ht, by linarith [(abs_le.mp d1).1]⟩,
    ⟨t, ht, by linarith [(abs_le.mp d2).2]⟩⟩

/-! ### Values at a point -/

theorem point_eq {t : Float} (ft : Finite t.toBits) : point t = ⟨0, t, t⟩ := by
  unfold point; rw [ite_eq_left ((finite_iff _).mpr ft)]

theorem point_near {t : Float} (ft : Finite t.toBits) :
    Near (point t) (value t.toBits) (value t.toBits) 0 := by
  rw [point_eq ft]
  exact ⟨ft, ft, by simp [lo], by simp [hi]⟩

/-- The difference of two intervals within `ex` and `ey` of exact ends lies within
`ex + ey + (P + ex + ey) / 2^51 + 2^-1074` of the exact difference. -/
theorem sub_near {X Y : Interval} {xl xh yl yh ex ey P : ℝ} (hX : Near X xl xh ex)
    (hY : Near Y yl yh ey) (hP : max |xl - yh| |xh - yl| ≤ P) (h : (sub X Y).status = 0) :
    Near (sub X Y) (xl - yh) (xh - yl) (ex + ey + (P + ex + ey) / 2 ^ 51 + 1 / 2 ^ 1074) := by
  unfold sub at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  rw [he]
  obtain ⟨-, -, fl, -, dl⟩ := Cells.sub_step hl
  obtain ⟨-, -, fh, -, dh⟩ := Cells.sub_step hh
  obtain ⟨-, -, ex1, ex2⟩ := hX
  obtain ⟨-, -, ey1, ey2⟩ := hY
  unfold lo at ex1 ey1
  unfold hi at ex2 ey2
  have key : ∀ (r x' y' xe ye : ℝ), |r - (x' - y')| ≤ |x' - y'| / 2 ^ 51 + 1 / 2 ^ 1074 →
      |x' - xe| ≤ ex → |y' - ye| ≤ ey → |xe - ye| ≤ P →
      |r - (xe - ye)| ≤ ex + ey + (P + ex + ey) / 2 ^ 51 + 1 / 2 ^ 1074 := by
    intro r x' y' xe ye hr hx hy hp
    have h1 := abs_sub_le r (x' - y') (xe - ye)
    have h2 : |x' - y' - (xe - ye)| ≤ |x' - xe| + |y' - ye| := by
      have := abs_sub (x' - xe) (y' - ye)
      rwa [show x' - xe - (y' - ye) = x' - y' - (xe - ye) by ring] at this
    have h3 := abs_sub_abs_le_abs_sub (x' - y') (xe - ye)
    have h4 : |x' - y'| / 2 ^ 51 ≤ (P + ex + ey) / 2 ^ 51 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨fl, fh, ?_, ?_⟩
  · exact key _ _ _ _ _ dl ex1 ey2 ((le_max_left _ _).trans hP)
  · exact key _ _ _ _ _ dh ex2 ey1 ((le_max_right _ _).trans hP)

theorem square_near {t : Float} (ft : Finite t.toBits) (h : (mul (point t) (point t)).status = 0) :
    Near (mul (point t) (point t)) (value t.toBits ^ 2) (value t.toBits ^ 2)
      (|value t.toBits| ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073) := by
  have hn := mul_near h
  have e1 : mulLo (point t) (point t) = value t.toBits ^ 2 := by
    unfold mulLo lo hi; rw [point_eq ft]; simp; ring
  have e2 : mulHi (point t) (point t) = value t.toBits ^ 2 := by
    unfold mulHi lo hi; rw [point_eq ft]; simp; ring
  have e3 : mag (point t) = |value t.toBits| := by
    unfold mag lo hi; rw [point_eq ft]; simp
  rw [e1, e2, e3] at hn
  refine hn.mono (le_of_eq ?_)
  ring

theorem encloses_point {t : Float} (ft : Finite t.toBits) : Encloses (point t) (value t.toBits) :=
  fun h => (point_sound h).2

theorem curvAt_contains {t : Float} (ft : Finite t.toBits) (h : (curvAt t).status = 0) :
    Contains (curvAt t) (curvOf (value t.toBits)) := by
  have e : curvOf (value t.toBits) = (value t.toBits + value t.toBits) *
      (value t.toBits * value t.toBits - 1) := by
    unfold curvOf; ring
  rw [e]
  exact encloses_mul (encloses_add (encloses_point ft) (encloses_point ft))
    (encloses_sub (encloses_mul (encloses_point ft) (encloses_point ft)) encloses_one) h

theorem point_one_near : Near (point 1.0) 1 1 0 := by
  have := point_near one_value.1
  rwa [one_value.2] at this

theorem curvAt_accepted {t : Float} (ft : Finite t.toBits) (ht : |value t.toBits| ≤ 1) :
    (curvAt t).status = 0 := by
  have hp : Bounded (point t) 1 := (point_bounded ft).mono ht
  have h1 : Bounded (point 1.0) 1 := by
    have := point_bounded one_value.1
    rwa [one_value.2, abs_one] at this
  exact (bmul (badd hp hp (by norm_num)) (bsub (bmul hp hp (by norm_num)) h1 (by norm_num))
    (by norm_num)).1

theorem curvAt_near {t : Float} (ft : Finite t.toBits) (ht : |value t.toBits| ≤ 1) :
    Near (curvAt t) (curvOf (value t.toBits)) (curvOf (value t.toBits)) (1 / 2 ^ 46) := by
  have h := curvAt_accepted ft ht
  obtain ⟨ha, hb, -⟩ := mul_sound h
  obtain ⟨hm, -, -⟩ := sub_sound hb
  set v := value t.toBits with hv_def
  have hv := abs_le.mp ht
  have t2 : |v| ^ 2 ≤ 1 := by have := abs_nonneg v; nlinarith
  have hv2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; exact t2
  have hv0 := sq_nonneg v
  have sqn := square_near ft hm
  have An := add_near (point_near ft) (point_near ft) (P := 2) (by
    simp only [max_le_iff, abs_le]; constructor <;> constructor <;> linarith) ha
  have Bn := sub_near sqn point_one_near (P := 1) (by
    simp only [max_le_iff, abs_le]; constructor <;> constructor <;> linarith) hb
  have eA : (0 : ℝ) + 0 + (2 + 0 + 0) / 2 ^ 51 + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 49 := by norm_num
  have eB : |v| ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073 + 0 +
      (1 + (|v| ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073) + 0) / 2 ^ 51 + 1 / 2 ^ 1074 ≤ 1 / 2 ^ 49 := by
    have : |v| ^ 2 / 2 ^ 51 ≤ 1 / 2 ^ 51 := div_le_div_of_nonneg_right t2 (by norm_num)
    have : (0 : ℝ) ≤ |v| ^ 2 / 2 ^ 51 := by positivity
    have : (1 + (|v| ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073) + 0) / 2 ^ 51 ≤
        (1 + (1 / 2 ^ 51 + 1 / 2 ^ 1073)) / 2 ^ 51 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have : (1 / 2 ^ 51 : ℝ) + 1 / 2 ^ 1073 + (1 + (1 / 2 ^ 51 + 1 / 2 ^ 1073)) / 2 ^ 51 +
        1 / 2 ^ 1074 ≤ 1 / 2 ^ 49 := by norm_num
    linarith
  have An' := An.mono eA
  have Bn' := Bn.mono eB
  -- the ends of the two factors and of the product
  obtain ⟨fa1, fa2, da1, da2⟩ := An'
  obtain ⟨fb1, fb2, db1, db2⟩ := Bn'
  have hmul := mul_near h
  obtain ⟨fq1, fq2, dq1, dq2⟩ := hmul
  set A := add (point t) (point t)
  set B := sub (mul (point t) (point t)) (point 1.0)
  have hA2 : mag A ≤ 2 + 1 / 2 ^ 49 := by
    unfold mag
    rw [abs_le] at da1 da2
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith
  have hB1 : mag B ≤ 1 + 1 / 2 ^ 49 := by
    unfold mag
    rw [abs_le] at db1 db2
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith
  -- each corner lies within `(2 + 2^-49) 2^-49 + 2^-49` of `2v (v² - 1) = curvOf v`
  have corner : ∀ x y : ℝ, |x - (v + v)| ≤ 1 / 2 ^ 49 → |y - (v ^ 2 - 1)| ≤ 1 / 2 ^ 49 →
      |x * y - curvOf v| ≤ (2 + 1 / 2 ^ 49) * (1 / 2 ^ 49) + 1 / 2 ^ 49 := by
    intro x y hx hy
    have e : x * y - curvOf v = x * (y - (v ^ 2 - 1)) + (v ^ 2 - 1) * (x - (v + v)) := by
      unfold curvOf; ring
    rw [e]
    have hx' : |x| ≤ 2 + 1 / 2 ^ 49 := by
      have := abs_sub_abs_le_abs_sub x (v + v)
      have : |v + v| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      linarith
    have hw : |v ^ 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |x * (y - (v ^ 2 - 1)) + (v ^ 2 - 1) * (x - (v + v))|
        ≤ |x| * |y - (v ^ 2 - 1)| + |v ^ 2 - 1| * |x - (v + v)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (2 + 1 / 2 ^ 49) * (1 / 2 ^ 49) + 1 * (1 / 2 ^ 49) := by
          gcongr
      _ = _ := by ring
  have cl := corner (lo A) (lo B) da1 db1
  have c2 := corner (lo A) (hi B) da1 db2
  have c3 := corner (hi A) (lo B) da2 db1
  have c4 := corner (hi A) (hi B) da2 db2
  have hlo := min4_dist cl c2 c3 c4
  have hhi := max4_dist cl c2 c3 c4
  simp only [min_self, max_self] at hlo hhi
  have hmagq : mag A * mag B / 2 ^ 51 ≤ (2 + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 49) / 2 ^ 51 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hA2 hB1 (by unfold mag; positivity) (by norm_num)
  have tot : (2 + 1 / 2 ^ 49 : ℝ) * (1 / 2 ^ 49) + 1 / 2 ^ 49 +
      ((2 + 1 / 2 ^ 49) * (1 + 1 / 2 ^ 49) / 2 ^ 51 + 1 / 2 ^ 1073) ≤ 1 / 2 ^ 46 := by norm_num
  rw [show curvAt t = mul A B from rfl]
  refine ⟨fq1, fq2, ?_, ?_⟩
  · unfold mulLo at dq1
    have := abs_sub_le (lo (mul A B)) (min (min (lo A * lo B) (lo A * hi B))
      (min (hi A * lo B) (hi A * hi B))) (curvOf v)
    linarith
  · unfold mulHi at dq2
    have := abs_sub_le (hi (mul A B)) (max (max (lo A * lo B) (lo A * hi B))
      (max (hi A * lo B) (hi A * hi B))) (curvOf v)
    linarith

/-! ### Squares -/

/-- The exact product of an interval of nonnegative ends with itself. -/
theorem mul_self_nonneg_ends {A : Interval} (h0 : 0 ≤ lo A) (h1 : lo A ≤ hi A) :
    mulLo A A = lo A ^ 2 ∧ mulHi A A = hi A ^ 2 := by
  have a1 : lo A * lo A ≤ lo A * hi A := mul_le_mul_of_nonneg_left h1 h0
  have a2 : lo A * hi A ≤ hi A * hi A := mul_le_mul_of_nonneg_right h1 (h0.trans h1)
  have a3 : hi A * lo A = lo A * hi A := mul_comm _ _
  unfold mulLo mulHi
  rw [a3]
  constructor
  · rw [min_eq_left a1, min_eq_left a2, min_eq_left a1]; ring
  · rw [max_eq_right a1, max_eq_right a2, max_eq_right a2]; ring

/-- The square of a valid interval: each end lies within `mag D² / 2^51 + 2^-1073` of `w²` for a
point `w` of the interval, and every `w²` lies between the ends. -/
theorem sq_facts {D : Interval} (hD : Proper D) (h : (sq D).status = 0) :
    Finite (sq D).lo.toBits ∧ Finite (sq D).hi.toBits ∧
      (∃ w ∈ Set.Icc (lo D) (hi D), |lo (sq D) - w ^ 2| ≤ mag D ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073) ∧
      (∃ w ∈ Set.Icc (lo D) (hi D), |hi (sq D) - w ^ 2| ≤ mag D ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073) := by
  obtain ⟨sD, fl, fh, hle⟩ := hD
  have hm := mul_near (show (mul (abs D) (abs D)).status = 0 from h)
  obtain ⟨g1, g2, d1, d2⟩ := hm
  have key : ∃ w₁ ∈ Set.Icc (lo D) (hi D), ∃ w₂ ∈ Set.Icc (lo D) (hi D),
      mulLo (abs D) (abs D) = w₁ ^ 2 ∧ mulHi (abs D) (abs D) = w₂ ^ 2 ∧
        mag (abs D) = mag D := by
    unfold abs
    rw [ite_eq_left (by simpa using sD)]
    by_cases c1 : (0 : Float) ≤ D.lo
    · rw [ite_eq_left c1]
      have h0 : 0 ≤ lo D := by
        have := (le_iff_value zero_value.1 fl).mp c1
        rwa [zero_value.2] at this
      obtain ⟨e1, e2⟩ := mul_self_nonneg_ends h0 hle
      exact ⟨lo D, ⟨le_rfl, hle⟩, hi D, ⟨hle, le_rfl⟩, e1, e2, rfl⟩
    · rw [ite_eq_right c1]
      have hl0 : lo D < 0 := by
        have := lt_of_not_ge fun e => c1 ((le_iff_value zero_value.1 fl).mpr
          (by rw [zero_value.2]; exact e))
        exact this
      obtain ⟨n1, v1⟩ := neg_value fh
      obtain ⟨n2, v2⟩ := neg_value fl
      by_cases c2 : D.hi ≤ (0 : Float)
      · rw [ite_eq_left c2]
        have h0 : hi D ≤ 0 := by
          have := (le_iff_value fh zero_value.1).mp c2
          rwa [zero_value.2] at this
        have l1 : lo (⟨0, -D.hi, -D.lo⟩ : Interval) = -hi D := v1
        have l2 : hi (⟨0, -D.hi, -D.lo⟩ : Interval) = -lo D := v2
        obtain ⟨e1, e2⟩ := mul_self_nonneg_ends (A := ⟨0, -D.hi, -D.lo⟩) (by rw [l1]; linarith)
          (by rw [l1, l2]; linarith)
        refine ⟨hi D, ⟨hle, le_rfl⟩, lo D, ⟨le_rfl, hle⟩, by rw [e1, l1]; ring,
          by rw [e2, l2]; ring, ?_⟩
        unfold mag
        rw [l1, l2, abs_neg, abs_neg, max_comm]
      · rw [ite_eq_right c2]
        have h0 : 0 < hi D := by
          have := lt_of_not_ge fun e => c2 ((le_iff_value fh zero_value.1).mpr
            (by rw [zero_value.2]; exact e))
          exact this
        obtain ⟨fm, vm⟩ := fmax_value n2 fh
        have l1 : lo (⟨0, 0, fmax (-D.lo) D.hi⟩ : Interval) = 0 := zero_value.2
        have l2 : hi (⟨0, 0, fmax (-D.lo) D.hi⟩ : Interval) = max (-lo D) (hi D) := by
          show value (fmax (-D.lo) D.hi).toBits = _
          rw [vm, v2]; rfl
        obtain ⟨e1, e2⟩ := mul_self_nonneg_ends (A := ⟨0, 0, fmax (-D.lo) D.hi⟩) (by rw [l1])
          (by rw [l1, l2]; exact le_max_of_le_right h0.le)
        refine ⟨0, ⟨hl0.le, h0.le⟩, ?_⟩
        rcases le_total (-lo D) (hi D) with hc | hc
        · refine ⟨hi D, ⟨hle, le_rfl⟩, by rw [e1, l1],
            by rw [e2, l2, max_eq_right hc], ?_⟩
          unfold mag
          rw [l1, l2, abs_zero, abs_of_nonneg (le_max_of_le_right h0.le), abs_of_neg hl0,
            abs_of_pos h0]
          exact max_eq_right (le_max_of_le_right h0.le)
        · refine ⟨lo D, ⟨le_rfl, hle⟩, by rw [e1, l1],
            by rw [e2, l2, max_eq_left hc]; ring, ?_⟩
          unfold mag
          rw [l1, l2, abs_zero, abs_of_nonneg (le_max_of_le_right h0.le), abs_of_neg hl0,
            abs_of_pos h0]
          exact max_eq_right (le_max_of_le_right h0.le)
  obtain ⟨w₁, m1, w₂, m2, e1, e2, em⟩ := key
  rw [e1, em] at d1
  rw [e2, em] at d2
  refine ⟨g1, g2, ⟨w₁, m1, d1.trans (le_of_eq (by ring))⟩, ⟨w₂, m2, d2.trans (le_of_eq (by ring))⟩⟩

end Library.Numerics.Interval.Jets
