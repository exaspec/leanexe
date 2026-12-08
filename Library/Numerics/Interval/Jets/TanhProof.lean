module

public import Library.Numerics.Interval.Jets.Proof
public import Library.Numerics.Interval.Elementary.HyperbolicProof
public import Library.Numerics.Interval.FunctionsProof

@[expose] public section

/-!
The `tanh` jet against its relation.  The value interval comes from the interval library's
`tanhI_sound`, intersected with `[-1, 1]` by `clamp_sound` since `|tanh| ≤ 1`
(`abs_tanh_le_one`); `1 - y²` comes from `encloses_sub` and `encloses_sq` and is intersected with
`[0, 1]`; the derivatives follow from `encloses_mul`, `encloses_add`, and `encloses_sub`, and
`jetOn_tanh` gives the calculus.  Acceptance follows from `tanhI_accepted` and the bounds of the
polynomial family's `Bounded` at each step, with `abs_bounded` for the squares.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded Bounded.mono add_bounded sub_bounded mul_bounded
  point_bounded)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)

set_option exponentiation.threshold 4096

theorem neg_one_lit : Finite (-1.0 : Float).toBits ∧ value (-1.0 : Float).toBits = -1 := by
  obtain ⟨f, v⟩ := neg_value one_value.1
  exact ⟨f, by rw [v, one_value.2]⟩

/-- An interval clamped to `[lo, hi]` encloses a point of the operand that lies in `[lo, hi]`. -/
theorem encloses_clamp {a : Interval} {lo hi : Float} {v : ℝ} (ha : Encloses a v)
    (h1 : value lo.toBits ≤ v) (h2 : v ≤ value hi.toBits) : Encloses (clamp a lo hi) v :=
  fun h => by
    obtain ⟨sa, hc⟩ := clamp_sound h
    exact hc v (ha sa) h1 h2

theorem tanh_sq_le_one (x : ℝ) : Real.tanh x * Real.tanh x ≤ 1 := by
  have h := abs_tanh_le_one x
  nlinarith [abs_mul_abs_self (Real.tanh x), abs_nonneg (Real.tanh x)]

/-- The value interval of the `tanh` jet encloses `tanh x` for every `x` of the operand's value
interval. -/
theorem encloses_tanhVal {v : Interval} {x : ℝ} (hx : Encloses v x) :
    Encloses (tanhVal v) (Real.tanh x) := by
  have h := abs_le.mp (abs_tanh_le_one x)
  exact encloses_clamp (encloses_tanhI hx) (by rw [neg_one_lit.2]; exact h.1)
    (by rw [one_value.2]; exact h.2)

theorem encloses_one : Encloses (point 1.0) 1 := fun h => by
  have := (point_sound h).2
  rwa [one_value.2] at this

theorem encloses_tanhSlope {y : Interval} {t : ℝ} (hy : Encloses y t) (ht : |t| ≤ 1) :
    Encloses (tanhSlope y) (1 - t * t) := by
  have h1 : t * t ≤ 1 := by nlinarith [abs_mul_abs_self t, abs_nonneg t]
  exact encloses_clamp (encloses_sub encloses_one (encloses_sq hy))
    (by rw [zero_lit_value.2]; linarith) (by rw [one_value.2]; linarith [mul_self_nonneg t])

/-! ### Acceptance -/

theorem abs_bounded {a : Interval} {B : ℝ} (h : Bounded a B) : Bounded (abs a) B := by
  obtain ⟨sa, fl, fh, bl, bh⟩ := h
  have hB : 0 ≤ B := (abs_nonneg _).trans bl
  unfold abs
  rw [ite_eq_left (by simpa using sa)]
  by_cases h1 : (0 : Float) ≤ a.lo
  · rw [ite_eq_left h1]; exact ⟨sa, fl, fh, bl, bh⟩
  · rw [ite_eq_right h1]
    obtain ⟨n1, v1⟩ := neg_value fh
    obtain ⟨n2, v2⟩ := neg_value fl
    by_cases h2 : a.hi ≤ (0 : Float)
    · rw [ite_eq_left h2]
      exact ⟨rfl, n1, n2, by rw [v1, abs_neg]; exact bh, by rw [v2, abs_neg]; exact bl⟩
    · rw [ite_eq_right h2]
      obtain ⟨fm, vm⟩ := fmax_value n2 fh
      obtain ⟨z0, zv⟩ := zero_value
      refine ⟨rfl, z0, fm, by rw [zv]; simpa using hB, ?_⟩
      rw [vm, v2]
      rcases le_total (-value a.lo.toBits) (value a.hi.toBits) with h | h
      · rw [max_eq_right h]; exact bh
      · rw [max_eq_left h, abs_neg]; exact bl

theorem bsub {X Y : Interval} {B1 B2 : ℝ} (hX : Bounded X B1) (hY : Bounded Y B2)
    (h : B1 + B2 ≤ 2 ^ 890) : Bounded (sub X Y) (2 * (B1 + B2) + 1) := by
  have h0 : 0 ≤ B1 + B2 := add_nonneg ((abs_nonneg _).trans hX.2.2.2.1)
    ((abs_nonneg _).trans hY.2.2.2.1)
  have hu : u ≤ 1 / 2 ^ 53 := le_of_eq u_eq
  have hu0 := u_nonneg
  have hm : (1 + u) * (B1 + B2) ≤ (1 + 1 / 2 ^ 53) * (B1 + B2) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  refine (sub_bounded hX hY (by nlinarith)).mono ?_
  have : (1 + u) * (B1 + B2) * (1 + 1 / 2 ^ 52) ≤ (1 + 1 / 2 ^ 53) * (B1 + B2) * (1 + 1 / 2 ^ 52) :=
    mul_le_mul_of_nonneg_right hm (by norm_num)
  nlinarith

/-- An accepted clamp to `[l, h]` of an interval that contains a point of `[l, h]` has ends of
magnitude at most `max |l| |h|`. -/
theorem clamp_bounded {a : Interval} {l h : Float} {v B : ℝ} (hc : Contains a v)
    (fl : Finite l.toBits) (fh : Finite h.toBits) (hv1 : value l.toBits ≤ v)
    (hv2 : v ≤ value h.toBits) (hB1 : |value l.toBits| ≤ B) (hB2 : |value h.toBits| ≤ B) :
    Bounded (clamp a l h) B := by
  obtain ⟨sa, fal, fah, h1, h2⟩ := hc
  unfold clamp
  rw [ite_eq_left (by simp [sa, (finite_iff _).mpr fl, (finite_iff _).mpr fh])]
  obtain ⟨f1, v1⟩ := fmax_value fal fl
  obtain ⟨f2, v2⟩ := fmin_value fah fh
  refine ⟨rfl, f1, f2, ?_, ?_⟩
  · show |value (fmax a.lo l).toBits| ≤ B
    rw [v1, abs_le]
    have a1 := abs_le.mp hB1
    have a2 := abs_le.mp hB2
    constructor
    · exact a1.1.trans (le_max_right _ _)
    · exact max_le (by linarith) a1.2
  · show |value (fmin a.hi h).toBits| ≤ B
    rw [v2, abs_le]
    have a1 := abs_le.mp hB1
    have a2 := abs_le.mp hB2
    constructor
    · exact le_min (by linarith) a2.1
    · exact (min_le_right _ _).trans a2.2

/-! ### Soundness -/

/-- The soundness of the `tanh` jet for any intervals `y` and `s` that enclose `tanh x` and
`1 - tanh² x` at every point `x` of the operand's value interval. -/
theorem jetTanhOf_sound {y s : Interval} {Z : Jet2}
    (hy : ∀ x, Contains Z.val x → Encloses y (Real.tanh x))
    (hs : ∀ x, Contains Z.val x → Encloses s (1 - Real.tanh x * Real.tanh x))
    (h : Accepted (jetTanhOf y s Z)) :
    ∀ a b z, JetOn Z a b z → JetOn (jetTanhOf y s Z) a b fun t => Real.tanh (z t) := by
  obtain ⟨s0, s1, s2⟩ := h
  intro a b z hz
  refine jetOn_tanh (fun x cx => hy x cx s0) (fun x x₁ cx cx1 => ?_)
    (fun x x₁ x₂ cx cx1 cx2 => ?_) hz
  · have e : (1 - Real.tanh x ^ 2) * x₁ = (1 - Real.tanh x * Real.tanh x) * x₁ := by ring
    rw [e]
    exact encloses_mul (hs x cx) (fun _ => cx1) s1
  · have e : (1 - Real.tanh x ^ 2) * (x₂ - 2 * Real.tanh x * x₁ ^ 2) =
        (1 - Real.tanh x * Real.tanh x) *
          (x₂ - (Real.tanh x + Real.tanh x) * (x₁ * x₁)) := by ring
    rw [e]
    exact encloses_mul (hs x cx) (encloses_sub (fun _ => cx2)
      (encloses_mul (encloses_add (hy x cx) (hy x cx)) (encloses_sq (fun _ => cx1)))) s2

theorem jetTanhOf_operand {y s : Interval} {Z : Jet2} (h : Accepted (jetTanhOf y s Z)) :
    Z.d1.status = 0 ∧ Z.d2.status = 0 := by
  obtain ⟨-, s1, s2⟩ := h
  obtain ⟨-, z1, -⟩ := mul_sound s1
  obtain ⟨-, t2, -⟩ := mul_sound s2
  obtain ⟨z2, -, -⟩ := sub_sound t2
  exact ⟨z1, z2⟩

/-- Acceptance of the `tanh` jet from bounds of `y`, `s`, and the operand's derivatives. -/
theorem jetTanhOf_accepts {y s : Interval} {Z : Jet2} (hy : Bounded y 1) (hs : Bounded s 1)
    (B1 : Bounded Z.d1 (2 ^ 200)) (B2 : Bounded Z.d2 (2 ^ 200)) :
    Accepted (jetTanhOf y s Z) := by
  have hd1 := bmul hs B1 (by norm_num)
  have hq := bmul (abs_bounded B1) (abs_bounded B1) (by norm_num)
  have hyy := badd hy hy (by norm_num)
  have hr := bmul hyy hq (by norm_num)
  have ht2 := bsub B2 hr (by norm_num)
  have hd2 := bmul hs ht2 (by norm_num)
  exact ⟨hy.1, hd1.1, hd2.1⟩

theorem clamp_status01 (a : Interval) (l h : Float) :
    (clamp a l h).status = 0 ∨ (clamp a l h).status = 1 := by
  unfold clamp; split <;> simp

/-- An accepted `tanhVal` of an interval that contains a real lies within `[-1, 1]`. -/
theorem tanhVal_range {v : Interval} {x : ℝ} (hc : Contains v x) (h : (tanhVal v).status = 0) :
    -1 ≤ lo (tanhVal v) ∧ hi (tanhVal v) ≤ 1 := by
  obtain ⟨st, -⟩ := clamp_sound h
  obtain ⟨-, fl, fh, -⟩ := (tanhI_sound st).2 x hc
  unfold tanhVal clamp at *
  rw [ite_eq_left (by simp [st, (finite_iff _).mpr neg_one_lit.1, (finite_iff _).mpr one_value.1])]
  obtain ⟨-, v1⟩ := fmax_value fl neg_one_lit.1
  obtain ⟨-, v2⟩ := fmin_value fh one_value.1
  unfold lo hi
  dsimp only
  rw [v1, v2, neg_one_lit.2, one_value.2]
  exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- The acceptance of the `tanh` jet of a valid operand of moderate magnitude. -/
theorem jetTanhOf_small {Z : Jet2} (hZ : Small Z (2 ^ 200)) :
    Accepted (jetTanhOf (tanhVal Z.val) (tanhSlope (tanhVal Z.val)) Z) := by
  obtain ⟨Bv, B1, B2⟩ := hZ.bounded
  obtain ⟨sv, fvl, fvh, hord⟩ := hZ.valid.1
  have cx : Contains Z.val (lo Z.val) := ⟨sv, fvl, fvh, le_rfl, hord⟩
  have ta := tanhI_accepted cx
  have ct : Contains (tanhI Z.val) (Real.tanh (lo Z.val)) := (tanhI_sound ta).2 _ cx
  have ht := abs_le.mp (abs_tanh_le_one (lo Z.val))
  have hy : Bounded (tanhVal Z.val) 1 :=
    clamp_bounded ct neg_one_lit.1 one_value.1 (by rw [neg_one_lit.2]; exact ht.1)
      (by rw [one_value.2]; exact ht.2) (by rw [neg_one_lit.2]; norm_num)
      (by rw [one_value.2]; norm_num)
  have cy : Contains (tanhVal Z.val) (Real.tanh (lo Z.val)) :=
    encloses_tanhVal (fun _ => cx) hy.1
  have hsq : Bounded (sq (tanhVal Z.val)) (2 * (1 * 1) + 1) :=
    bmul (abs_bounded hy) (abs_bounded hy) (by norm_num)
  have h1 : Bounded (point 1.0) 1 := by
    have := point_bounded one_value.1
    rwa [one_value.2, abs_one] at this
  have hs0 := bsub h1 hsq (by norm_num)
  have cs0 : Contains (sub (point 1.0) (sq (tanhVal Z.val)))
      (1 - Real.tanh (lo Z.val) * Real.tanh (lo Z.val)) :=
    encloses_sub encloses_one (encloses_sq (fun _ => cy)) hs0.1
  have hs : Bounded (tanhSlope (tanhVal Z.val)) 1 :=
    clamp_bounded cs0 zero_lit_value.1 one_value.1
      (by rw [zero_lit_value.2]; linarith [tanh_sq_le_one (lo Z.val)])
      (by rw [one_value.2]; linarith [mul_self_nonneg (Real.tanh (lo Z.val))])
      (by rw [zero_lit_value.2]; norm_num) (by rw [one_value.2]; norm_num)
  exact jetTanhOf_accepts hy hs B1 B2

theorem jetTanh_eq_of (Z : Jet2) (h : jetOk Z = true) :
    jetTanh Z = jetTanhOf (tanhVal Z.val) (tanhSlope (tanhVal Z.val)) Z := by
  rw [jetTanh, ite_eq_left h]; rfl

theorem jetTanh_eq_not (Z : Jet2) (h : ¬jetOk Z = true) : jetTanh Z = invalidJet := by
  rw [jetTanh, ite_eq_right h]

theorem jetTanhOf_status {y s : Interval} {Z : Jet2} (hy : y.status = 0 ∨ y.status = 1) :
    ∀ I ∈ [(jetTanhOf y s Z).val, (jetTanhOf y s Z).d1, (jetTanhOf y s Z).d2],
      I.status = 0 ∨ I.status = 1 := by
  simp only [jetTanhOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hy, mul_status01 _ _, mul_status01 _ _⟩

theorem jetTanh_sound (Z : Jet2) : JetTanhSpec Z (jetTanh Z) := by
  unfold JetTanhSpec
  by_cases hv : jetOk Z = true
  · rw [jetTanh_eq_of Z hv]
    have hW := (jetOk_iff Z).mp hv
    have hy01 : (tanhVal Z.val).status = 0 ∨ (tanhVal Z.val).status = 1 := clamp_status01 _ _ _
    have st := jetTanhOf_status (s := tanhSlope (tanhVal Z.val)) (Z := Z) hy01
    refine ⟨⟨fun h => absurd h (not_invalid_of_status hy01), fun h => absurd hW h⟩,
      fun _ => st, fun h => ?_, fun hZ => jetTanhOf_small hZ⟩
    obtain ⟨z1, z2⟩ := jetTanhOf_operand h
    obtain ⟨st0, -⟩ := clamp_sound h.1
    obtain ⟨zv, -⟩ := tanhI_sound st0
    have hV : JetValid Z := hW.valid ⟨zv, z1, z2⟩
    obtain ⟨sv, fvl, fvh, hord⟩ := hV.1
    have cx : Contains Z.val (lo Z.val) := ⟨sv, fvl, fvh, le_rfl, hord⟩
    exact ⟨hV, jetTanhOf_sound (fun x cx => encloses_tanhVal (fun _ => cx))
      (fun x cx => encloses_tanhSlope (encloses_tanhVal (fun _ => cx)) (abs_tanh_le_one x)) h,
      tanhVal_range cx h.1⟩
  · rw [jetTanh_eq_not Z hv]
    have hnv : ¬JetWellFormed Z := fun h => hv ((jetOk_iff Z).mpr h)
    exact ⟨⟨fun _ => hnv, fun _ => invalidJet_invalid⟩, fun h => absurd h hnv,
      fun h => absurd h not_accepted_invalidJet, fun hZ => absurd hZ.valid.wellFormed hnv⟩

end Library.Numerics.Interval.Jets
