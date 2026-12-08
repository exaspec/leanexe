module

public import Library.Numerics.Interval.Jets.RealProof
public import Library.Numerics.Interval.Cells.Steps
public import Library.Numerics.Interval.ArithEncloses

@[expose] public section

/-!
The scalar jet operations against their relations.  `add_near` and `mul_near` bound the distance
of the interval library's `add` and `mul` from exact interval arithmetic, from the distance of each
outward step (`Cells.add_step`, `Cells.mul_step` of the cell family) and the Lipschitz bounds of
`min` and `max`.  `badd` and `bmul` give acceptance from bounds on the operands' magnitudes, from
the polynomial family's `add_bounded` and `mul_bounded`.  `jetConst_sound`, `jetAdd_sound`, and
`jetMul_sound` combine them with the interval library's soundness theorems and the calculus of
`RealProof.lean`.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded Bounded.mono add_bounded mul_bounded)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)

set_option exponentiation.threshold 4096

/-! ### Distances from exact interval arithmetic -/

theorem Near.mono {I : Interval} {l h e e' : ℝ} (hn : Near I l h e) (he : e ≤ e') :
    Near I l h e' :=
  ⟨hn.1, hn.2.1, hn.2.2.1.trans he, hn.2.2.2.trans he⟩

/-- The sum of two intervals within `ex` and `ey` of exact ends lies within
`ex + ey + (P + ex + ey) / 2^51 + 2^-1074` of the exact sum, where `P` bounds the exact sums. -/
theorem add_near {X Y : Interval} {xl xh yl yh ex ey P : ℝ} (hX : Near X xl xh ex)
    (hY : Near Y yl yh ey) (hP : max |xl + yl| |xh + yh| ≤ P) (h : (add X Y).status = 0) :
    Near (add X Y) (xl + yl) (xh + yh) (ex + ey + (P + ex + ey) / 2 ^ 51 + 1 / 2 ^ 1074) := by
  unfold add at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  rw [he]
  obtain ⟨-, -, fl, -, dl⟩ := Cells.add_step hl
  obtain ⟨-, -, fh, -, dh⟩ := Cells.add_step hh
  obtain ⟨-, -, ex1, ex2⟩ := hX
  obtain ⟨-, -, ey1, ey2⟩ := hY
  unfold lo at ex1 ey1
  unfold hi at ex2 ey2
  have key : ∀ (r x' y' xe ye : ℝ), |r - (x' + y')| ≤ |x' + y'| / 2 ^ 51 + 1 / 2 ^ 1074 →
      |x' - xe| ≤ ex → |y' - ye| ≤ ey → |xe + ye| ≤ P →
      |r - (xe + ye)| ≤ ex + ey + (P + ex + ey) / 2 ^ 51 + 1 / 2 ^ 1074 := by
    intro r x' y' xe ye hr hx hy hp
    have h1 := abs_sub_le r (x' + y') (xe + ye)
    have h2 : |x' + y' - (xe + ye)| ≤ |x' - xe| + |y' - ye| := by
      have := abs_add_le (x' - xe) (y' - ye); rwa [show x' - xe + (y' - ye) = x' + y' - (xe + ye) by ring] at this
    have h3 := abs_sub_abs_le_abs_sub (x' + y') (xe + ye)
    have h4 : |x' + y'| / 2 ^ 51 ≤ (P + ex + ey) / 2 ^ 51 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨fl, fh, ?_, ?_⟩
  · exact key _ _ _ _ _ dl ex1 ey1 ((le_max_left _ _).trans hP)
  · exact key _ _ _ _ _ dh ex2 ey2 ((le_max_right _ _).trans hP)

theorem abs_corner_le (I J : Interval) {x y : ℝ} (hx : x = lo I ∨ x = hi I)
    (hy : y = lo J ∨ y = hi J) : |x * y| ≤ mag I * mag J := by
  rw [abs_mul]
  have hx' : |x| ≤ mag I := by rcases hx with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hy' : |y| ≤ mag J := by rcases hy with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  exact mul_le_mul hx' hy' (abs_nonneg _) ((abs_nonneg _).trans hx')

theorem abs_mulLo_le (I J : Interval) : |mulLo I J| ≤ mag I * mag J := by
  unfold mulLo
  have c1 := abs_corner_le I J (Or.inl rfl) (Or.inl rfl)
  have c2 := abs_corner_le I J (Or.inl rfl) (Or.inr rfl)
  have c3 := abs_corner_le I J (Or.inr rfl) (Or.inl rfl)
  have c4 := abs_corner_le I J (Or.inr rfl) (Or.inr rfl)
  rw [abs_le] at *
  constructor
  · exact le_min (le_min c1.1 c2.1) (le_min c3.1 c4.1)
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans c1.2)

theorem abs_mulHi_le (I J : Interval) : |mulHi I J| ≤ mag I * mag J := by
  unfold mulHi
  have c1 := abs_corner_le I J (Or.inl rfl) (Or.inl rfl)
  have c2 := abs_corner_le I J (Or.inl rfl) (Or.inr rfl)
  have c3 := abs_corner_le I J (Or.inr rfl) (Or.inl rfl)
  have c4 := abs_corner_le I J (Or.inr rfl) (Or.inr rfl)
  rw [abs_le] at *
  constructor
  · exact (c1.1.trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact max_le (max_le c1.2 c2.2) (max_le c3.2 c4.2)

theorem min4_dist {a b c d a' b' c' d' e : ℝ} (ha : |a - a'| ≤ e) (hb : |b - b'| ≤ e)
    (hc : |c - c'| ≤ e) (hd : |d - d'| ≤ e) :
    |min (min a b) (min c d) - min (min a' b') (min c' d')| ≤ e := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le ha hb)
  · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hc hd)

theorem max4_dist {a b c d a' b' c' d' e : ℝ} (ha : |a - a'| ≤ e) (hb : |b - b'| ≤ e)
    (hc : |c - c'| ≤ e) (hd : |d - d'| ≤ e) :
    |max (max a b) (max c d) - max (max a' b') (max c' d')| ≤ e := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le ha hb)
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le hc hd)

/-- One corner of an accepted product. -/
theorem corner_dist {up : Bool} {I J : Interval} {x y : Float}
    (hx : value x.toBits = lo I ∨ value x.toBits = hi I)
    (hy : value y.toBits = lo J ∨ value y.toBits = hi J) (h : (outMul up x y).status = 0) :
    Finite (outMul up x y).value.toBits ∧
      |value (outMul up x y).value.toBits - value x.toBits * value y.toBits| ≤
        mag I * mag J / 2 ^ 51 + 1 / 2 ^ 1073 := by
  obtain ⟨-, -, f, -, d⟩ := Cells.mul_step h
  refine ⟨f, d.trans ?_⟩
  have := abs_corner_le I J hx hy
  have : |value x.toBits * value y.toBits| / 2 ^ 51 ≤ mag I * mag J / 2 ^ 51 :=
    div_le_div_of_nonneg_right this (by positivity)
  linarith

/-- The product of two intervals lies within `mag I mag J / 2^51 + 2^-1073` of the exact product
of their ends. -/
theorem mul_near {I J : Interval} (h : (mul I J).status = 0) :
    Near (mul I J) (mulLo I J) (mulHi I J) (mag I * mag J / 2 ^ 51 + 1 / 2 ^ 1073) := by
  unfold mul at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  rw [he]
  unfold mulEnd at hl hh ⊢
  obtain ⟨l1, l2, l3, l4⟩ := extreme_accepted hl
  obtain ⟨u1, u2, u3, u4⟩ := extreme_accepted hh
  obtain ⟨fl1, dl1⟩ := corner_dist (I := I) (J := J) (Or.inl rfl) (Or.inl rfl) l1
  obtain ⟨fl2, dl2⟩ := corner_dist (I := I) (J := J) (Or.inl rfl) (Or.inr rfl) l2
  obtain ⟨fl3, dl3⟩ := corner_dist (I := I) (J := J) (Or.inr rfl) (Or.inl rfl) l3
  obtain ⟨fl4, dl4⟩ := corner_dist (I := I) (J := J) (Or.inr rfl) (Or.inr rfl) l4
  obtain ⟨fu1, du1⟩ := corner_dist (I := I) (J := J) (Or.inl rfl) (Or.inl rfl) u1
  obtain ⟨fu2, du2⟩ := corner_dist (I := I) (J := J) (Or.inl rfl) (Or.inr rfl) u2
  obtain ⟨fu3, du3⟩ := corner_dist (I := I) (J := J) (Or.inr rfl) (Or.inl rfl) u3
  obtain ⟨fu4, du4⟩ := corner_dist (I := I) (J := J) (Or.inr rfl) (Or.inr rfl) u4
  obtain ⟨fL, vL⟩ := extreme_lower hl fl1 fl2 fl3 fl4
  obtain ⟨fU, vU⟩ := extreme_upper hh fu1 fu2 fu3 fu4
  refine ⟨fL, fU, ?_, ?_⟩
  · show |value _ - _| ≤ _
    rw [vL]
    exact min4_dist dl1 dl2 dl3 dl4
  · show |value _ - _| ≤ _
    rw [vU]
    exact max4_dist du1 du2 du3 du4

/-! ### Acceptance from magnitudes -/

theorem badd {X Y : Interval} {B1 B2 : ℝ} (hX : Bounded X B1) (hY : Bounded Y B2)
    (h : B1 + B2 ≤ 2 ^ 890) : Bounded (add X Y) (2 * (B1 + B2) + 1) := by
  have h0 : 0 ≤ B1 + B2 := add_nonneg ((abs_nonneg _).trans hX.2.2.2.1)
    ((abs_nonneg _).trans hY.2.2.2.1)
  have hu : u ≤ 1 / 2 ^ 53 := le_of_eq u_eq
  have hu0 := u_nonneg
  have hm : (1 + u) * (B1 + B2) ≤ (1 + 1 / 2 ^ 53) * (B1 + B2) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  refine (add_bounded hX hY (by nlinarith)).mono ?_
  have : (1 + u) * (B1 + B2) * (1 + 1 / 2 ^ 52) ≤ (1 + 1 / 2 ^ 53) * (B1 + B2) * (1 + 1 / 2 ^ 52) :=
    mul_le_mul_of_nonneg_right hm (by norm_num)
  nlinarith

theorem bmul {X Y : Interval} {B1 B2 : ℝ} (hX : Bounded X B1) (hY : Bounded Y B2)
    (h : B1 * B2 ≤ 2 ^ 890) : Bounded (mul X Y) (2 * (B1 * B2) + 1) := by
  have h1 : 0 ≤ B1 := (abs_nonneg _).trans hX.2.2.2.1
  have h2 : 0 ≤ B2 := (abs_nonneg _).trans hY.2.2.2.1
  have h0 : 0 ≤ B1 * B2 := mul_nonneg h1 h2
  have hu : u ≤ 1 / 2 ^ 53 := le_of_eq u_eq
  have hu0 := u_nonneg
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have hm : (1 + u) * (B1 * B2) ≤ (1 + 1 / 2 ^ 53) * (B1 * B2) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  refine (mul_bounded hX hY (by rw [hη]; nlinarith)).mono ?_
  rw [hη]
  have : ((1 + u) * (B1 * B2) + 1 / 2 ^ 1075) * (1 + 1 / 2 ^ 52) ≤
      ((1 + 1 / 2 ^ 53) * (B1 * B2) + 1 / 2 ^ 1075) * (1 + 1 / 2 ^ 52) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  nlinarith

theorem Small.bounded {J : Jet2} {B : ℝ} (h : Small J B) :
    Bounded J.val B ∧ Bounded J.d1 B ∧ Bounded J.d2 B := by
  have one : ∀ I ∈ [J.val, J.d1, J.d2], Bounded I B := fun I hI => by
    obtain ⟨⟨s, fl, fh, -⟩, m⟩ := h I hI
    exact ⟨s, fl, fh, (le_max_left _ _).trans m, (le_max_right _ _).trans m⟩
  exact ⟨one _ (by simp), one _ (by simp), one _ (by simp)⟩

/-! ### The operations -/

theorem point_zero : point 0.0 = ⟨0, 0.0, 0.0⟩ := by
  unfold point; rw [ite_eq_left ((finite_iff _).mpr zero_lit_value.1)]

theorem contains_zero : Contains (point 0.0) 0 := by
  rw [point_zero]
  exact ⟨rfl, zero_lit_value.1, zero_lit_value.1, by rw [zero_lit_value.2], by rw [zero_lit_value.2]⟩

/-- An accepted sum has operands with finite ends. -/
theorem add_operands {X Y : Interval} (h : (add X Y).status = 0) :
    Near X (lo X) (hi X) 0 ∧ Near Y (lo Y) (hi Y) 0 := by
  unfold add at h
  obtain ⟨-, hl, hh, -⟩ := join_accepted h
  obtain ⟨fxl, fyl, -⟩ := Cells.add_step hl
  obtain ⟨fxh, fyh, -⟩ := Cells.add_step hh
  exact ⟨⟨fxl, fxh, by simp, by simp⟩, ⟨fyl, fyh, by simp, by simp⟩⟩

theorem max_abs_add_le (X Y : Interval) :
    max |lo X + lo Y| |hi X + hi Y| ≤ mag X + mag Y :=
  max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem add_near_exact {X Y : Interval} (h : (add X Y).status = 0) :
    Near (add X Y) (lo X + lo Y) (hi X + hi Y) ((mag X + mag Y) / 2 ^ 51 + 1 / 2 ^ 1074) := by
  obtain ⟨nx, ny⟩ := add_operands h
  refine (add_near nx ny (max_abs_add_le X Y) h).mono (le_of_eq ?_)
  ring

theorem max_abs_mul_le (X Y U V : Interval) :
    max |mulLo X Y + mulLo U V| |mulHi X Y + mulHi U V| ≤ mag X * mag Y + mag U * mag V :=
  max_le ((abs_add_le _ _).trans (add_le_add (abs_mulLo_le X Y) (abs_mulLo_le U V)))
    ((abs_add_le _ _).trans (add_le_add (abs_mulHi_le X Y) (abs_mulHi_le U V)))

theorem jetAddCore_sound (A B : Jet2) :
    (Accepted (jetAddCore A B) → Accepted A ∧ Accepted B ∧
      (∀ a b f g, JetOn A a b f → JetOn B a b g → JetOn (jetAddCore A B) a b (f + g)) ∧
      (∀ p ∈ [(A.val, B.val, (jetAddCore A B).val), (A.d1, B.d1, (jetAddCore A B).d1),
          (A.d2, B.d2, (jetAddCore A B).d2)],
        Near p.2.2 (lo p.1 + lo p.2.1) (hi p.1 + hi p.2.1)
          ((mag p.1 + mag p.2.1) / 2 ^ 51 + 1 / 2 ^ 1074))) ∧
    (Small A (2 ^ 888) → Small B (2 ^ 888) → Accepted (jetAddCore A B)) := by
  unfold Accepted jetAddCore
  dsimp only
  refine ⟨fun ⟨s0, s1, s2⟩ => ?_, fun hA hB => ?_⟩
  · obtain ⟨a0, b0, c0⟩ := add_sound s0
    obtain ⟨a1, b1, c1⟩ := add_sound s1
    obtain ⟨a2, b2, c2⟩ := add_sound s2
    refine ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩,
      fun a b f g hf hg => jetOn_add c0 c1 c2 hf hg, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨add_near_exact s0, add_near_exact s1, add_near_exact s2⟩
  · obtain ⟨A0, A1, A2⟩ := hA.bounded
    obtain ⟨B0, B1, B2⟩ := hB.bounded
    have hb : (2 : ℝ) ^ 888 + 2 ^ 888 ≤ 2 ^ 890 := by norm_num
    exact ⟨(badd A0 B0 hb).1, (badd A1 B1 hb).1, (badd A2 B2 hb).1⟩

theorem jetMulCore_sound (A B : Jet2) :
    (Accepted (jetMulCore A B) → Accepted A ∧ Accepted B ∧
      (∀ a b f g, JetOn A a b f → JetOn B a b g → JetOn (jetMulCore A B) a b (f * g)) ∧
      Near (jetMulCore A B).val (mulLo A.val B.val) (mulHi A.val B.val)
        (mag A.val * mag B.val / 2 ^ 51 + 1 / 2 ^ 1073) ∧
      Near (jetMulCore A B).d1 (mulLo A.d1 B.val + mulLo A.val B.d1)
        (mulHi A.d1 B.val + mulHi A.val B.d1)
        ((mag A.d1 * mag B.val + mag A.val * mag B.d1) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      Near (jetMulCore A B).d2 (mulLo A.d2 B.val + 2 * mulLo A.d1 B.d1 + mulLo A.val B.d2)
        (mulHi A.d2 B.val + 2 * mulHi A.d1 B.d1 + mulHi A.val B.d2)
        ((mag A.d2 * mag B.val + 2 * (mag A.d1 * mag B.d1) + mag A.val * mag B.d2) / 2 ^ 48 +
          1 / 2 ^ 1068)) ∧
    (Small A (2 ^ 200) → Small B (2 ^ 200) → Accepted (jetMulCore A B)) := by
  unfold Accepted jetMulCore
  dsimp only
  refine ⟨fun ⟨s0, s1, s2⟩ => ?_, fun hA hB => ?_⟩
  · obtain ⟨av, bv, cv⟩ := mul_sound s0
    obtain ⟨p1, q1, -⟩ := add_sound s1
    obtain ⟨a1, -, -⟩ := mul_sound p1
    obtain ⟨-, b1, -⟩ := mul_sound q1
    obtain ⟨r1, y2, -⟩ := add_sound s2
    obtain ⟨x2, pp, -⟩ := add_sound r1
    obtain ⟨a2, -, -⟩ := mul_sound x2
    obtain ⟨-, b2, -⟩ := mul_sound y2
    obtain ⟨p, -, -⟩ := add_sound pp
    refine ⟨⟨av, a1, a2⟩, ⟨bv, b1, b2⟩, fun a b f g hf hg => ?_, mul_near s0, ?_, ?_⟩
    · refine jetOn_mul cv (fun x x₁ y y₁ cx cx1 cy cy1 => ?_)
        (fun x x₁ x₂ y y₁ y₂ cx cx1 cx2 cy cy1 cy2 => ?_) hf hg
      · exact encloses_add (encloses_mul (fun _ => cx1) (fun _ => cy))
          (encloses_mul (fun _ => cx) (fun _ => cy1)) s1
      · have e : x₂ * y + 2 * (x₁ * y₁) + x * y₂ = x₂ * y + (x₁ * y₁ + x₁ * y₁) + x * y₂ := by
          ring
        rw [e]
        have hp := encloses_mul (fun _ => cx1) (fun _ => cy1)
        exact encloses_add (encloses_add (encloses_mul (fun _ => cx2) (fun _ => cy))
          (encloses_add hp hp)) (encloses_mul (fun _ => cx) (fun _ => cy2)) s2
    · refine (add_near (mul_near p1) (mul_near q1) (max_abs_mul_le _ _ _ _) s1).mono ?_
      have h0 : 0 ≤ mag A.d1 * mag B.val + mag A.val * mag B.d1 :=
        (abs_nonneg _).trans (le_max_left _ _ |>.trans (max_abs_mul_le A.d1 B.val A.val B.d1))
      nlinarith
    · have hPp : max |mulLo A.d1 B.d1 + mulLo A.d1 B.d1| |mulHi A.d1 B.d1 + mulHi A.d1 B.d1| ≤
          2 * (mag A.d1 * mag B.d1) := by
        have := max_abs_mul_le A.d1 B.d1 A.d1 B.d1
        linarith
      have hpp := add_near (mul_near p) (mul_near p) hPp pp
      have hx2 := mul_near x2
      have hP1 : max |mulLo A.d2 B.val + (mulLo A.d1 B.d1 + mulLo A.d1 B.d1)|
          |mulHi A.d2 B.val + (mulHi A.d1 B.d1 + mulHi A.d1 B.d1)| ≤
          mag A.d2 * mag B.val + 2 * (mag A.d1 * mag B.d1) := by
        have l1 := abs_mulLo_le A.d2 B.val
        have l2 := abs_mulLo_le A.d1 B.d1
        have h1 := abs_mulHi_le A.d2 B.val
        have h2 := abs_mulHi_le A.d1 B.d1
        refine max_le ?_ ?_
        · calc _ ≤ |mulLo A.d2 B.val| + (|mulLo A.d1 B.d1| + |mulLo A.d1 B.d1|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ _ := by linarith
        · calc _ ≤ |mulHi A.d2 B.val| + (|mulHi A.d1 B.d1| + |mulHi A.d1 B.d1|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ _ := by linarith
      have hs1 := add_near hx2 hpp hP1 r1
      have hy2 := mul_near y2
      have hP2 : max |mulLo A.d2 B.val + (mulLo A.d1 B.d1 + mulLo A.d1 B.d1) + mulLo A.val B.d2|
          |mulHi A.d2 B.val + (mulHi A.d1 B.d1 + mulHi A.d1 B.d1) + mulHi A.val B.d2| ≤
          mag A.d2 * mag B.val + 2 * (mag A.d1 * mag B.d1) + mag A.val * mag B.d2 := by
        have l3 := abs_mulLo_le A.val B.d2
        have h3 := abs_mulHi_le A.val B.d2
        refine max_le ?_ ?_
        · exact (abs_add_le _ _).trans (add_le_add ((le_max_left _ _).trans hP1) l3)
        · exact (abs_add_le _ _).trans (add_le_add ((le_max_right _ _).trans hP1) h3)
      have hs2 := add_near hs1 hy2 hP2 s2
      have e1 : mulLo A.d2 B.val + (mulLo A.d1 B.d1 + mulLo A.d1 B.d1) + mulLo A.val B.d2 =
          mulLo A.d2 B.val + 2 * mulLo A.d1 B.d1 + mulLo A.val B.d2 := by ring
      have e2 : mulHi A.d2 B.val + (mulHi A.d1 B.d1 + mulHi A.d1 B.d1) + mulHi A.val B.d2 =
          mulHi A.d2 B.val + 2 * mulHi A.d1 B.d1 + mulHi A.val B.d2 := by ring
      rw [e1, e2] at hs2
      refine hs2.mono ?_
      have q0 : 0 ≤ mag A.d1 * mag B.d1 := mul_nonneg ((abs_nonneg _).trans (le_max_left _ _))
        ((abs_nonneg _).trans (le_max_left _ _))
      have r0 : 0 ≤ mag A.d2 * mag B.val := mul_nonneg ((abs_nonneg _).trans (le_max_left _ _))
        ((abs_nonneg _).trans (le_max_left _ _))
      have t0 : 0 ≤ mag A.val * mag B.d2 := mul_nonneg ((abs_nonneg _).trans (le_max_left _ _))
        ((abs_nonneg _).trans (le_max_left _ _))
      nlinarith
  · obtain ⟨A0, A1, A2⟩ := hA.bounded
    obtain ⟨B0, B1, B2⟩ := hB.bounded
    have m := fun {X Y : Interval} (hX : Bounded X (2 ^ 200)) (hY : Bounded Y (2 ^ 200)) =>
      bmul hX hY (by norm_num)
    have pv := m A0 B0
    have p1 := m A1 B0
    have q1 := m A0 B1
    have p := m A1 B1
    have x2 := m A2 B0
    have y2 := m A0 B2
    have d1 := badd p1 q1 (by norm_num)
    have pp := badd p p (by norm_num)
    have s1 := badd x2 pp (by norm_num)
    have s2 := badd s1 y2 (by norm_num)
    exact ⟨pv.1, d1.1, s2.1⟩

/-! ### Operand checks and statuses -/

theorem proper_iff (I : Interval) : proper I = true ↔ Proper I := by
  unfold proper Proper lo hi
  simp only [Bool.and_eq_true, beq_iff_eq]
  simp only [finite_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨s, fl⟩, fh⟩, h⟩
    exact ⟨s, fl, fh, (le_iff_value fl fh).mp h⟩
  · rintro ⟨s, fl, fh, h⟩
    exact ⟨⟨⟨s, fl⟩, fh⟩, (le_iff_value fl fh).mpr h⟩

theorem wellFormed_iff (I : Interval) : wellFormed I = true ↔ WellFormed I := by
  unfold wellFormed WellFormed
  rw [Bool.or_eq_true, proper_iff, beq_iff_eq]

theorem jetOk_iff (J : Jet2) : jetOk J = true ↔ JetWellFormed J := by
  unfold jetOk JetWellFormed
  simp only [Bool.and_eq_true, wellFormed_iff, and_assoc]

theorem Small.valid {J : Jet2} {B : ℝ} (h : Small J B) : JetValid J :=
  ⟨(h _ (by simp)).1, (h _ (by simp)).1, (h _ (by simp)).1⟩

theorem JetValid.wellFormed {J : Jet2} (h : JetValid J) : JetWellFormed J :=
  ⟨Or.inl h.1, Or.inl h.2.1, Or.inl h.2.2⟩

theorem WellFormed.proper {I : Interval} (h : WellFormed I) (hs : I.status = 0) : Proper I :=
  h.resolve_right fun h1 => by rw [h1] at hs; exact absurd hs (by decide)

theorem JetWellFormed.valid {J : Jet2} (h : JetWellFormed J) (ha : Accepted J) : JetValid J :=
  ⟨h.1.proper ha.1, h.2.1.proper ha.2.1, h.2.2.proper ha.2.2⟩

theorem join_status01 (ok : Bool) (l h : Checked) :
    (join ok l h).status = 0 ∨ (join ok l h).status = 1 := by
  unfold join; split <;> simp

theorem add_status01 (a b : Interval) : (add a b).status = 0 ∨ (add a b).status = 1 :=
  join_status01 _ _ _

theorem mul_status01 (a b : Interval) : (mul a b).status = 0 ∨ (mul a b).status = 1 :=
  join_status01 _ _ _

theorem invalidJet_invalid : Invalid invalidJet := ⟨rfl, rfl, rfl⟩

theorem not_invalid_of_status {J : Jet2} (h : J.val.status = 0 ∨ J.val.status = 1) :
    ¬Invalid J := fun hi => by rcases h with h | h <;> rw [hi.1] at h <;> exact absurd h (by decide)

theorem not_accepted_invalidJet : ¬Accepted invalidJet := fun h => absurd h.1 (by decide)

theorem jetAdd_sound (A B : Jet2) : JetAddSpec A B (jetAdd A B) := by
  obtain ⟨hacc, hsmall⟩ := jetAddCore_sound A B
  unfold JetAddSpec jetAdd
  by_cases hv : (jetOk A && jetOk B) = true
  · rw [ite_eq_left hv]
    simp only [Bool.and_eq_true, jetOk_iff] at hv
    have st : ∀ I ∈ [(jetAddCore A B).val, (jetAddCore A B).d1, (jetAddCore A B).d2],
        I.status = 0 ∨ I.status = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨add_status01 _ _, add_status01 _ _, add_status01 _ _⟩
    exact ⟨⟨fun h => absurd h (not_invalid_of_status (st _ (by simp))), fun h => absurd hv h⟩,
      fun _ => st, fun h => ⟨hv.1.valid (hacc h).1, hv.2.valid (hacc h).2.1, (hacc h).2.2⟩,
      hsmall⟩
  · rw [ite_eq_right hv]
    have hnv : ¬(JetWellFormed A ∧ JetWellFormed B) := fun h =>
      hv (by simp [(jetOk_iff A).mpr h.1, (jetOk_iff B).mpr h.2])
    exact ⟨⟨fun _ => hnv, fun _ => invalidJet_invalid⟩, fun h => absurd h hnv,
      fun h => absurd h not_accepted_invalidJet,
      fun hA hB => absurd ⟨hA.valid.wellFormed, hB.valid.wellFormed⟩ hnv⟩

theorem jetMul_sound (A B : Jet2) : JetMulSpec A B (jetMul A B) := by
  obtain ⟨hacc, hsmall⟩ := jetMulCore_sound A B
  unfold JetMulSpec jetMul
  by_cases hv : (jetOk A && jetOk B) = true
  · rw [ite_eq_left hv]
    simp only [Bool.and_eq_true, jetOk_iff] at hv
    have st : ∀ I ∈ [(jetMulCore A B).val, (jetMulCore A B).d1, (jetMulCore A B).d2],
        I.status = 0 ∨ I.status = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨mul_status01 _ _, add_status01 _ _, add_status01 _ _⟩
    exact ⟨⟨fun h => absurd h (not_invalid_of_status (st _ (by simp))), fun h => absurd hv h⟩,
      fun _ => st, fun h => ⟨hv.1.valid (hacc h).1, hv.2.valid (hacc h).2.1, (hacc h).2.2⟩,
      hsmall⟩
  · rw [ite_eq_right hv]
    have hnv : ¬(JetWellFormed A ∧ JetWellFormed B) := fun h =>
      hv (by simp [(jetOk_iff A).mpr h.1, (jetOk_iff B).mpr h.2])
    exact ⟨⟨fun _ => hnv, fun _ => invalidJet_invalid⟩, fun h => absurd h hnv,
      fun h => absurd h not_accepted_invalidJet,
      fun hA hB => absurd ⟨hA.valid.wellFormed, hB.valid.wellFormed⟩ hnv⟩

theorem jetConst_sound (c : Float) : JetConstSpec c (jetConst c) := by
  have hz : (point 0.0).status = 0 := by rw [point_zero]
  have lz : lo (point 0.0) = 0 ∧ hi (point 0.0) = 0 := by
    rw [point_zero]; exact ⟨zero_lit_value.2, zero_lit_value.2⟩
  unfold JetConstSpec jetConst
  by_cases hc : finite c = true
  · rw [ite_eq_left hc]
    have fc := (finite_iff c).mp hc
    have e : point c = ⟨0, c, c⟩ := by unfold point; rw [ite_eq_left hc]
    have ha : Accepted ⟨point c, point 0.0, point 0.0⟩ := ⟨by rw [e], hz, hz⟩
    refine ⟨⟨fun h => ?_, fun h => absurd fc h⟩, ⟨fun _ => fc, fun _ => ha⟩, fun _ => ?_⟩
    · have h1 := h.1
      rw [e] at h1
      exact absurd h1 (by simp)
    · obtain ⟨-, cc⟩ := point_sound ha.1
      refine ⟨by rw [e]; rfl, by rw [e]; rfl, lz.1, lz.2, lz.1, lz.2, fun a b => ?_⟩
      exact jetOn_const cc contains_zero contains_zero a b
  · rw [ite_eq_right hc]
    have fc : ¬Finite c.toBits := fun h => hc ((finite_iff c).mpr h)
    exact ⟨⟨fun _ => fc, fun _ => invalidJet_invalid⟩,
      ⟨fun h => absurd h not_accepted_invalidJet, fun h => absurd h fc⟩,
      fun h => absurd h not_accepted_invalidJet⟩

end Library.Numerics.Interval.Jets
