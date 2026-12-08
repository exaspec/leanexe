module

public import Library.Numerics.Poisson.Network.Proof
public import Library.Numerics.Poisson.Checker.Accept

@[expose] public section

/-!
Magnitude bounds of the network's jets, the acceptance of the checker under `ModerateNet`, and the
checker against `CheckSpecNet`.  `JetMag J bv b1 b2` bounds the three intervals of a jet.  The jet
family's distances from exact interval arithmetic bound the results of `jetMul` and `jetAdd`
(`jetMul_mag`, `jetAdd_mag`); `jetTanh` states no bound on its derivative intervals, so
`jetTanh_mag` follows its program, with `y` in `[-1, 1]` and `1 - y²` in `[0, 1]`, through the
polynomial family's bounds of `mul`, `add`, and `sub`.  An interval whose bounds hold and that
encloses a function on a cell is `Small` (`JetMag.small`), which the jet family's acceptance
clauses take.  `neuron_mag` composes these for one neuron, `netJet_mag` proves the bounds for the
loop of neurons, and `cellResidual_accepts` and `endGap_accepts` bound the words of a cell and
of an end by `residualCeilingNet` and `boundaryCeilingNet`.  `poissonNetCheck_sound` then proves
`CheckSpecNet`, its clauses of status 3 and of the words included.
-/

namespace Library.Numerics.Poisson.Network

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Interval.Cells (val size_word idx idx1 slope)
open LeanExe.Dialect
open Library.Numerics.Polynomial (poly Bounded point_bounded mul_bounded add_bounded
  sub_bounded hornerI encloses_point)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq)
open Library.Numerics.Poisson.Checker (Report cf finish finish_bounds finish_accepts
  candidateMagnitude hornerI_bounded neg_bounded zero_bounded)
open Library.Numerics.Poisson.Rectangle.Checker (Mesh maxLoop_accepts mesh_cover make_encloses
  cell_bounded slope_le mesh_range)

set_option exponentiation.threshold 4096

/-! ### Bounds of the interval operations with simple constants -/

theorem mulB {X R : Interval} {W B : ℝ} (hX : Bounded X W) (hR : Bounded R B)
    (h : W * B ≤ 2 ^ 890) : Bounded (mul X R) (W * B * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hX.2.2.2.1
  have hB : 0 ≤ B := (abs_nonneg _).trans hR.2.2.2.1
  have hp := mul_nonneg hW hB
  refine (mul_bounded hX hR (by rw [u_eq, η_eq]; nlinarith)).mono ?_
  rw [u_eq, η_eq]
  nlinarith

theorem addB {P Q : Interval} {A B : ℝ} (hP : Bounded P A) (hQ : Bounded Q B)
    (h : A + B ≤ 2 ^ 890) : Bounded (add P Q) ((A + B) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hP.2.2.2.1
  have hB : 0 ≤ B := (abs_nonneg _).trans hQ.2.2.2.1
  refine (add_bounded hP hQ (by rw [u_eq]; nlinarith)).mono ?_
  rw [u_eq]
  nlinarith

theorem subB {P Q : Interval} {A B : ℝ} (hP : Bounded P A) (hQ : Bounded Q B)
    (h : A + B ≤ 2 ^ 890) : Bounded (sub P Q) ((A + B) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hP.2.2.2.1
  have hB : 0 ≤ B := (abs_nonneg _).trans hQ.2.2.2.1
  refine (sub_bounded hP hQ (by rw [u_eq]; nlinarith)).mono ?_
  rw [u_eq]
  nlinarith

theorem bounded_nonneg {I : Interval} {B : ℝ} (h : Bounded I B) : 0 ≤ B :=
  (abs_nonneg _).trans h.2.2.2.1

theorem mag_le_of_bounded {I : Interval} {B : ℝ} (h : Bounded I B) : mag I ≤ B :=
  max_le h.2.2.2.1 h.2.2.2.2

theorem mag_nonneg (I : Interval) : 0 ≤ mag I := (abs_nonneg _).trans (le_max_left _ _)

/-- An accepted interval within `e` of exact ends `l` and `h` is bounded by `B ≥ |l| + e, |h| + e`. -/
theorem near_bounded {I : Interval} {l h e B : ℝ} (hn : Near I l h e) (hs : I.status = 0)
    (hl : |l| + e ≤ B) (hh : |h| + e ≤ B) : Bounded I B := by
  obtain ⟨fl, fh, dl, dh⟩ := hn
  refine ⟨hs, fl, fh, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (lo I) l
    unfold lo at this dl
    linarith
  · have := abs_sub_abs_le_abs_sub (hi I) h
    unfold hi at this dh
    linarith

/-! ### Magnitudes of jets -/

/-- Bounds of the three intervals of a jet. -/
def JetMag (J : Jet2) (bv b1 b2 : ℝ) : Prop :=
  Bounded J.val bv ∧ Bounded J.d1 b1 ∧ Bounded J.d2 b2

theorem JetMag.accepted {J : Jet2} {bv b1 b2 : ℝ} (h : JetMag J bv b1 b2) : Accepted J :=
  ⟨h.1.1, h.2.1.1, h.2.2.1⟩

theorem JetMag.mono {J : Jet2} {bv b1 b2 cv c1 c2 : ℝ} (h : JetMag J bv b1 b2) (hv : bv ≤ cv)
    (h1 : b1 ≤ c1) (h2 : b2 ≤ c2) : JetMag J cv c1 c2 :=
  ⟨h.1.mono hv, h.2.1.mono h1, h.2.2.mono h2⟩

/-- A jet with bounded intervals that encloses a function on a cell `[l, r]` with `l ≤ r` is
`Small` for any bound above its three bounds. -/
theorem JetMag.small {J : Jet2} {bv b1 b2 B l r : ℝ} {f : ℝ → ℝ} (h : JetMag J bv b1 b2)
    (hon : JetOn J l r f) (hlr : l ≤ r) (hv : bv ≤ B) (h1 : b1 ≤ B) (h2 : b2 ≤ B) :
    Small J B := by
  obtain ⟨f₁, f₂, hf⟩ := hon
  obtain ⟨-, -, cv, c1, c2⟩ := hf l ⟨le_rfl, hlr⟩
  have one : ∀ {I : Interval} {x C : ℝ}, Contains I x → Bounded I C → C ≤ B →
      Proper I ∧ mag I ≤ B := fun {I x C} hc hb hC =>
    ⟨⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1.trans hc.2.2.2.2⟩, (mag_le_of_bounded hb).trans hC⟩
  intro I hI
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl
  · exact one cv h.1 hv
  · exact one c1 h.2.1 h1
  · exact one c2 h.2.2 h2

theorem jetConst_mag {c : Float} (hc : Finite c.toBits) :
    JetMag (jetConst c) |value c.toBits| 0 0 := by
  unfold jetConst
  rw [ite_eq_left ((finite_iff c).mpr hc)]
  exact ⟨point_bounded hc, zero_bounded, zero_bounded⟩

theorem one_bounded : Bounded (point 1.0) 1 := by
  have := point_bounded one_value.1
  rwa [one_value.2, abs_one] at this

theorem idJet_mag {X : Interval} {L : ℝ} (hX : Bounded X L) : JetMag (idJet X) L 1 0 :=
  ⟨hX, one_bounded, zero_bounded⟩

theorem jetMul_mag {A B : Jet2} {av a1 a2 bv b1 b2 : ℝ} (hA : JetMag A av a1 a2)
    (hB : JetMag B bv b1 b2) (hacc : Accepted (jetMul A B)) :
    JetMag (jetMul A B) (av * bv * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073)
      ((a1 * bv + av * b1) * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 1071)
      ((a2 * bv + 2 * (a1 * b1) + av * b2) * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 1068) := by
  obtain ⟨-, -, -, nv, n1, n2⟩ := (jetMul_sound A B).2.2.1 hacc
  have mav := mag_le_of_bounded hA.1
  have ma1 := mag_le_of_bounded hA.2.1
  have ma2 := mag_le_of_bounded hA.2.2
  have mbv := mag_le_of_bounded hB.1
  have mb1 := mag_le_of_bounded hB.2.1
  have mb2 := mag_le_of_bounded hB.2.2
  have p : ∀ I J : Interval, ∀ x y : ℝ, mag I ≤ x → mag J ≤ y →
      |mulLo I J| ≤ x * y ∧ |mulHi I J| ≤ x * y ∧ mag I * mag J ≤ x * y := fun I J x y hx hy => by
    have m := mul_le_mul hx hy (mag_nonneg J) ((mag_nonneg I).trans hx)
    exact ⟨(abs_mulLo_le I J).trans m, (abs_mulHi_le I J).trans m, m⟩
  obtain ⟨vl, vh, vm⟩ := p A.val B.val av bv mav mbv
  obtain ⟨al, ah, am⟩ := p A.d1 B.val a1 bv ma1 mbv
  obtain ⟨bl, bh, bm⟩ := p A.val B.d1 av b1 mav mb1
  obtain ⟨cl, ch, cm⟩ := p A.d2 B.val a2 bv ma2 mbv
  obtain ⟨dl, dh, dm⟩ := p A.d1 B.d1 a1 b1 ma1 mb1
  obtain ⟨el, eh, em⟩ := p A.val B.d2 av b2 mav mb2
  have nn := mul_nonneg (bounded_nonneg hA.1) (bounded_nonneg hB.1)
  have n1' := add_nonneg (mul_nonneg (bounded_nonneg hA.2.1) (bounded_nonneg hB.1))
    (mul_nonneg (bounded_nonneg hA.1) (bounded_nonneg hB.2.1))
  have n2' := add_nonneg (add_nonneg (mul_nonneg (bounded_nonneg hA.2.2) (bounded_nonneg hB.1))
    (mul_nonneg zero_le_two (mul_nonneg (bounded_nonneg hA.2.1) (bounded_nonneg hB.2.1))))
    (mul_nonneg (bounded_nonneg hA.1) (bounded_nonneg hB.2.2))
  refine ⟨near_bounded nv hacc.1 (by nlinarith) (by nlinarith), near_bounded n1 hacc.2.1 ?_ ?_,
    near_bounded n2 hacc.2.2 ?_ ?_⟩
  · have := abs_add_le (mulLo A.d1 B.val) (mulLo A.val B.d1); nlinarith
  · have := abs_add_le (mulHi A.d1 B.val) (mulHi A.val B.d1); nlinarith
  · have t1 := abs_add_le (mulLo A.d2 B.val + 2 * mulLo A.d1 B.d1) (mulLo A.val B.d2)
    have t2 := abs_add_le (mulLo A.d2 B.val) (2 * mulLo A.d1 B.d1)
    have t3 : |2 * mulLo A.d1 B.d1| = 2 * |mulLo A.d1 B.d1| := by rw [abs_mul]; norm_num
    nlinarith
  · have t1 := abs_add_le (mulHi A.d2 B.val + 2 * mulHi A.d1 B.d1) (mulHi A.val B.d2)
    have t2 := abs_add_le (mulHi A.d2 B.val) (2 * mulHi A.d1 B.d1)
    have t3 : |2 * mulHi A.d1 B.d1| = 2 * |mulHi A.d1 B.d1| := by rw [abs_mul]; norm_num
    nlinarith

theorem jetAdd_mag {A B : Jet2} {av a1 a2 bv b1 b2 : ℝ} (hA : JetMag A av a1 a2)
    (hB : JetMag B bv b1 b2) (hacc : Accepted (jetAdd A B)) :
    JetMag (jetAdd A B) ((av + bv) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074)
      ((a1 + b1) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) ((a2 + b2) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) := by
  obtain ⟨-, -, -, hp⟩ := (jetAdd_sound A B).2.2.1 hacc
  have one : ∀ {I J R : Interval} {x y : ℝ}, Bounded I x → Bounded J y → R.status = 0 →
      Near R (lo I + lo J) (hi I + hi J) ((mag I + mag J) / 2 ^ 51 + 1 / 2 ^ 1074) →
      Bounded R ((x + y) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) := fun {I J R x y} hI hJ hs hn => by
    have mI := mag_le_of_bounded hI
    have mJ := mag_le_of_bounded hJ
    have lI : |lo I| ≤ x := (le_max_left _ _).trans mI
    have hI' : |hi I| ≤ x := (le_max_right _ _).trans mI
    have lJ : |lo J| ≤ y := (le_max_left _ _).trans mJ
    have hJ' : |hi J| ≤ y := (le_max_right _ _).trans mJ
    have s0 := add_nonneg (bounded_nonneg hI) (bounded_nonneg hJ)
    refine near_bounded hn hs ?_ ?_
    · have := abs_add_le (lo I) (lo J); nlinarith
    · have := abs_add_le (hi I) (hi J); nlinarith
  exact ⟨one hA.1 hB.1 hacc.1 (hp (A.val, B.val, (jetAdd A B).val) (by simp)),
    one hA.2.1 hB.2.1 hacc.2.1 (hp (A.d1, B.d1, (jetAdd A B).d1) (by simp)),
    one hA.2.2 hB.2.2 hacc.2.2 (hp (A.d2, B.d2, (jetAdd A B).d2) (by simp))⟩

/-- The bounds of `jetTanhOf` from bounds of `y` and `s` within 1. -/
theorem jetTanhOf_mag {Z : Jet2} {zv z1 z2 : ℝ} (hZ : JetMag Z zv z1 z2)
    (hz1 : z1 ≤ 2 ^ 100) (hz2 : z2 ≤ 2 ^ 100) {y s : Interval} (hy : Bounded y 1)
    (hs : Bounded s 1) :
    JetMag (jetTanhOf y s Z) 1 (z1 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073)
      ((z2 + 2 * z1 ^ 2) * (1 + 1 / 2 ^ 46) + 1 / 2 ^ 1068) := by
  have z10 := bounded_nonneg hZ.2.1
  have z20 := bounded_nonneg hZ.2.2
  have hz11 : z1 * z1 ≤ 2 ^ 200 := by nlinarith
  have d1 := mulB hs hZ.2.1 (by nlinarith)
  have yy := addB hy hy (by norm_num)
  have sq1 : Bounded (Library.Numerics.Interval.sq Z.d1)
      (z1 * z1 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) :=
    mulB (abs_bounded hZ.2.1) (abs_bounded hZ.2.1) (by nlinarith)
  have pp := mulB yy sq1 (by nlinarith)
  have qq := subB hZ.2.2 pp (by nlinarith)
  have dd := mulB hs qq (by nlinarith)
  unfold JetMag jetTanhOf
  dsimp only
  refine ⟨hy, d1.mono (by nlinarith), dd.mono ?_⟩
  nlinarith [mul_nonneg z10 z10]

/-- The bounds of the `tanh` jet from its program: `y` and `1 - y²` within 1, the first derivative
`(1 - y²) z'` within `z1 (1 + 2^-51) + 2^-1073`, and the second `(1 - y²)(z'' - 2 y z'²)` within
`(z2 + 2 z1²)(1 + 2^-46) + 2^-1068`, for an operand that encloses a function on a cell. -/
theorem jetTanh_mag {Z : Jet2} {zv z1 z2 l r : ℝ} {f : ℝ → ℝ} (hZ : JetMag Z zv z1 z2)
    (hon : JetOn Z l r f) (hlr : l ≤ r) (hz1 : z1 ≤ 2 ^ 100) (hz2 : z2 ≤ 2 ^ 100) :
    JetMag (jetTanh Z) 1 (z1 * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073)
      ((z2 + 2 * z1 ^ 2) * (1 + 1 / 2 ^ 46) + 1 / 2 ^ 1068) := by
  obtain ⟨f₁, f₂, hf⟩ := hon
  obtain ⟨-, -, cv, c1, c2⟩ := hf l ⟨le_rfl, hlr⟩
  have prop : ∀ {I : Interval} {x : ℝ}, Contains I x → Proper I :=
    fun {I x} hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1.trans hc.2.2.2.2⟩
  have hok : jetOk Z = true := (jetOk_iff Z).mpr (JetValid.wellFormed ⟨prop cv, prop c1, prop c2⟩)
  rw [jetTanh_eq_of Z hok]
  have cx : Contains Z.val (lo Z.val) := ⟨cv.1, cv.2.1, cv.2.2.1, le_rfl, (prop cv).2.2.2⟩
  have ta := tanhI_accepted cx
  have ct : Contains (tanhI Z.val) (Real.tanh (lo Z.val)) := (tanhI_sound ta).2 _ cx
  have ht := abs_le.mp (abs_tanh_le_one (lo Z.val))
  have hy : Bounded (tanhVal Z.val) 1 :=
    clamp_bounded ct neg_one_lit.1 one_value.1 (by rw [neg_one_lit.2]; exact ht.1)
      (by rw [one_value.2]; exact ht.2) (by rw [neg_one_lit.2]; norm_num)
      (by rw [one_value.2]; norm_num)
  have cy : Contains (tanhVal Z.val) (Real.tanh (lo Z.val)) :=
    encloses_tanhVal (fun _ => cx) hy.1
  have hsq : Bounded (Library.Numerics.Interval.sq (tanhVal Z.val)) (2 * (1 * 1) + 1) :=
    bmul (abs_bounded hy) (abs_bounded hy) (by norm_num)
  have hs0 := bsub one_bounded hsq (by norm_num)
  have cs0 : Contains (sub (point 1.0) (Library.Numerics.Interval.sq (tanhVal Z.val)))
      (1 - Real.tanh (lo Z.val) * Real.tanh (lo Z.val)) :=
    encloses_sub encloses_one (encloses_sq (fun _ => cy)) hs0.1
  have hs : Bounded (tanhSlope (tanhVal Z.val)) 1 :=
    clamp_bounded cs0 zero_lit_value.1 one_value.1
      (by rw [zero_lit_value.2]; linarith [tanh_sq_le_one (lo Z.val)])
      (by rw [one_value.2]; linarith [mul_self_nonneg (Real.tanh (lo Z.val))])
      (by rw [zero_lit_value.2]; norm_num) (by rw [one_value.2]; norm_num)
  exact jetTanhOf_mag hZ hz1 hz2 hy hs

/-! ### One neuron -/

/-- A bound on the magnitude of the first-derivative interval of a neuron's jet. -/
noncomputable def nD1 (c w : ℝ) : ℝ := |c| * (|w| + 1 / 2 ^ 1000) * (1 + 1 / 2 ^ 45) + 1 / 2 ^ 1000

theorem nVal_nonneg (c : ℝ) : 0 ≤ nVal c := by unfold nVal; positivity
theorem nD1_nonneg (c w : ℝ) : 0 ≤ nD1 c w := by unfold nD1; positivity
theorem nD2_nonneg (c w : ℝ) : 0 ≤ nD2 c w := by unfold nD2; positivity

/-- **One neuron.**  Under the magnitudes of `ModerateNet`, the jet of a neuron on a cell on which
`T`, bounded by `L ≤ 2^100`, encloses the identity is accepted, encloses the neuron, and has
intervals within `nVal`, `nD1`, and `nD2`. -/
theorem neuron_mag {c w b : Float} {T : Jet2} {L l r : ℝ} (fc : Finite c.toBits)
    (fw : Finite w.toBits) (fb : Finite b.toBits) (hc : |value c.toBits| ≤ 2 ^ 150)
    (hw : |value w.toBits| ≤ 2 ^ 90) (hb : |value b.toBits| ≤ 2 ^ 150) (hT : JetMag T L 1 0)
    (hon : JetOn T l r id) (hlr : l ≤ r) (hL : L ≤ 2 ^ 100) :
    JetMag (neuronJet c w b T) (nVal (value c.toBits)) (nD1 (value c.toBits) (value w.toBits))
      (nD2 (value c.toBits) (value w.toBits)) := by
  have L0 : 0 ≤ L := bounded_nonneg hT.1
  have c0 := abs_nonneg (value c.toBits)
  have w0 := abs_nonneg (value w.toBits)
  have b0 := abs_nonneg (value b.toBits)
  have hAw := jetConst_mag fw
  have onAw := jetConst_on hAw.accepted l r
  have sAw := hAw.small onAw hlr (B := 2 ^ 200) (by linarith) (by norm_num) (by norm_num)
  have sT := hT.small hon hlr (B := 2 ^ 200) (by linarith) (by norm_num) (by norm_num)
  have accM := (jetMul_sound _ _).2.2.2 sAw sT
  have magM := jetMul_mag hAw hT accM
  obtain ⟨-, -, onMf, -⟩ := (jetMul_sound _ _).2.2.1 accM
  have onM := onMf l r _ _ onAw hon
  have hwL : |value w.toBits| * L ≤ 2 ^ 190 := by nlinarith
  have hBc := jetConst_mag fb
  have onBc := jetConst_on hBc.accepted l r
  have sM := magM.small onM hlr (B := 2 ^ 888) (by nlinarith) (by nlinarith) (by norm_num)
  have sBc := hBc.small onBc hlr (B := 2 ^ 888) (by linarith) (by norm_num) (by norm_num)
  have accZ := (jetAdd_sound _ _).2.2.2 sM sBc
  have magZ := jetAdd_mag magM hBc accZ
  obtain ⟨-, -, onZf, -⟩ := (jetAdd_sound _ _).2.2.1 accZ
  have onZ := onZf l r _ _ onM onBc
  have magY := jetTanh_mag magZ onZ hlr (by nlinarith) (by norm_num)
  have accY := magY.accepted
  obtain ⟨-, onYf, -⟩ := (jetTanh_sound _).2.2.1 accY
  have onY := onYf l r _ onZ
  have hCc := jetConst_mag fc
  have onCc := jetConst_on hCc.accepted l r
  have sCc := hCc.small onCc hlr (B := 2 ^ 200) (by linarith) (by norm_num) (by norm_num)
  have hZ1 : (0 * L + |value w.toBits| * 1) * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 1071 + 0 ≤ 2 ^ 92 := by
    nlinarith
  have sY := magY.small onY hlr (B := 2 ^ 200) (by norm_num) (by nlinarith) (by nlinarith)
  have accN := (jetMul_sound _ _).2.2.2 sCc sY
  have magN := jetMul_mag hCc magY accN
  unfold neuronJet
  refine magN.mono ?_ ?_ ?_
  · unfold nVal; nlinarith
  · unfold nD1; nlinarith
  · unfold nD2; nlinarith

/-! ### The network -/

theorem rho_pow_le_three {k : ℕ} (hk : k ≤ 2 ^ 40) : (1 + 1 / 2 ^ 51 : ℝ) ^ k ≤ 3 := by
  have h1 : (1 + 1 / 2 ^ 51 : ℝ) ≤ Real.exp (1 / 2 ^ 51) := by
    have := Real.add_one_le_exp (1 / 2 ^ 51 : ℝ); linarith
  have h2 : (1 + 1 / 2 ^ 51 : ℝ) ^ k ≤ Real.exp (1 / 2 ^ 51) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul] at h2
  have hk' : (k : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hk
  have h3 : (k : ℝ) * (1 / 2 ^ 51) ≤ 1 := by nlinarith
  have h4 := Real.exp_le_exp.mpr h3
  have h5 := Real.exp_one_lt_d9
  linarith

theorem one_le_rho_pow (k : ℕ) : (1 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ k := one_le_pow₀ (by norm_num)

theorem sum_le_count {k : ℕ} {f : ℕ → ℝ} {T : ℝ} (h : ∀ j < k, f j ≤ T) :
    ∑ j ∈ Finset.range k, f j ≤ k * T := by
  have := Finset.sum_le_card_nsmul (Finset.range k) f T fun j hj => h j (Finset.mem_range.mp hj)
  simpa using this

/-- The bound of the value interval after `k` neurons. -/
noncomputable def partVal (c : Array Float) (d : Float) (k : ℕ) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ k * (|value d.toBits| + ∑ j ∈ Finset.range k, (nVal (cf c j) + 1 / 2 ^ 1074))

/-- The bound of the first-derivative interval after `k` neurons. -/
noncomputable def partD1 (c w : Array Float) (k : ℕ) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ k * ∑ j ∈ Finset.range k, (nD1 (cf c j) (cf w j) + 1 / 2 ^ 1074)

/-- The bound of the second-derivative interval after `k` neurons. -/
noncomputable def partD2 (c w : Array Float) (k : ℕ) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ k * ∑ j ∈ Finset.range k, (nD2 (cf c j) (cf w j) + 1 / 2 ^ 1074)

/-- After one outward sum with a term `N`, a bound `(1 + 2^-51)^k S` becomes
`(1 + 2^-51)^(k+1) (S + N + 2^-1074)`. -/
theorem part_step {P N S : ℝ} {k : ℕ} (hP : P ≤ (1 + 1 / 2 ^ 51) ^ k * S) (hN : 0 ≤ N) :
    (P + N) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 ≤
      (1 + 1 / 2 ^ 51) ^ (k + 1) * (S + (N + 1 / 2 ^ 1074)) := by
  have hk := one_le_rho_pow k
  rw [pow_succ (1 + 1 / 2 ^ 51 : ℝ) k]
  have e : (1 + 1 / 2 ^ 51 : ℝ) ^ k * (1 + 1 / 2 ^ 51) * (S + (N + 1 / 2 ^ 1074)) =
      (1 + 1 / 2 ^ 51) ^ k * S * (1 + 1 / 2 ^ 51) +
        (1 + 1 / 2 ^ 51) ^ k * ((1 + 1 / 2 ^ 51) * (N + 1 / 2 ^ 1074)) := by ring
  rw [e]
  have h1 : P * (1 + 1 / 2 ^ 51) ≤ (1 + 1 / 2 ^ 51) ^ k * S * (1 + 1 / 2 ^ 51) :=
    mul_le_mul_of_nonneg_right hP (by norm_num)
  have h2 : (1 + 1 / 2 ^ 51) * (N + 1 / 2 ^ 1074) ≤
      (1 + 1 / 2 ^ 51) ^ k * ((1 + 1 / 2 ^ 51) * (N + 1 / 2 ^ 1074)) :=
    le_mul_of_one_le_left (by positivity) hk
  nlinarith

theorem netJet_mag {a c w b x : Array Float} {d L g₀ g₁ tol : Float} {X : Interval} {l r : ℝ}
    (hc : c.size < 2 ^ 63) (hV : ValidNet a c w b x d L g₀ g₁ tol)
    (hm : ModerateNet a c w b d L g₀ g₁) (hX : Bounded X (value L.toBits))
    (hXc : ∀ t ∈ Icc l r, Contains X t) (hlr : l ≤ r) :
    JetMag (netJet c w b d X) (netValMag c d) (partD1 c w c.size) (netD2Mag c w) ∧
      JetOn (netJet c w b d X) l r (net c w b d) := by
  obtain ⟨-, -, -, -, -, fd, -, fc, fw, fb, sw, sb, -⟩ := hV
  obtain ⟨hL, hn, hd, hp, -⟩ := hm
  have hT := idJet_mag hX
  have onT := idJet_on hXc
  have d0 := abs_nonneg (value d.toBits)
  have tv : ∀ j < c.size, nVal (cf c j) + 1 / 2 ^ 1074 ≤ 2 ^ 152 := fun j hj => by
    have := (hp j hj).1; unfold nVal; nlinarith
  have t1 : ∀ j < c.size, nD1 (cf c j) (cf w j) + 1 / 2 ^ 1074 ≤ 2 ^ 242 := fun j hj => by
    obtain ⟨h1, h2, -⟩ := hp j hj
    have := abs_nonneg (cf c j); have := abs_nonneg (cf w j)
    unfold nD1; nlinarith
  have t2 : ∀ j < c.size, nD2 (cf c j) (cf w j) + 1 / 2 ^ 1074 ≤ 2 ^ 334 := fun j hj => by
    obtain ⟨h1, h2, -⟩ := hp j hj
    have a1 := abs_nonneg (cf c j); have a2 := abs_nonneg (cf w j)
    have : (|cf w j| + 1 / 2 ^ 1000) ^ 2 ≤ 2 ^ 182 := by nlinarith
    unfold nD2; nlinarith
  have caps : ∀ k ≤ c.size, partVal c d k ≤ 2 ^ 888 ∧ partD1 c w k ≤ 2 ^ 888 ∧
      partD2 c w k ≤ 2 ^ 888 := by
    intro k hk
    have r3 := rho_pow_le_three (hk.trans hn)
    have hk' : (k : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hk.trans hn
    have sv := sum_le_count (k := k) fun j hj => tv j (by omega)
    have s1 := sum_le_count (k := k) fun j hj => t1 j (by omega)
    have s2 := sum_le_count (k := k) fun j hj => t2 j (by omega)
    have r0 : (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ k := by positivity
    have sv0 : 0 ≤ ∑ j ∈ Finset.range k, (nVal (cf c j) + 1 / 2 ^ 1074) :=
      Finset.sum_nonneg fun j _ => by have := nVal_nonneg (cf c j); positivity
    have s10 : 0 ≤ ∑ j ∈ Finset.range k, (nD1 (cf c j) (cf w j) + 1 / 2 ^ 1074) :=
      Finset.sum_nonneg fun j _ => by have := nD1_nonneg (cf c j) (cf w j); positivity
    have s20 : 0 ≤ ∑ j ∈ Finset.range k, (nD2 (cf c j) (cf w j) + 1 / 2 ^ 1074) :=
      Finset.sum_nonneg fun j _ => by have := nD2_nonneg (cf c j) (cf w j); positivity
    unfold partVal partD1 partD2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have key := loop_induction (n := c.size.toUInt64) (init := jetConst d)
    (f := fun j acc => jetAdd acc (neuronJet c[j.toNat]! w[j.toNat]! b[j.toNat]! (idJet X)))
    (fun k V => JetMag V (partVal c d k) (partD1 c w k) (partD2 c w k) ∧
      JetOn V l r (partialNet c w b d k))
    ⟨(jetConst_mag fd).mono (by simp [partVal]) (by simp [partD1]) (by simp [partD2]),
      jetOn_congr (jetConst_on (jetConst_mag fd).accepted l r) fun t => by simp [partialNet]⟩
    (fun k V hk ih => by
      rw [size_word hc] at hk
      obtain ⟨magV, onV⟩ := ih
      rw [idx (by omega)]
      obtain ⟨hck, hwk, hbk⟩ := hp k hk
      rw [cf_of_lt hk] at hck
      rw [cf_of_lt (show k < w.size by omega)] at hwk
      rw [cf_of_lt (show k < b.size by omega)] at hbk
      have magN := neuron_mag (fc k hk) (fw k (by omega)) (fb k (by omega)) hck hwk hbk hT onT
        hlr hL
      have onN := neuron_on magN.accepted onT
      obtain ⟨cv, c1, c2⟩ := caps k (by omega)
      have nv := nVal_nonneg (value c[k]!.toBits)
      have n1 := nD1_nonneg (value c[k]!.toBits) (value w[k]!.toBits)
      have n2 := nD2_nonneg (value c[k]!.toBits) (value w[k]!.toBits)
      have tvk := tv k hk
      have t1k := t1 k hk
      have t2k := t2 k hk
      rw [cf_of_lt hk] at tvk
      rw [cf_of_lt hk, cf_of_lt (show k < w.size by omega)] at t1k t2k
      have sV := magV.small onV hlr (B := 2 ^ 888) cv c1 c2
      have sN := magN.small onN hlr (B := 2 ^ 888) (by linarith) (by linarith) (by linarith)
      have accS := (jetAdd_sound _ _).2.2.2 sV sN
      have magS := jetAdd_mag magV magN accS
      obtain ⟨-, -, onSf, -⟩ := (jetAdd_sound _ _).2.2.1 accS
      refine ⟨magS.mono ?_ ?_ ?_, jetOn_congr (onSf l r _ _ onV onN) fun t => ?_⟩
      · unfold partVal
        rw [Finset.sum_range_succ, cf_of_lt hk, ← add_assoc]
        exact part_step (le_of_eq rfl) nv
      · unfold partD1
        rw [Finset.sum_range_succ, cf_of_lt hk, cf_of_lt (show k < w.size by omega)]
        exact part_step (le_of_eq rfl) n1
      · unfold partD2
        rw [Finset.sum_range_succ, cf_of_lt hk, cf_of_lt (show k < w.size by omega)]
        exact part_step (le_of_eq rfl) n2
      · simp only [Pi.add_apply, partialNet, Finset.sum_range_succ, cf_of_lt hk,
          cf_of_lt (show k < w.size by omega), cf_of_lt (show k < b.size by omega)]
        ring)
  rw [size_word hc] at key
  exact key

/-! ### The words -/

theorem ceilings_bound {a c w b : Array Float} {d L g₀ g₁ : Float}
    (hm : ModerateNet a c w b d L g₀ g₁) :
    netValMag c d ≤ 2 ^ 200 ∧ netD2Mag c w ≤ 2 ^ 400 ∧
      residualCeilingNet a c w L ≤ 2 ^ 600 ∧ boundaryCeilingNet c d g₀ g₁ ≤ 2 ^ 850 := by
  obtain ⟨-, hn, hd, hp, hA, hg0, hg1⟩ := hm
  have r3 := rho_pow_le_three hn
  have hk' : (c.size : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have sv := sum_le_count (k := c.size) (f := fun j => nVal (cf c j) + 1 / 2 ^ 1074)
    (T := 2 ^ 152) fun j hj => by have := (hp j hj).1; unfold nVal; nlinarith
  have s2 := sum_le_count (k := c.size) (f := fun j => nD2 (cf c j) (cf w j) + 1 / 2 ^ 1074)
    (T := 2 ^ 334) fun j hj => by
      obtain ⟨h1, h2, -⟩ := hp j hj
      have a1 := abs_nonneg (cf c j); have a2 := abs_nonneg (cf w j)
      have : (|cf w j| + 1 / 2 ^ 1000) ^ 2 ≤ 2 ^ 182 := by nlinarith
      unfold nD2; nlinarith
  have r0 : (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ c.size := by positivity
  have sv0 : 0 ≤ ∑ j ∈ Finset.range c.size, (nVal (cf c j) + 1 / 2 ^ 1074) :=
    Finset.sum_nonneg fun j _ => by have := nVal_nonneg (cf c j); positivity
  have s20 : 0 ≤ ∑ j ∈ Finset.range c.size, (nD2 (cf c j) (cf w j) + 1 / 2 ^ 1074) :=
    Finset.sum_nonneg fun j _ => by have := nD2_nonneg (cf c j) (cf w j); positivity
  have hv : netValMag c d ≤ 2 ^ 200 := by unfold netValMag; nlinarith
  have h2 : netD2Mag c w ≤ 2 ^ 400 := by unfold netD2Mag; nlinarith
  have hmax : max |value g₀.toBits| |value g₁.toBits| ≤ 2 ^ 800 := max_le hg0 hg1
  refine ⟨hv, h2, ?_, ?_⟩
  · unfold residualCeilingNet; nlinarith
  · unfold boundaryCeilingNet; nlinarith

/-- **A cell under `ModerateNet`.**  On a cell bounded by `L` the residual's bound is a nonnegative
finite word at most `residualCeilingNet`. -/
theorem cellResidual_accepts {a c w b x : Array Float} {d L g₀ g₁ tol : Float} {X : Interval}
    {l r : ℝ} (ha : a.size < 2 ^ 63) (hc : c.size < 2 ^ 63) (hV : ValidNet a c w b x d L g₀ g₁ tol)
    (hm : ModerateNet a c w b d L g₀ g₁) (hX : Bounded X (value L.toBits))
    (hXc : ∀ t ∈ Icc l r, Contains X t) (hlr : l ≤ r) :
    (0.0 : Float) ≤ cellResidual a c w b d X ∧ Finite (cellResidual a c w b d X).toBits ∧
      value (cellResidual a c w b d X).toBits ≤ residualCeilingNet a c w L := by
  obtain ⟨magV, onV⟩ := netJet_mag hc hV hm hX hXc hlr
  obtain ⟨-, hD2, hR, -⟩ := ceilings_bound hm
  have fa := hV.2.2.2.2.2.2.1
  have hA := hornerI_bounded a X (by omega) hX fa (by linarith [hm.2.2.2.2.1])
  have hR' := subB (neg_bounded magV.2.2) hA (by linarith [hm.2.2.2.2.1])
  have he : Encloses (sub (neg (netJet c w b d X).d2) (hornerI a X))
      (-deriv (deriv (net c w b d)) l - (poly a).eval l) :=
    encloses_sub (encloses_neg fun _ => onV.deriv2_mem ⟨le_rfl, hlr⟩)
      (Library.Numerics.Polynomial.hornerI_encloses a X (by omega) fun _ => hXc l ⟨le_rfl, hlr⟩)
  obtain ⟨s0, fs, vs⟩ := slope_le hR' he
  unfold cellResidual
  dsimp only
  rw [ite_eq_left ((jetAccepted_iff _).mpr magV.accepted)]
  refine ⟨s0, fs, vs.trans (le_of_eq ?_)⟩
  unfold residualCeilingNet
  ring

/-- **An end under `ModerateNet`.**  At `t` with `|t| ≤ L` the boundary bound is a nonnegative
finite word at most `(1 + 2^-51)(netValMag + |g|) + 2^-1074`. -/
theorem endGap_accepts {a c w b x : Array Float} {d L g₀ g₁ tol t g : Float}
    (hc : c.size < 2 ^ 63) (hV : ValidNet a c w b x d L g₀ g₁ tol)
    (hm : ModerateNet a c w b d L g₀ g₁) (ft : Finite t.toBits)
    (htL : |value t.toBits| ≤ value L.toBits) (fg : Finite g.toBits)
    (hg : |value g.toBits| ≤ 2 ^ 800) :
    (0.0 : Float) ≤ endGap c w b d t g ∧ Finite (endGap c w b d t g).toBits ∧
      value (endGap c w b d t g).toBits ≤
        (netValMag c d + |value g.toBits|) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
  have hX : Bounded (point t) (value L.toBits) := (point_bounded ft).mono htL
  have hXc : ∀ s ∈ Icc (value t.toBits) (value t.toBits), Contains (point t) s := by
    intro s hs'
    rw [le_antisymm hs'.2 hs'.1]
    exact contains_point ft
  obtain ⟨magV, onV⟩ := netJet_mag hc hV hm hX hXc le_rfl
  obtain ⟨hv, -⟩ := ceilings_bound hm
  have hR := subB magV.1 (point_bounded fg) (by linarith)
  obtain ⟨f₁, f₂, hf⟩ := onV
  have cv := (hf _ ⟨le_rfl, le_rfl⟩).2.2.1
  obtain ⟨s0, fs, vs⟩ := slope_le hR (encloses_sub (fun _ => cv) (encloses_point g))
  unfold endGap
  dsimp only
  rw [ite_eq_left ((jetAccepted_iff _).mpr magV.accepted)]
  exact ⟨s0, fs, vs⟩

/-! ### The checker -/

/-- **The checker against its relation.**  For coefficient and parameter arrays and a mesh of fewer
than `2^63` elements, the report of `poissonNetCheck` meets `CheckSpecNet`. -/
theorem poissonNetCheck_sound {a c w b x : Array Float} {d L g₀ g₁ tol : Float}
    (ha : a.size < 2 ^ 63) (hc : c.size < 2 ^ 63) (hw : w.size < 2 ^ 63) (hb : b.size < 2 ^ 63)
    (hx : x.size < 2 ^ 63) :
    CheckSpecNet a c w b x d L g₀ g₁ tol (poissonNetCheck a c w b x d L g₀ g₁ tol) := by
  have hvi := netInputOk_iff (d := d) (L := L) (g₀ := g₀) (g₁ := g₁) (tol := tol) ha hc hw hb hx
  by_cases hin : netInputOk a c w b d x L g₀ g₁ tol = true
  · have hV := hvi.mp hin
    have hV' := hV
    obtain ⟨fL, pL, f0, f1', ft, -, -, -, -, -, sw, sb, mx⟩ := hV
    have hn : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
      have := mx.1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, size_word hx]; simp; omega),
        size_word hx]; rfl
    -- Under `ModerateNet`, the flags hold and the words lie within the ceilings.
    have hmod : ModerateNet a c w b d L g₀ g₁ →
        (residualBound a c w b d x).1 = true ∧ Finite (residualBound a c w b d x).2.toBits ∧
        value (residualBound a c w b d x).2.toBits ≤ residualCeilingNet a c w L ∧
        ((0.0 : Float) ≤ endGap c w b d 0.0 g₀ ∧ Finite (endGap c w b d 0.0 g₀).toBits ∧
          value (endGap c w b d 0.0 g₀).toBits ≤
            (netValMag c d + |value g₀.toBits|) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) ∧
        ((0.0 : Float) ≤ endGap c w b d L g₁ ∧ Finite (endGap c w b d L g₁).toBits ∧
          value (endGap c w b d L g₁).toBits ≤
            (netValMag c d + |value g₁.toBits|) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) := by
      intro hm
      have r0 : 0 ≤ residualCeilingNet a c w L := by
        have := Library.Numerics.Poisson.Checker.candidateMagnitude_nonneg a
          (zero_le_one.trans (le_max_left 1 (value L.toBits)))
        have : 0 ≤ netD2Mag c w := by
          unfold netD2Mag
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by
            have := nD2_nonneg (cf c j) (cf w j); positivity)
        unfold residualCeilingNet; positivity
      obtain ⟨f1, f2, f3⟩ := maxLoop_accepts (n := x.size.toUInt64 - 1) (p := (true, 0.0))
        (ok := fun i => decide ((0.0 : Float) ≤
          cellResidual a c w b d (make x[i.toNat]! x[(i + 1).toNat]!)))
        (w := fun i => cellResidual a c w b d (make x[i.toNat]! x[(i + 1).toNat]!))
        (M := residualCeilingNet a c w L)
        (fun k hk => by
          rw [hn] at hk
          rw [idx (by omega), idx1 (by omega)]
          have hb := cell_bounded mx (i := k) (by omega)
          obtain ⟨o, f, v⟩ := cellResidual_accepts (l := val x k) (r := val x (k + 1)) ha hc hV'
            hm hb (fun s hs => make_encloses hs.1 hs.2 hb.1) (mx.2.2.1 k (by omega))
          exact ⟨decide_eq_true o, f, v⟩)
        rfl zero_lit_value.1 (by rw [zero_lit_value.2]; exact r0)
      refine ⟨f1, f2, f3, endGap_accepts hc hV' hm zero_lit_value.1
        (by rw [zero_lit_value.2, abs_zero]; exact pL.le) f0 hm.2.2.2.2.2.1,
        endGap_accepts hc hV' hm fL (by rw [abs_of_pos pL]) f1' hm.2.2.2.2.2.2⟩
    unfold poissonNetCheck
    rw [ite_eq_left hin]
    dsimp only
    by_cases hok : ((residualBound a c w b d x).1 && decide ((0.0 : Float) ≤ endGap c w b d 0.0 g₀) &&
        decide ((0.0 : Float) ≤ endGap c w b d L g₁)) = true
    · rw [ite_eq_left hok]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨he, h0⟩, h1⟩ := hok
      obtain ⟨fe, e0, hres⟩ := residualBound_sound (by omega) hc sw sb hx mx he
      obtain ⟨fd0, d00, hd0⟩ := endGap_sound hc sw sb zero_lit_value.1 h0
      obtain ⟨fd1, d10, hd1⟩ := endGap_sound hc sw sb fL h1
      rw [zero_lit_value.2] at hd0
      obtain ⟨fdm, vdm⟩ := fmax_value fd0 fd1
      have hδ0 : 0 ≤ value (fmax (endGap c w b d 0.0 g₀) (endGap c w b d L g₁)).toBits := by
        rw [vdm]; exact le_max_of_le_left d00
      have hb0 : |net c w b d 0 - value g₀.toBits| ≤
          value (fmax (endGap c w b d 0.0 g₀) (endGap c w b d L g₁)).toBits := by
        rw [vdm]; exact hd0.trans (le_max_left _ _)
      have hb1 : |net c w b d (value L.toBits) - value g₁.toBits| ≤
          value (fmax (endGap c w b d 0.0 g₀) (endGap c w b d L g₁)).toBits := by
        rw [vdm]; exact hd1.trans (le_max_right _ _)
      have stab : ∀ B : Float, value (fmax (endGap c w b d 0.0 g₀) (endGap c w b d L g₁)).toBits +
          value L.toBits ^ 2 / 8 * value (residualBound a c w b d x).2.toBits ≤ value B.toBits →
          ∀ u, Solves (value L.toBits) (poly a).eval (value g₀.toBits) (value g₁.toBits) u →
            ∀ t ∈ Icc 0 (value L.toBits), |net c w b d t - u t| ≤ value B.toBits :=
        fun B hB u hu t ht => (poisson_stability hu (net_regular _ c w b d)
          (fun s hs => hres s (Ioo_subset_Icc_self hs)) hb0 hb1 t ht).trans hB
      have hwords : ModerateNet a c w b d L g₀ g₁ →
          value (residualBound a c w b d x).2.toBits ≤ residualCeilingNet a c w L ∧
          value (fmax (endGap c w b d 0.0 g₀) (endGap c w b d L g₁)).toBits ≤
            boundaryCeilingNet c d g₀ g₁ := fun hm => by
        obtain ⟨-, -, e3, ⟨-, -, v0⟩, ⟨-, -, v1⟩⟩ := hmod hm
        have m0 := le_max_left |value g₀.toBits| |value g₁.toBits|
        have m1 := le_max_right |value g₀.toBits| |value g₁.toBits|
        refine ⟨e3, ?_⟩
        rw [vdm]
        unfold boundaryCeilingNet
        exact max_le (v0.trans (by nlinarith)) (v1.trans (by nlinarith))
      have hu := solution_solves (poly a) pL.ne' (value g₀.toBits) (value g₁.toBits)
      have huniq := fun u' (hu' : Solves (value L.toBits) (poly a).eval (value g₀.toBits)
        (value g₁.toBits) u') => poisson_unique hu hu'
      unfold finish
      dsimp only
      split_ifs with hfin hle
      · obtain ⟨fb, lo, hi⟩ := finish_bounds pL.le e0 hδ0 hfin
        exact ⟨Or.inl rfl, ⟨fun h => absurd (show (0 : UInt64) = 1 from h) (by decide),
          fun h => absurd hV' h⟩,
          fun _ => ⟨fb, fe, fdm, hres, hb0, hb1, lo, hi, _, hu, huniq, stab _ lo _ hu⟩,
          fun _ => (le_iff_value fb ft).mp hle,
          fun h => absurd (show (0 : UInt64) = 2 from h) (by decide), fun _ _ => Or.inl rfl,
          fun _ hm => hwords hm⟩
      · obtain ⟨fb, lo, hi⟩ := finish_bounds pL.le e0 hδ0 hfin
        exact ⟨Or.inr (Or.inr (Or.inl rfl)),
          ⟨fun h => absurd (show (2 : UInt64) = 1 from h) (by decide), fun h => absurd hV' h⟩,
          fun _ => ⟨fb, fe, fdm, hres, hb0, hb1, lo, hi, _, hu, huniq, stab _ lo _ hu⟩,
          fun h => absurd (show (2 : UInt64) = 0 from h) (by decide),
          fun _ => lt_of_not_ge fun h => hle ((le_iff_value fb ft).mpr h), fun _ _ => Or.inr rfl,
          fun _ hm => hwords hm⟩
      · have hno : ¬ModerateNet a c w b d L g₀ g₁ := fun hm => by
          apply hfin
          obtain ⟨he3, hd3⟩ := hwords hm
          obtain ⟨-, -, hR, hB⟩ := ceilings_bound hm
          exact finish_accepts fL pL hm.1 fe e0 (he3.trans hR) fdm hδ0 (hd3.trans hB)
        exact ⟨Or.inr (Or.inr (Or.inr rfl)),
          ⟨fun h => absurd h (by decide), fun h => absurd hV' h⟩,
          fun h => by rcases h with h | h <;> exact absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ hm => absurd hm hno, fun _ hm => absurd hm hno⟩
    · rw [ite_eq_right hok]
      have hno : ¬ModerateNet a c w b d L g₀ g₁ := fun hm => by
        apply hok
        obtain ⟨f1, -, -, ⟨o0, -, -⟩, ⟨o1, -, -⟩⟩ := hmod hm
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨f1, o0⟩, o1⟩
      exact ⟨Or.inr (Or.inr (Or.inr rfl)),
        ⟨fun h => absurd h (by decide), fun h => absurd hV' h⟩,
        fun h => by rcases h with h | h <;> exact absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ hm => absurd hm hno, fun _ hm => absurd hm hno⟩
  · unfold poissonNetCheck
    rw [ite_eq_right hin]
    have hnv : ¬ValidNet a c w b x d L g₀ g₁ tol := fun h => hin (hvi.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h hnv,
      fun h => absurd h hnv⟩

/-- **Acceptance.**  Valid input with `ModerateNet` gets status 0 or 2: the checker computes a bound,
and status 3 arises only outside those magnitudes. -/
theorem poissonNetCheck_accepts {a c w b x : Array Float} {d L g₀ g₁ tol : Float}
    (ha : a.size < 2 ^ 63) (hc : c.size < 2 ^ 63) (hw : w.size < 2 ^ 63) (hb : b.size < 2 ^ 63)
    (hx : x.size < 2 ^ 63) (hV : ValidNet a c w b x d L g₀ g₁ tol)
    (hm : ModerateNet a c w b d L g₀ g₁) :
    (poissonNetCheck a c w b x d L g₀ g₁ tol).status = 0 ∨
      (poissonNetCheck a c w b x d L g₀ g₁ tol).status = 2 :=
  (poissonNetCheck_sound ha hc hw hb hx).2.2.2.2.2.1 hV hm

/-- **The words under `ModerateNet`.**  For valid input with `ModerateNet`, the residual word is at
most `residualCeilingNet` and the boundary word at most `boundaryCeilingNet`. -/
theorem poissonNetCheck_words {a c w b x : Array Float} {d L g₀ g₁ tol : Float}
    (ha : a.size < 2 ^ 63) (hc : c.size < 2 ^ 63) (hw : w.size < 2 ^ 63) (hb : b.size < 2 ^ 63)
    (hx : x.size < 2 ^ 63) (hV : ValidNet a c w b x d L g₀ g₁ tol)
    (hm : ModerateNet a c w b d L g₀ g₁) :
    value (poissonNetCheck a c w b x d L g₀ g₁ tol).residual.toBits ≤ residualCeilingNet a c w L ∧
      value (poissonNetCheck a c w b x d L g₀ g₁ tol).boundary.toBits ≤
        boundaryCeilingNet c d g₀ g₁ :=
  (poissonNetCheck_sound ha hc hw hb hx).2.2.2.2.2.2 hV hm

end Library.Numerics.Poisson.Network
