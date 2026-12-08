module

public import Library.Numerics.Interval.Jets.LayerSpec
public import Library.Numerics.Interval.Jets.TanhProof
public import Library.Numerics.Interval.Jets.AffineProof

@[expose] public section

/-!
The tanh of a vector of jets and the jet layer against their relations.  Coordinate `k` of the
input is the jet `coordJet … k`; `jetTanh_sound` gives the relation of its tanh, and `jetOn_coord`
and `jetBox_of_coords` convert between the boxes and the coordinates.  An accepted interval of the
tanh jet contains a point, so its ends are finite (`jetTanhOf_finite`).  For the layer,
`jetAffine_sound` gives the boxes of `W z + b`, the soundness theorems of the interval affine maps
give their ends in order (`jetAffine_ordered`), and their distances bound the boxes' magnitudes for
the acceptance of tanh.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Coordinates -/

theorem jetAt_eq {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {k : ℕ} (hk : k < 2 ^ 64) :
    jetAt vlo vhi d1lo d1hi d2lo d2hi (UInt64.ofNat k) = coordJet vlo vhi d1lo d1hi d2lo d2hi k := by
  unfold jetAt coordJet
  rw [ofNat_toNat hk]

theorem jetAccepted_iff (J : Jet2) : jetAccepted J = true ↔ Accepted J := by
  unfold jetAccepted Accepted
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem interval_eta {I : Interval} (h : I.status = 0) : I = ⟨0, I.lo, I.hi⟩ := by
  cases I; simp_all

/-- `collectJets` accepts exactly when the first `n` jets are accepted, and then returns their
ends; otherwise status 1. -/
theorem collectJets_spec (R : Array Jet2) (n : UInt64) :
    ((collectJets R n).status = 0 ↔ ∀ k < n.toNat, Accepted R[k]!) ∧
      ((collectJets R n).status = 0 ∨ (collectJets R n).status = 1) ∧
      ((collectJets R n).status = 0 →
        (∀ xs ∈ [(collectJets R n).vlo, (collectJets R n).vhi, (collectJets R n).d1lo,
          (collectJets R n).d1hi, (collectJets R n).d2lo, (collectJets R n).d2hi],
          xs.size = n.toNat) ∧
        ∀ k < n.toNat, (collectJets R n).vlo[k]! = R[k]!.val.lo ∧
          (collectJets R n).vhi[k]! = R[k]!.val.hi ∧ (collectJets R n).d1lo[k]! = R[k]!.d1.lo ∧
          (collectJets R n).d1hi[k]! = R[k]!.d1.hi ∧ (collectJets R n).d2lo[k]! = R[k]!.d2.lo ∧
          (collectJets R n).d2hi[k]! = R[k]!.d2.hi) := by
  have hloop : (LeanExe.loop n true fun k ok => ok && jetAccepted R[k.toNat]!) = true ↔
      ∀ k < n.toNat, Accepted R[k]! := by
    rw [LeanExe.Dialect.loop_and_iff]
    refine forall₂_congr fun k hk => ?_
    rw [ofNat_toNat (hk.trans n.toNat_lt), jetAccepted_iff]
  unfold collectJets
  by_cases h : (LeanExe.loop n true fun k ok => ok && jetAccepted R[k.toNat]!) = true
  · rw [ite_eq_left h]
    refine ⟨⟨fun _ => hloop.mp h, fun _ => rfl⟩, Or.inl rfl, fun _ => ⟨?_, fun k hk => ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        LeanExe.Dialect.build_size, and_self]
    · simp only [LeanExe.Dialect.build_get hk, ofNat_toNat (hk.trans n.toNat_lt), and_self]
  · rw [ite_eq_right h]
    exact ⟨⟨fun h0 => absurd h0 (by decide), fun H => absurd (hloop.mpr H) h⟩, Or.inr rfl,
      fun h0 => absurd h0 (by decide)⟩

theorem validJetVec_iff {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {n : UInt64}
    (h1 : vlo.size < 2 ^ 64) (h2 : vhi.size < 2 ^ 64) (h3 : d1lo.size < 2 ^ 64)
    (h4 : d1hi.size < 2 ^ 64) (h5 : d2lo.size < 2 ^ 64) (h6 : d2hi.size < 2 ^ 64) :
    validJetVec vlo vhi d1lo d1hi d2lo d2hi n = true ↔
      ValidJetVec vlo vhi d1lo d1hi d2lo d2hi n.toNat := by
  unfold validJetVec ValidJetVec BoxOk
  rw [Bool.and_eq_true, Bool.and_eq_true, validBox_iff h1 h2, validBox_iff h3 h4,
    validBox_iff h5 h6, and_assoc]

/-! ### The tanh of one coordinate -/

/-- The ends of an accepted tanh jet of a valid operand are finite. -/
theorem jetTanhOf_finite {y s : Interval} {Z : Jet2} {t : ℝ} (hV : JetValid Z)
    (hy : Encloses y t) (hs : Encloses s (1 - t * t)) (h : Accepted (jetTanhOf y s Z)) :
    ∀ I ∈ [(jetTanhOf y s Z).val, (jetTanhOf y s Z).d1, (jetTanhOf y s Z).d2],
      Finite I.lo.toBits ∧ Finite I.hi.toBits := by
  obtain ⟨s0, s1, s2⟩ := h
  obtain ⟨⟨a0, fa0, fa1, oa⟩, ⟨b0, fb0, fb1, ob⟩, ⟨c0, fc0, fc1, oc⟩⟩ := hV
  have cx1 : Contains Z.d1 (lo Z.d1) := ⟨b0, fb0, fb1, le_rfl, ob⟩
  have cx2 : Contains Z.d2 (lo Z.d2) := ⟨c0, fc0, fc1, le_rfl, oc⟩
  have e0 : Contains (jetTanhOf y s Z).val t := hy s0
  have e1 : Contains (jetTanhOf y s Z).d1 ((1 - t * t) * lo Z.d1) :=
    encloses_mul hs (fun _ => cx1) s1
  have e2 : Contains (jetTanhOf y s Z).d2
      ((1 - t * t) * (lo Z.d2 - (t + t) * (lo Z.d1 * lo Z.d1))) :=
    encloses_mul hs (encloses_sub (fun _ => cx2)
      (encloses_mul (encloses_add hy hy) (encloses_sq (fun _ => cx1)))) s2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨e0.2.1, e0.2.2.1⟩, ⟨e1.2.1, e1.2.2.1⟩, ⟨e2.2.1, e2.2.2.1⟩⟩

theorem jetTanh_finite {Z : Jet2} (hV : JetValid Z) (h : Accepted (jetTanh Z)) :
    ∀ I ∈ [(jetTanh Z).val, (jetTanh Z).d1, (jetTanh Z).d2],
      Finite I.lo.toBits ∧ Finite I.hi.toBits := by
  have hok : jetOk Z = true := (jetOk_iff Z).mpr hV.wellFormed
  rw [jetTanh_eq_of Z hok] at h ⊢
  obtain ⟨sv, fvl, fvh, hord⟩ := hV.1
  have cx : Contains Z.val (lo Z.val) := ⟨sv, fvl, fvh, le_rfl, hord⟩
  exact jetTanhOf_finite hV (encloses_tanhVal (fun _ => cx))
    (encloses_tanhSlope (encloses_tanhVal (fun _ => cx)) (abs_tanh_le_one _)) h

/-! ### The vector -/

theorem jetTanhVec_eq {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {n : UInt64}
    (hv : validJetVec vlo vhi d1lo d1hi d2lo d2hi n = true) :
    jetTanhVec vlo vhi d1lo d1hi d2lo d2hi n =
      collectJets (LeanExe.build n fun k => jetTanh (jetAt vlo vhi d1lo d1hi d2lo d2hi k)) n := by
  unfold jetTanhVec; rw [ite_eq_left hv]

theorem coordJet_valid {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {n : ℕ}
    (hV : ValidJetVec vlo vhi d1lo d1hi d2lo d2hi n) {k : ℕ} (hk : k < n) :
    JetValid (coordJet vlo vhi d1lo d1hi d2lo d2hi k) := by
  obtain ⟨⟨-, -, h1⟩, ⟨-, -, h2⟩, ⟨-, -, h3⟩⟩ := hV
  obtain ⟨a1, a2, a3⟩ := h1 k hk
  obtain ⟨b1, b2, b3⟩ := h2 k hk
  obtain ⟨c1, c2, c3⟩ := h3 k hk
  exact ⟨⟨rfl, a1, a2, a3⟩, ⟨rfl, b1, b2, b3⟩, ⟨rfl, c1, c2, c3⟩⟩

/-- **The tanh of a vector of jets.**  `jetTanhVec` meets `JetTanhVecSpec` on arrays of fewer than
`2^64` elements. -/
theorem jetTanhVec_sound {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {n : UInt64}
    (h1 : vlo.size < 2 ^ 64) (h2 : vhi.size < 2 ^ 64) (h3 : d1lo.size < 2 ^ 64)
    (h4 : d1hi.size < 2 ^ 64) (h5 : d2lo.size < 2 ^ 64) (h6 : d2hi.size < 2 ^ 64) :
    JetTanhVecSpec vlo vhi d1lo d1hi d2lo d2hi n.toNat (jetTanhVec vlo vhi d1lo d1hi d2lo d2hi n) := by
  have hvi := validJetVec_iff (n := n) h1 h2 h3 h4 h5 h6
  by_cases hv : validJetVec vlo vhi d1lo d1hi d2lo d2hi n = true
  · have hV := hvi.mp hv
    rw [jetTanhVec_eq hv]
    set R := LeanExe.build n fun k => jetTanh (jetAt vlo vhi d1lo d1hi d2lo d2hi k) with hR
    have hRk : ∀ k < n.toNat, R[k]! = jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k) :=
      fun k hk => by
        rw [hR, LeanExe.Dialect.build_get hk, jetAt_eq (hk.trans n.toNat_lt)]
    obtain ⟨hacc, h01, hshape⟩ := collectJets_spec R n
    refine ⟨?_, ⟨fun h => ?_, fun h => absurd hV h⟩, fun h0 => ?_, fun _ hsmall => ?_⟩
    · rcases h01 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h01 with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
    · have hall := hacc.mp h0
      obtain ⟨hsz, hget⟩ := hshape h0
      set r := collectJets R n
      -- the facts of each coordinate
      have fact : ∀ k (hk : k < n.toNat),
          Accepted (jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k)) ∧
          JetValid (coordJet vlo vhi d1lo d1hi d2lo d2hi k) ∧
          (∀ a c z, JetOn (coordJet vlo vhi d1lo d1hi d2lo d2hi k) a c z →
            JetOn (jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k)) a c fun t => Real.tanh (z t)) ∧
          -1 ≤ lo (jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k)).val ∧
          hi (jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k)).val ≤ 1 := fun k hk => by
        have ha : Accepted (jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k)) := by
          rw [← hRk k hk]; exact hall k hk
        obtain ⟨-, -, hs, -⟩ := jetTanh_sound (coordJet vlo vhi d1lo d1hi d2lo d2hi k)
        obtain ⟨hz, hon, r1, r2⟩ := hs ha
        exact ⟨ha, hz, hon, r1, r2⟩
      -- the coordinates of the output are the tanh jets
      have hout : ∀ k (hk : k < n.toNat),
          coordJet r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi k =
            jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k) := fun k hk => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hget k hk
        obtain ⟨⟨s0, s1, s2⟩, -⟩ := fact k hk
        rw [hRk k hk] at g1 g2 g3 g4 g5 g6
        generalize jetTanh (coordJet vlo vhi d1lo d1hi d2lo d2hi k) = J at g1 g2 g3 g4 g5 g6 s0 s1 s2 ⊢
        unfold coordJet
        rw [g1, g2, g3, g4, g5, g6]
        cases J with
        | mk v d e =>
          simp only at s0 s1 s2 ⊢
          congr 1
          · exact (interval_eta s0).symm
          · exact (interval_eta s1).symm
          · exact (interval_eta s2).symm
      refine ⟨hV, ⟨fun xs hxs => ⟨hsz xs hxs, fun k hk => ?_⟩, fun k hk => ?_⟩, fun a c z hz => ?_⟩
      · obtain ⟨ha, hz, -, -, -⟩ := fact k hk
        have hf := jetTanh_finite hz ha
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hget k hk
        rw [hRk k hk] at g1 g2 g3 g4 g5 g6
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
        rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [g1]; exact hf.1.1
        · rw [g2]; exact hf.1.2
        · rw [g3]; exact hf.2.1.1
        · rw [g4]; exact hf.2.1.2
        · rw [g5]; exact hf.2.2.1
        · rw [g6]; exact hf.2.2.2
      · obtain ⟨-, -, -, r1, r2⟩ := fact k hk
        obtain ⟨g1, g2, -⟩ := hget k hk
        rw [hRk k hk] at g1 g2
        rw [g1, g2]
        exact ⟨r1, r2⟩
      · have hfin : ∀ i : Fin n.toNat, ∀ xs ∈ [vlo, vhi, d1lo, d1hi, d2lo, d2hi],
            Finite xs[i.val]!.toBits := fun i xs hxs => by
          obtain ⟨⟨-, -, a⟩, ⟨-, -, b⟩, ⟨-, -, c⟩⟩ := hV
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
          rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
          · exact (a i i.isLt).1
          · exact (a i i.isLt).2.1
          · exact (b i i.isLt).1
          · exact (b i i.isLt).2.1
          · exact (c i i.isLt).1
          · exact (c i i.isLt).2.1
        refine jetBox_of_coords (z := fun i t => Real.tanh (z t i)) fun i => ?_
        rw [hout i i.isLt]
        exact (fact i i.isLt).2.2.1 a c _ (jetOn_coord hz i (hfin i))
    · refine hacc.mpr fun k hk => ?_
      rw [hRk k hk]
      refine (jetTanh_sound _).2.2.2 ?_
      obtain ⟨pv, pd, pe⟩ := coordJet_valid hV hk
      have b : ∀ xs ∈ [vlo, vhi, d1lo, d1hi, d2lo, d2hi], |value xs[k]!.toBits| ≤ 2 ^ 200 :=
        fun xs hxs => hsmall xs hxs k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at b
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
      simp only [Small, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨pv, max_le b1 b2⟩, ⟨pd, max_le b3 b4⟩, ⟨pe, max_le b5 b6⟩⟩
  · rw [show jetTanhVec vlo vhi d1lo d1hi d2lo d2hi n = ⟨3, #[], #[], #[], #[], #[], #[]⟩ by
      unfold jetTanhVec; rw [ite_eq_right hv]]
    have hnv : ¬ValidJetVec vlo vhi d1lo d1hi d2lo d2hi n.toNat := fun h => hv (hvi.mpr h)
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hnv, fun _ => rfl⟩, fun h => absurd h (by decide),
      fun h => absurd h hnv⟩

/-! ### The layer -/

/-- The boxes of an accepted `jetAffine` have their ends in order. -/
theorem jetAffine_ordered {W b vlo vhi d1lo d1hi d2lo d2hi : Array Float} {m n : UInt64}
    (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64) (h1 : vlo.size < 2 ^ 64)
    (h2 : vhi.size < 2 ^ 64) (h3 : d1lo.size < 2 ^ 64) (h4 : d1hi.size < 2 ^ 64)
    (h5 : d2lo.size < 2 ^ 64) (h6 : d2hi.size < 2 ^ 64)
    (h : (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).status = 0) :
    ∀ k < m.toNat,
      value (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vlo[k]!.toBits ≤
          value (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vhi[k]!.toBits ∧
        value (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1lo[k]!.toBits ≤
          value (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1hi[k]!.toBits ∧
        value (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2lo[k]!.toBits ≤
          value (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2hi[k]!.toBits := by
  unfold jetAffine at h ⊢
  dsimp only at h ⊢
  by_cases h0 : ((intervalAffine W b vlo vhi m n).status == 0 &&
      (intervalMatVec W d1lo d1hi m n).status == 0 &&
      (intervalMatVec W d2lo d2hi m n).status == 0) = true
  · rw [ite_eq_left h0]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨hv0, hd0⟩, he0⟩ := h0
    obtain ⟨hVa, -, -, -, vbox⟩ := intervalAffine_sound hW hb h1 h2 hv0
    obtain ⟨hVd, -, -, -, dbox⟩ := intervalMatVec_sound hW h3 h4 hd0
    obtain ⟨hVe, -, -, -, ebox⟩ := intervalMatVec_sound hW h5 h6 he0
    have bv := vbox _ (vec_le_box hVa.1)
    have bd := dbox _ (vec_le_box hVd)
    have be := ebox _ (vec_le_box hVe)
    intro k hk
    exact ⟨(bv.1 ⟨k, hk⟩).trans (bv.2 ⟨k, hk⟩), (bd.1 ⟨k, hk⟩).trans (bd.2 ⟨k, hk⟩),
      (be.1 ⟨k, hk⟩).trans (be.2 ⟨k, hk⟩)⟩
  · rw [ite_eq_right h0] at h
    split at h <;> exact absurd h (by decide)

theorem abs_affLower_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (l u : Fin n → ℝ) (i : Fin m) : |affLower M c l u i| ≤ magnitude (M i) l u + |c i| := by
  rw [affLower_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  unfold lowerEnd magnitude
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => term_abs_le _ _ _ _)

theorem abs_affUpper_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ)
    (l u : Fin n → ℝ) (i : Fin m) : |affUpper M c l u i| ≤ magnitude (M i) l u + |c i| := by
  rw [affUpper_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  unfold upperEnd magnitude
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => term_abs_le' _ _ _ _)

/-- An end within `(n + 1) (S / 2^49 + 2^-1071)` of an exact end of magnitude at most `S ≤ 2^199`,
for `n < 2^32`, is at most `2^200` in magnitude. -/
theorem end_small {v e S : ℝ} {n : ℕ} (hn : n < 2 ^ 32) (hS : S ≤ 2 ^ 199) (he : |e| ≤ S)
    (h : |v - e| ≤ (n + 1) * (S / 2 ^ 49 + 1 / 2 ^ 1071)) : |v| ≤ 2 ^ 200 := by
  have hn' : (n : ℝ) + 1 ≤ 2 ^ 32 := by exact_mod_cast (show n + 1 ≤ 2 ^ 32 by omega)
  have hS0 : 0 ≤ S := (abs_nonneg e).trans he
  have h1 : S / 2 ^ 49 + 1 / 2 ^ 1071 ≤ 2 ^ 150 + 1 := by
    have : S / 2 ^ 49 ≤ 2 ^ 199 / 2 ^ 49 := div_le_div_of_nonneg_right hS (by norm_num)
    have e1 : (2 : ℝ) ^ 199 / 2 ^ 49 = 2 ^ 150 := by norm_num
    have e2 : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
    linarith
  have h2 : ((n : ℝ) + 1) * (S / 2 ^ 49 + 1 / 2 ^ 1071) ≤ 2 ^ 32 * (2 ^ 150 + 1) :=
    mul_le_mul hn' h1 (by positivity) (by norm_num)
  have := abs_sub_abs_le_abs_sub v e
  have e3 : (2 : ℝ) ^ 199 + 2 ^ 32 * (2 ^ 150 + 1) ≤ 2 ^ 200 := by norm_num
  linarith

theorem jetLayer_eq (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : UInt64) :
    jetLayer W b vlo vhi d1lo d1hi d2lo d2hi m n =
      if (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).status == 0 then
        if (jetTanhVec (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vlo
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vhi
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1lo
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1hi
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2lo
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2hi m).status == 0 then
          jetTanhVec (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vlo
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).vhi
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1lo
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d1hi
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2lo
            (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n).d2hi m
        else ⟨1, #[], #[], #[], #[], #[], #[]⟩
      else jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n := by
  unfold jetLayer; rfl

theorem end_small' {v e S : ℝ} {n : ℕ} (hn : n < 2 ^ 32) (hS : S ≤ 2 ^ 199) (he : |e| ≤ S)
    (h : |v - e| ≤ n * (S / 2 ^ 49 + 1 / 2 ^ 1071)) : |v| ≤ 2 ^ 200 := by
  have hS0 : 0 ≤ S := (abs_nonneg e).trans he
  exact end_small hn hS he (h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

/-- **The jet layer.**  `jetLayer` meets `JetLayerSpec` on arrays of fewer than `2^29`
elements. -/
theorem jetLayer_sound {W b vlo vhi d1lo d1hi d2lo d2hi : Array Float} {m n : UInt64}
    (hW : W.size < 2 ^ 29) (hb : b.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29)
    (h2 : vhi.size < 2 ^ 29) (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29)
    (h5 : d2lo.size < 2 ^ 29) (h6 : d2hi.size < 2 ^ 29) :
    JetLayerSpec W b vlo vhi d1lo d1hi d2lo d2hi m.toNat n.toNat
      (jetLayer W b vlo vhi d1lo d1hi d2lo d2hi m n) := by
  obtain ⟨A013, A3, A0, Aacc⟩ := jetAffine_sound hW hb h1 h2 h3 h4 h5 h6
  have ord := jetAffine_ordered (m := m) (n := n) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (W := W) (b := b) (vlo := vlo) (vhi := vhi)
    (d1lo := d1lo) (d1hi := d1hi) (d2lo := d2lo) (d2hi := d2hi)
  rw [jetLayer_eq]
  set A := jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n with hAdef
  by_cases hs : (A.status == 0) = true
  · rw [ite_eq_left hs]
    have hs0 : A.status = 0 := beq_iff_eq.mp hs
    obtain ⟨hV, harr, hbox, hdist⟩ := A0 hs0
    have hm32 : m.toNat < 2 ^ 32 := hV.1.1.1
    have hn32 : n.toNat < 2 ^ 32 := hV.1.1.2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at harr
    obtain ⟨⟨s1, f1⟩, ⟨s2, f2⟩, ⟨s3, f3⟩, ⟨s4, f4⟩, ⟨s5, f5⟩, ⟨s6, f6⟩⟩ := harr
    obtain ⟨T013, T3, T0, Tacc⟩ := jetTanhVec_sound (n := m) (vlo := A.vlo) (vhi := A.vhi)
      (d1lo := A.d1lo) (d1hi := A.d1hi) (d2lo := A.d2lo) (d2hi := A.d2hi)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases ht : ((jetTanhVec A.vlo A.vhi A.d1lo A.d1hi A.d2lo A.d2hi m).status == 0) = true
    · rw [ite_eq_left ht]
      have ht0 := beq_iff_eq.mp ht
      obtain ⟨-, hout, hTbox⟩ := T0 ht0
      refine ⟨Or.inl ht0, ⟨fun h => by rw [ht0] at h; exact absurd h (by decide),
        fun h => absurd hV h⟩, fun _ => ⟨hV, hout, fun a c z hz => hTbox a c _ (hbox a c z hz)⟩,
        fun _ _ => ht0⟩
    · rw [ite_eq_right ht]
      refine ⟨Or.inr (Or.inl rfl), ⟨fun h => absurd h (by decide), fun h => absurd hV h⟩,
        fun h => absurd h (by decide), fun _ hmag => ?_⟩
      exfalso
      apply ht
      rw [beq_iff_eq]
      have hord := ord hs0
      refine Tacc ⟨⟨s1, s2, fun k hk => ⟨f1 k hk, f2 k hk, (hord k hk).1⟩⟩,
        ⟨s3, s4, fun k hk => ⟨f3 k hk, f4 k hk, (hord k hk).2.1⟩⟩,
        ⟨s5, s6, fun k hk => ⟨f5 k hk, f6 k hk, (hord k hk).2.2⟩⟩⟩ fun xs hxs k hk => ?_
      obtain ⟨m1, m2, m3⟩ := hmag ⟨k, hk⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hdist ⟨k, hk⟩
      have z0 : |(0 : Fin m.toNat → ℝ) ⟨k, hk⟩| = 0 := by simp
      have a3 := abs_affLower_le (mat m.toNat n.toNat W) 0 (vec n.toNat d1lo) (vec n.toNat d1hi)
        ⟨k, hk⟩
      have a4 := abs_affUpper_le (mat m.toNat n.toNat W) 0 (vec n.toNat d1lo) (vec n.toNat d1hi)
        ⟨k, hk⟩
      have a5 := abs_affLower_le (mat m.toNat n.toNat W) 0 (vec n.toNat d2lo) (vec n.toNat d2hi)
        ⟨k, hk⟩
      have a6 := abs_affUpper_le (mat m.toNat n.toNat W) 0 (vec n.toNat d2lo) (vec n.toNat d2hi)
        ⟨k, hk⟩
      rw [z0, add_zero] at a3 a4 a5 a6
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
      rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact end_small hn32 m1 (abs_affLower_le _ _ _ _ _) e1
      · exact end_small hn32 m1 (abs_affUpper_le _ _ _ _ _) e2
      · exact end_small' hn32 m2 a3 e3
      · exact end_small' hn32 m2 a4 e4
      · exact end_small' hn32 m3 a5 e5
      · exact end_small' hn32 m3 a6 e6
  · rw [ite_eq_right hs]
    have hne : A.status ≠ 0 := fun h => hs (beq_iff_eq.mpr h)
    refine ⟨A013, A3, fun h => absurd h hne, fun hV hmag => absurd (Aacc hV fun i =>
      ⟨(hmag i).1.trans (by norm_num), (hmag i).2.1.trans (by norm_num),
        (hmag i).2.2.trans (by norm_num)⟩) hne⟩

end Library.Numerics.Interval.Jets
