module

public import Library.Numerics.Fourier.Fno.LayerProof

@[expose] public section

/-!
The network.  `validFno_iff` reads the input check as `ValidFno`, `totalSize_eq` the word sum of the
layers' sizes as `offset`, and `fno_sound_spec` states `FnoSound` for the Lean function by induction
over the loop of the layers: after `l` accepted layers, the state holds the parameters' position
`offset l` and a valid field whose jets enclose `netMap … l z` for every family `z` that the input
jets enclose, which is the finite induction of the paper's Appendix F with the jet family's `JetOn`
as the invariant that each layer preserves (`layerJets_sound`).
-/

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64 ofNat_toNat)
open Library.Numerics.Integration (node ValidNodes validNodes_iff)
open Library.Numerics.Fourier.Spectral (size_beq)

/-! ### The input check -/

theorem psize_le {kind cin cout K : ℕ} (hc : cin ≤ 256) (hd : cout ≤ 256) (hK : K ≤ 1024) :
    psize kind cin cout K ≤ 2 ^ 30 := by
  have h1 : cout * cin ≤ 256 * 256 := Nat.mul_le_mul hd hc
  have h2 : cout * cin * (2 * K + 1) ≤ 256 * 256 * 2049 := Nat.mul_le_mul h1 (by omega)
  unfold psize
  split_ifs <;> omega

theorem paramSize_eq {kind cin cout K : UInt64} (hc : cin.toNat ≤ 256) (hd : cout.toNat ≤ 256)
    (hK : K.toNat ≤ 1024) :
    (paramSize kind cin cout K).toNat = psize kind.toNat cin.toNat cout.toNat K.toNat := by
  have h1 : cout.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul hd hc
  have h2 : cout.toNat * cin.toNat * (2 * K.toNat + 1) ≤ 256 * 256 * 2049 :=
    Nat.mul_le_mul h1 (by omega)
  have hm : (2 * K + 1).toNat = 2 * K.toNat + 1 :=
    Library.Numerics.Integration.Fourier.count_toNat (by omega)
  have e1 : (cout * cin + cout).toNat = cout.toNat * cin.toNat + cout.toNat := by
    rw [toNat_mul_add (by omega)]
  have e2 : (cout * cin + cout + 2 * (cout * cin * (2 * K + 1))).toNat =
      cout.toNat * cin.toNat + cout.toNat + 2 * (cout.toNat * cin.toNat * (2 * K.toNat + 1)) := by
    have e3 : (cout * cin * (2 * K + 1)).toNat = cout.toNat * cin.toNat * (2 * K.toNat + 1) := by
      rw [w_mul (by rw [w_mul (by omega), hm]; omega), w_mul (by omega), hm]
    have e4 : (2 * (cout * cin * (2 * K + 1))).toNat =
        2 * (cout.toNat * cin.toNat * (2 * K.toNat + 1)) := by
      rw [w_mul (by rw [e3]; show 2 * _ < _; omega), e3]; rfl
    rw [w_add (by rw [e1, e4]; omega), e1, e4]
  unfold paramSize psize
  by_cases h0 : kind = 0
  · subst h0; simp only [beq_self_eq_true, ite_true]; rw [e1]; rfl
  · have h0' : kind.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
    rw [ite_eq_right (by simpa using h0), ite_eq_right h0']
    by_cases h2 : kind = 2
    · subst h2; simp only [beq_self_eq_true, ite_true]; rw [e2]; rfl
    · have h2' : kind.toNat ≠ 2 := fun h => h2 (UInt64.toNat_inj.mp (by rw [h]; rfl))
      rw [ite_eq_right (by simpa using h2), ite_eq_right h2']
      rfl

theorem layerOk_iff {kinds widths modes : Array UInt64} {l : ℕ} (hl : l + 1 < 2 ^ 64) :
    layerOk kinds widths modes (UInt64.ofNat l) = true ↔ LayerOk kinds widths modes l := by
  have e1 : (UInt64.ofNat l).toNat = l := ofNat_toNat (by omega)
  have e2 : (UInt64.ofNat l + 1).toNat = l + 1 := by rw [w_add (by rw [e1]; exact hl), e1]; rfl
  unfold layerOk LayerOk
  rw [e1, e2]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq,
    UInt64.le_iff_toNat_le]
  have keq : ∀ v w : UInt64, v = w ↔ v.toNat = w.toNat := fun v w =>
    ⟨fun h => by rw [h], fun h => UInt64.toNat_inj.mp h⟩
  simp only [show (1 : UInt64).toNat = 1 from rfl, show (256 : UInt64).toNat = 256 from rfl,
    show (1024 : UInt64).toNat = 1024 from rfl, or_assoc, ← UInt64.toNat_inj,
    show (0 : UInt64).toNat = 0 from rfl, show (2 : UInt64).toNat = 2 from rfl]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hk, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
    refine ⟨hk, a1, a2, a3, a4, fun h => ?_, a6⟩
    rcases a5 with h' | h'
    · exact absurd h h'
    · exact h'
  · rintro ⟨hk, a1, a2, a3, a4, a5, a6⟩
    refine ⟨⟨⟨⟨⟨⟨hk, a1⟩, a2⟩, a3⟩, a4⟩, ?_⟩, a6⟩
    by_cases h : kinds[l]!.toNat = 1
    · exact Or.inr (a5 h)
    · exact Or.inl h

/-- The word sum of the layers' sizes is `offset` when every layer is within the limits. -/
theorem totalSize_eq {kinds widths modes : Array UInt64} {N : ℕ} (hN : N ≤ 256)
    (hok : ∀ l < N, LayerOk kinds widths modes l) :
    ∀ k ≤ N, (LeanExe.loop (UInt64.ofNat k) 0 fun l acc =>
      acc + paramSize kinds[l.toNat]! widths[l.toNat]! widths[(l + 1).toNat]!
        modes[l.toNat]!).toNat = offset kinds widths modes k := by
  intro k hk
  have hkk : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have := LeanExe.Dialect.loop_induction (n := UInt64.ofNat k) (init := (0 : UInt64))
    (f := fun l acc => acc + paramSize kinds[l.toNat]! widths[l.toNat]! widths[(l + 1).toNat]!
      modes[l.toNat]!)
    (P := fun j acc => acc.toNat = offset kinds widths modes j ∧ offset kinds widths modes j ≤
      j * 2 ^ 30) ⟨by simp [offset], by simp [offset]⟩ (fun j acc hj ih => by
      rw [hkk] at hj
      have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
      have hj1 : (UInt64.ofNat j + 1).toNat = j + 1 := by
        rw [w_add (by rw [hj']; show j + 1 < 2 ^ 64; omega), hj']; rfl
      obtain ⟨_, a1, a2, a3, a4, -, a5⟩ := hok j (by omega)
      have hp := paramSize_eq (kind := kinds[j]!) (cin := widths[j]!) (cout := widths[j + 1]!)
        (K := modes[j]!) a2 a4 a5
      have hb := psize_le (kind := kinds[j]!.toNat) a2 a4 a5
      have hoff : offset kinds widths modes (j + 1) = offset kinds widths modes j +
          psize kinds[j]!.toNat widths[j]!.toNat widths[j + 1]!.toNat modes[j]!.toNat := by
        unfold offset; rw [Finset.sum_range_succ]
      rw [hj', hj1]
      refine ⟨?_, by rw [hoff]; nlinarith [ih.2]⟩
      rw [w_add (by rw [ih.1, hp]; nlinarith [ih.2]), ih.1, hp, hoff])
  rw [hkk] at this
  exact this.1

theorem pos_nodes_iff {xs : Array Float} {L : Float} (h : xs.size < 2 ^ 64) :
    (decide (0.0 < L) = true ∧ Library.Numerics.Integration.validNodes xs 0.0 L = true) ↔
      0 < value L.toBits ∧ ValidNodes xs 0.0 L := by
  rw [validNodes_iff h, decide_eq_true_iff]
  constructor
  · rintro ⟨hl, hV⟩
    refine ⟨?_, hV⟩
    have := (lt_iff_value zero_lit_value.1 hV.2.2.1).mp hl
    rwa [zero_lit_value.2] at this
  · rintro ⟨hl, hV⟩
    refine ⟨(lt_iff_value zero_lit_value.1 hV.2.2.1).mpr ?_, hV⟩
    rwa [zero_lit_value.2]

theorem validFno_iff {xs vlo vhi d1lo d1hi d2lo d2hi P : Array Float} {L : Float}
    {kinds widths modes : Array UInt64} (h0 : xs.size < 2 ^ 64) (hk : kinds.size < 2 ^ 64)
    (hw : widths.size < 2 ^ 64) (hm : modes.size < 2 ^ 64) (hP : P.size < 2 ^ 64)
    (h1 : vlo.size < 2 ^ 64) (h2 : vhi.size < 2 ^ 64) (h3 : d1lo.size < 2 ^ 64)
    (h4 : d1hi.size < 2 ^ 64) (h5 : d2lo.size < 2 ^ 64) (h6 : d2hi.size < 2 ^ 64) :
    validFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P = true ↔
      ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P := by
  have hx : xs.size.toUInt64.toNat = xs.size := toNat_toUInt64 h0
  have hkn : kinds.size.toUInt64.toNat = kinds.size := toNat_toUInt64 hk
  unfold validFno ValidFno
  by_cases hsz : 2 ≤ xs.size ∧ xs.size ≤ 2 ^ 20 + 1
  swap
  · rw [ite_eq_right (by
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le,
        UInt64.le_iff_toNat_le, hx]
      exact fun h => hsz ⟨h.1, h.2⟩)]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro a b; exact absurd ⟨a, b⟩ hsz
  have hsz2 : xs.size ≤ (1048577 : UInt64).toNat := by
    have := hsz.2; norm_num at this ⊢; omega
  rw [ite_eq_left (by
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le,
      UInt64.le_iff_toNat_le, hx]
    exact ⟨hsz.1, hsz2⟩)]
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hx]; show 1 ≤ xs.size; omega),
      hx]; rfl
  simp only [Bool.and_eq_true]
  rw [pos_nodes_iff h0]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, hkn, show (0 : UInt64).toNat = 0 from rfl,
    show (1 : UInt64).toNat = 1 from rfl, show (256 : UInt64).toNat = 256 from rfl]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hV⟩, hN⟩, hW⟩, hM⟩, w1⟩, w2⟩, hl⟩, hT⟩, hF⟩, hJ⟩
    have e1 : (kinds.size.toUInt64 + 1).toNat = kinds.size + 1 := by
      rw [w_add (by rw [hkn]; show kinds.size + 1 < 2 ^ 64; omega), hkn]; rfl
    have e2 : (kinds.size + 1).toUInt64 = kinds.size.toUInt64 + 1 := by
      apply UInt64.toNat_inj.mp
      rw [e1, toNat_toUInt64 (by omega)]
    have hW' : widths.size = kinds.size + 1 :=
      (size_beq hw (show kinds.size + 1 < 2 ^ 64 by omega)).mp (by rw [e2]; exact hW)
    have hM' : modes.size = kinds.size := (size_beq hm hk).mp hM
    have w1' : 1 ≤ widths[0]!.toNat := w1
    have w2' : widths[0]!.toNat ≤ 256 := w2
    have hok : ∀ l < kinds.size, LayerOk kinds widths modes l := by
      intro l hl'
      have := (LeanExe.Dialect.loop_and_iff.mp hl) l (by rw [hkn]; exact hl')
      exact (layerOk_iff (by omega)).mp this
    have htot := totalSize_eq (N := kinds.size) hN hok kinds.size le_rfl
    rw [show UInt64.ofNat kinds.size = kinds.size.toUInt64 from rfl] at htot
    have hoffb : offset kinds widths modes kinds.size < 2 ^ 64 := by
      rw [← htot]; exact UInt64.toNat_lt _
    have hT' : P.size = offset kinds widths modes kinds.size := by
      have := (size_beq hP hoffb).mp (by
        rw [show (offset kinds widths modes kinds.size).toUInt64 =
          totalSize kinds widths modes kinds.size.toUInt64 by
            apply UInt64.toNat_inj.mp; rw [toNat_toUInt64 hoffb]; exact htot.symm]
        exact hT)
      exact this
    have hF' : ∀ j < P.size, Finite P[j]!.toBits := fun j hj => by
      have := (LeanExe.Dialect.loop_and_iff.mp hF) j (by rw [toNat_toUInt64 hP]; exact hj)
      rwa [ofNat_toNat (by omega), finite_iff] at this
    have hwn : (widths[0]! * (xs.size.toUInt64 - 1)).toNat = widths[0]!.toNat * (xs.size - 1) := by
      have : widths[0]!.toNat * (xs.size - 1) ≤ 256 * 2 ^ 20 :=
        Nat.mul_le_mul w2' (by have := hsz.2; omega)
      rw [w_mul (by rw [hn]; omega), hn]
    rw [validJetVec_iff h1 h2 h3 h4 h5 h6, hwn] at hJ
    exact ⟨hsz.1, hsz.2, hL, hV, hN, hW', hM', w1', w2', hok, hT', hF', hJ⟩
  · rintro ⟨-, -, hL, hV, hN, hW, hM, w1, w2, hok, hT, hF, hJ⟩
    have htot := totalSize_eq (N := kinds.size) hN hok kinds.size le_rfl
    rw [show UInt64.ofNat kinds.size = kinds.size.toUInt64 from rfl] at htot
    have hwn : (widths[0]! * (xs.size.toUInt64 - 1)).toNat = widths[0]!.toNat * (xs.size - 1) := by
      have : widths[0]!.toNat * (xs.size - 1) ≤ 256 * 2 ^ 20 :=
        Nat.mul_le_mul w2 (by have := hsz.2; omega)
      rw [w_mul (by rw [hn]; omega), hn]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, hV⟩, hN⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hW]
      exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (by
        rw [toNat_toUInt64 (by omega), w_add (by rw [hkn]; show kinds.size + 1 < 2 ^ 64; omega),
          hkn]; rfl))
    · rw [hM]; exact beq_self_eq_true _
    · exact w1
    · exact w2
    · refine LeanExe.Dialect.loop_and_iff.mpr fun l hl => ?_
      rw [hkn] at hl
      exact (layerOk_iff (by omega)).mpr (hok l hl)
    · rw [hT]
      exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (by
        rw [toNat_toUInt64 (by rw [← hT]; exact hP)]; exact htot.symm))
    · refine LeanExe.Dialect.loop_and_iff.mpr fun j hj => ?_
      rw [toNat_toUInt64 hP] at hj
      rw [ofNat_toNat (by omega), finite_iff]
      exact hF j hj
    · rw [validJetVec_iff h1 h2 h3 h4 h5 h6, hwn]; exact hJ

/-! ### The loop over the layers -/

theorem offset_le {kinds widths modes : Array UInt64} {N : ℕ}
    (hok : ∀ l < N, LayerOk kinds widths modes l) : ∀ k ≤ N, offset kinds widths modes k ≤ k * 2 ^ 30 := by
  intro k hk
  induction k with
  | zero => simp [offset]
  | succ j ih =>
    obtain ⟨_, a1, a2, a3, a4, -, a5⟩ := hok j (by omega)
    have hb := psize_le (kind := kinds[j]!.toNat) a2 a4 a5
    have : offset kinds widths modes (j + 1) = offset kinds widths modes j +
        psize kinds[j]!.toNat widths[j]!.toNat widths[j + 1]!.toNat modes[j]!.toNat := by
      unfold offset; rw [Finset.sum_range_succ]
    rw [this]
    have := ih (by omega)
    nlinarith

theorem layerJets_status (inv half : Array UInt64) (xs : Array Float) (L : Float) (P : Array Float)
    (kind cin cout K off : UInt64) (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) :
    (layerJets inv half xs L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).status = 0 ∨
      (layerJets inv half xs L P kind cin cout K off vlo vhi d1lo d1hi d2lo d2hi n).status = 1 := by
  unfold layerJets
  dsimp only
  split_ifs
  · exact (collectJets_spec _ _).2.1
  · exact (collectJets_spec _ _).2.1
  · exact (collectJets_spec _ _).2.1
  · exact Or.inr rfl

/-- The state of the loop after `l` layers: status 0 or 1, and when 0, the parameters' position
`offset l` and a valid field of `widths[l] n` jets that encloses `netMap … l z` for every family `z`
that the input jets enclose. -/
def LoopInv (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (l : ℕ) (s : FnoState) : Prop :=
  (s.status = 0 ∨ s.status = 1) ∧
  (s.status = 0 → s.off.toNat = offset kinds widths modes l ∧
    ValidJetVec s.vlo s.vhi s.d1lo s.d1hi s.d2lo s.d2hi (widths[l]!.toNat * (xs.size - 1)) ∧
    ∀ z, FieldJets xs (xs.size - 1) widths[0]!.toNat vlo vhi d1lo d1hi d2lo d2hi z →
      FieldJets xs (xs.size - 1) widths[l]!.toNat s.vlo s.vhi s.d1lo s.d1hi s.d2lo s.d2hi
        (netMap P kinds widths modes (value L.toBits) z l))

theorem copyArr_eq {a : Array Float} (h : a.size < 2 ^ 64) : copyArr a = a := by
  apply Array.ext
  · rw [copyArr, LeanExe.Dialect.build_size, toNat_toUInt64 h]
  · intro i h1 h2
    have e := LeanExe.Dialect.build_get (f := fun k => a[k.toNat]!) (n := a.size.toUInt64) (m := i)
      (by rw [toNat_toUInt64 h]; exact h2)
    rw [ofNat_toNat (by omega)] at e
    rw [← getElem!_pos (copyArr a) i h1, ← getElem!_pos a i h2]
    exact e

/-- **The soundness relation of `fno`** for arrays of fewer than `2^29` elements: the finite
induction over the layers, each of which preserves the representation invariant. -/
theorem fno_sound_spec (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (h0 : xs.size < 2 ^ 29)
    (hk : kinds.size < 2 ^ 29) (hw : widths.size < 2 ^ 29) (hm : modes.size < 2 ^ 29)
    (hP : P.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29) (h2 : vhi.size < 2 ^ 29)
    (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29) (h5 : d2lo.size < 2 ^ 29)
    (h6 : d2hi.size < 2 ^ 29) :
    FnoSound xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
      (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P) := by
  have hiff := validFno_iff (xs := xs) (L := L) (vlo := vlo) (vhi := vhi) (d1lo := d1lo)
    (d1hi := d1hi) (d2lo := d2lo) (d2hi := d2hi) (kinds := kinds) (widths := widths)
    (modes := modes) (P := P) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold fno fnoWith
  by_cases hv : ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
  swap
  · rw [ite_eq_right fun h => hv (hiff.mp h)]
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hv, fun _ => rfl⟩, fun h => absurd h (by decide)⟩
  rw [ite_eq_left (hiff.mpr hv), copyArr_eq (by omega), copyArr_eq (by omega),
    copyArr_eq (by omega), copyArr_eq (by omega), copyArr_eq (by omega), copyArr_eq (by omega)]
  obtain ⟨hs2, hs20, hL, hV, hN, hW, hM, w1, w2, hok, hT, hF, hJ⟩ := hv
  have hx : xs.size.toUInt64.toNat = xs.size := toNat_toUInt64 (by omega)
  have hkn : kinds.size.toUInt64.toNat = kinds.size := toNat_toUInt64 (by omega)
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hx]; show 1 ≤ xs.size; omega),
      hx]; rfl
  set n := xs.size.toUInt64 - 1 with hndef
  set step := fun (l : UInt64) (s : FnoState) =>
    if s.status == 0 then
      let r := layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        xs L P kinds[l.toNat]! widths[l.toNat]! widths[(l + 1).toNat]! modes[l.toNat]! s.off s.vlo
        s.vhi s.d1lo s.d1hi s.d2lo s.d2hi n
      (⟨r.status, s.off + paramSize kinds[l.toNat]! widths[l.toNat]! widths[(l + 1).toNat]!
        modes[l.toNat]!, r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi⟩ : FnoState)
    else s with hstep
  have hloop := LeanExe.Dialect.loop_induction (n := kinds.size.toUInt64)
    (init := (⟨0, 0, vlo, vhi, d1lo, d1hi, d2lo, d2hi⟩ : FnoState)) (f := step)
    (LoopInv xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P)
    ⟨Or.inl rfl, fun _ => ⟨by simp [offset], hJ, fun z hz => hz⟩⟩ (fun k s hk ih => by
      rw [hkn] at hk
      have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
      have hk1 : (UInt64.ofNat k + 1).toNat = k + 1 := by
        rw [w_add (by rw [hk']; show k + 1 < 2 ^ 64; omega), hk']; rfl
      by_cases hs : s.status = 0
      swap
      · have e : step (UInt64.ofNat k) s = s := by
          simp only [hstep]; rw [ite_eq_right (by simpa using hs)]
        rw [e]
        exact ⟨ih.1, fun h => absurd h hs⟩
      obtain ⟨hoff, hvs, hz⟩ := ih.2 hs
      obtain ⟨kk, a1, a2, a3, a4, a5, a6⟩ := hok k hk
      have hoffle := offset_le hok k hk.le
      have hk30 : k * 2 ^ 30 ≤ 256 * 2 ^ 30 := Nat.mul_le_mul_right _ (by omega)
      set r := layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        xs L P kinds[k]! widths[k]! widths[k + 1]! modes[k]! s.off s.vlo s.vhi s.d1lo s.d1hi
        s.d2lo s.d2hi n with hr
      have e : step (UInt64.ofNat k) s = ⟨r.status, s.off + paramSize kinds[k]! widths[k]!
          widths[k + 1]! modes[k]!, r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi⟩ := by
        simp only [hstep]
        rw [ite_eq_left (by simpa using hs), hk', hk1]
      rw [e]
      refine ⟨layerJets_status _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, fun hr0 => ?_⟩
      have heq : kinds[k]!.toNat = 1 → widths[k]! = widths[k + 1]! := fun h =>
        UInt64.toNat_inj.mp (a5 h)
      obtain ⟨hsz, hval, htr⟩ := layerJets_sound (xs := xs) (P := P) (L := L) (kind := kinds[k]!)
        (cin := widths[k]!) (cout := widths[k + 1]!) (K := modes[k]!) (off := s.off) (n := n)
        (vlo := s.vlo) (vhi := s.vhi) (d1lo := s.d1lo) (d1hi := s.d1hi) (d2lo := s.d2lo)
        (d2hi := s.d2hi) (by rw [hn]; omega) (by rw [hn]; omega) (by rw [hn]; omega) hV kk a2 a4
        heq a6 (by rw [hoff]; omega) hr0
      have hps := paramSize_eq (kind := kinds[k]!) (cin := widths[k]!) (cout := widths[k + 1]!)
        (K := modes[k]!) a2 a4 a6
      have hb := psize_le (kind := kinds[k]!.toNat) a2 a4 a6
      refine ⟨?_, ?_, fun z hz0 => ?_⟩
      · show (s.off + paramSize kinds[k]! widths[k]! widths[k + 1]! modes[k]!).toNat = _
        have : offset kinds widths modes (k + 1) = offset kinds widths modes k +
            psize kinds[k]!.toNat widths[k]!.toNat widths[k + 1]!.toNat modes[k]!.toNat := by
          unfold offset; rw [Finset.sum_range_succ]
        rw [w_add (by rw [hoff, hps]; omega), hoff, hps, ‹offset kinds widths modes (k + 1) = _›]
      · have := hval (by rw [hn]; exact hvs)
        rw [hn] at this
        exact this
      · have := htr _ (by rw [hn]; exact hz z hz0)
        rw [hn] at this
        show FieldJets xs (xs.size - 1) widths[k + 1]!.toNat r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
          (layerMap P kinds[k]!.toNat widths[k]!.toNat widths[k + 1]!.toNat modes[k]!.toNat
            (offset kinds widths modes k) (value L.toBits)
            (netMap P kinds widths modes (value L.toBits) z k))
        rw [← hoff]
        exact this)
  rw [hkn] at hloop
  have hvalid : ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P :=
    ⟨hs2, hs20, hL, hV, hN, hW, hM, w1, w2, hok, hT, hF, hJ⟩
  have key : ∀ s : FnoState, LoopInv xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
      kinds.size s →
      FnoSound xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
        (if s.status == 0 then ⟨0, s.vlo, s.vhi, s.d1lo, s.d1hi, s.d2lo, s.d2hi⟩
        else ⟨1, #[], #[], #[], #[], #[], #[]⟩) := by
    intro s ⟨h01, hfin⟩
    by_cases hs : s.status = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hs)]
      obtain ⟨-, hvj, htr⟩ := hfin hs
      exact ⟨Or.inl rfl, ⟨fun h => absurd (show (0 : UInt64) = 3 from h) (by decide),
        fun h => absurd hvalid h⟩, fun _ => ⟨hvalid, hvj, htr⟩⟩
    · rw [ite_eq_right (fun h => hs (beq_iff_eq.mp h))]
      exact ⟨Or.inr (Or.inl rfl), ⟨fun h => absurd (show (1 : UInt64) = 3 from h) (by decide),
        fun h => absurd hvalid h⟩, fun h => absurd (show (1 : UInt64) = 0 from h) (by decide)⟩
  exact key _ hloop

open Library.Numerics.Fourier.Layer (cells_cover) in
/-- Every real point of `[0, L]` lies in some cell of the mesh of valid input. -/
theorem cell_of_point {xs : Array Float} {L : Float} {vlo vhi d1lo d1hi d2lo d2hi : Array Float}
    {kinds widths modes : Array UInt64} {P : Array Float}
    (hv : ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P) :
    ∀ x ∈ Set.Icc 0 (value L.toBits), ∃ i < xs.size - 1,
      x ∈ Set.Icc (node xs i) (node xs (i + 1)) := by
  intro x hx
  obtain ⟨hs2, -, -, hV, -⟩ := hv
  have hsz : xs.size = (xs.size - 1) + 1 := by omega
  rw [← node_zero hV, ← node_last hV hsz] at hx
  exact cells_cover xs (xs.size - 1) (by omega) (nodes_mono hV hsz) x hx

/-- The pointwise form of an accepted result that meets `FnoSound`, such as the export's result
under `fno_master`: for every family `z` that the input jets enclose, at every real point `x` of
`[0, L]` some cell that contains `x` has intervals that contain each output channel's value and
first two derivatives. -/
theorem pointwise_of_sound {xs : Array Float} {L : Float}
    {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {kinds widths modes : Array UInt64}
    {P : Array Float} {r : JetVec}
    (hr : FnoSound xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P r) (hs : r.status = 0)
    {z : ℕ → ℝ → ℝ}
    (hz : FieldJets xs (xs.size - 1) widths[0]!.toNat vlo vhi d1lo d1hi d2lo d2hi z) :
    let n := xs.size - 1
    let u := netMap P kinds widths modes (value L.toBits) z kinds.size
    ∀ c < widths[kinds.size]!.toNat, ∀ x ∈ Set.Icc 0 (value L.toBits), ∃ i < n,
      x ∈ Set.Icc (node xs i) (node xs (i + 1)) ∧
      Contains (Library.Numerics.Fourier.Layer.cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
        (c * n + i)).val (u c x) ∧
      Contains (Library.Numerics.Fourier.Layer.cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
        (c * n + i)).d1 (deriv (u c) x) ∧
      Contains (Library.Numerics.Fourier.Layer.cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
        (c * n + i)).d2 (deriv (deriv (u c)) x) := by
  intro n u c hc x hx
  obtain ⟨hv, -, htr⟩ := hr.2.2 hs
  obtain ⟨i, hi, hxi⟩ := cell_of_point hv x hx
  have hj := htr z hz c hc i hi
  refine ⟨i, hi, hxi, ?_, hj.deriv_mem hxi, hj.deriv2_mem hxi⟩
  obtain ⟨f₁, f₂, hf⟩ := hj
  exact (hf x hxi).2.2.1

/-- **The robustness bound of the paper's Appendix F.**  For an accepted result that meets
`FnoSound`, such as the export's result under `fno_master`, and a bound `δ` of the widths of the
value intervals of output channel `c` on all cells, the exact models of any two families `z` and
`z₀` that the input jets enclose differ in channel `c` by at most `δ` at every point of `[0, L]`. -/
theorem fno_robust {xs : Array Float} {L : Float} {vlo vhi d1lo d1hi d2lo d2hi : Array Float}
    {kinds widths modes : Array UInt64} {P : Array Float} {r : JetVec}
    (hr : FnoSound xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P r) (hs : r.status = 0)
    {c : ℕ} (hc : c < widths[kinds.size]!.toNat) {δ : ℝ}
    (hδ : ∀ i < xs.size - 1, value r.vhi[c * (xs.size - 1) + i]!.toBits -
      value r.vlo[c * (xs.size - 1) + i]!.toBits ≤ δ)
    {z z₀ : ℕ → ℝ → ℝ}
    (hz : FieldJets xs (xs.size - 1) widths[0]!.toNat vlo vhi d1lo d1hi d2lo d2hi z)
    (hz₀ : FieldJets xs (xs.size - 1) widths[0]!.toNat vlo vhi d1lo d1hi d2lo d2hi z₀) :
    ∀ x ∈ Set.Icc 0 (value L.toBits),
      |netMap P kinds widths modes (value L.toBits) z kinds.size c x -
        netMap P kinds widths modes (value L.toBits) z₀ kinds.size c x| ≤ δ := by
  intro x hx
  obtain ⟨hv, -, htr⟩ := hr.2.2 hs
  obtain ⟨i, hi, hxi⟩ := cell_of_point hv x hx
  obtain ⟨f₁, f₂, h1⟩ := htr z hz c hc i hi
  obtain ⟨g₁, g₂, h2⟩ := htr z₀ hz₀ c hc i hi
  obtain ⟨-, -, -, a1, b1⟩ := (h1 x hxi).2.2.1
  obtain ⟨-, -, -, a2, b2⟩ := (h2 x hxi).2.2.1
  have hw := hδ i hi
  simp only [Library.Numerics.Fourier.Layer.cellAt] at a1 b1 a2 b2
  rw [abs_le]
  constructor <;> linarith

/-- **Soundness of the network.**  For arrays of fewer than `2^29` elements, an accepted result of
`fno` comes from valid input, holds `widths[N] n` jets with finite ends in order, and for every
family `z` whose channels the input jets enclose on every cell, the output jets enclose every
channel `u_c` of the network's exact model `u = netMap … N z` on every cell, so that at every real
point `x` of `[0, L]` some cell that contains `x` has intervals that contain `u_c(x)`, `u_c'(x)`,
and `u_c''(x)`: the value and second-derivative intervals of the output. -/
theorem fno_ibp_sound (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (h0 : xs.size < 2 ^ 29)
    (hk : kinds.size < 2 ^ 29) (hw : widths.size < 2 ^ 29) (hm : modes.size < 2 ^ 29)
    (hP : P.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29) (h2 : vhi.size < 2 ^ 29)
    (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29) (h5 : d2lo.size < 2 ^ 29)
    (h6 : d2hi.size < 2 ^ 29)
    (hs : (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).status = 0) :
    let r := fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
    let n := xs.size - 1
    let C := widths[kinds.size]!.toNat
    ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P ∧
    ValidJetVec r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi (C * n) ∧
    ∀ z, FieldJets xs n widths[0]!.toNat vlo vhi d1lo d1hi d2lo d2hi z →
      let u := netMap P kinds widths modes (value L.toBits) z kinds.size
      FieldJets xs n C r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi u ∧
      ∀ c < C, ∀ x ∈ Set.Icc 0 (value L.toBits), ∃ i < n,
        x ∈ Set.Icc (node xs i) (node xs (i + 1)) ∧
        Contains (Library.Numerics.Fourier.Layer.cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
          (c * n + i)).val (u c x) ∧
        Contains (Library.Numerics.Fourier.Layer.cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
          (c * n + i)).d1 (deriv (u c) x) ∧
        Contains (Library.Numerics.Fourier.Layer.cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
          (c * n + i)).d2 (deriv (deriv (u c)) x) := by
  intro r n C
  have hr := fno_sound_spec xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P h0 hk hw hm hP h1
    h2 h3 h4 h5 h6
  obtain ⟨hv, hvj, htr⟩ := hr.2.2 hs
  exact ⟨hv, hvj, fun z hz => ⟨htr z hz, pointwise_of_sound hr hs hz⟩⟩

end Library.Numerics.Fourier.Fno
