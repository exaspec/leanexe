module

public import Library.Numerics.KuramotoSivashinsky.Enclose
public import Library.Numerics.Burgers.Proof

@[expose] public section

/-!
The soundness of `ksCheck`.  `cellBound_sound` bounds the residual on a cell by its mean-value
form from the center of the cell, with one mean value theorem in `x` and one in `t`, as in the
Burgers family; `slabScan_good` shows that the scan of one slab bounds `|r|` and `-v_x / 2` at
every point of one period; the Burgers family's `initial_error` bounds the initial error from the
coefficients; and the scan over the slabs applies `ks_slab` to each slab, with `exp((γ + 1/4) Δ)`
enclosed by the interval library's exponential.
-/

namespace Library.Numerics.KuramotoSivashinsky

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds Library.Numerics.Heat LeanExe.Dialect Set
open MeasureTheory intervalIntegral
open Library.Numerics.Burgers (cv serD omega tpoly tpoly0 Sizes exists_mvt encloses_one
  encloses_between slopeI_sound integral_sq_le initial_error periodic_tpoly hasDerivAt_serD_x
  serD_zero gridPt_succ size2_iff size1_iff limit12_toNat encloses_omega)

set_option exponentiation.threshold 4096

/-- **The cell bound.**  An accepted `cellBound` bounds `|r|` at every point of the cell. -/
theorem cellBound_sound (K n : UInt64) (v f : Array Float) {W X T : Interval} {ω : ℝ}
    (hW : Encloses W ω) (hs : Sizes K n)
    (hB : (cellBound Float64.Trig.invPi Float64.Trig.halfPi K n v f W X T).status = 0)
    {x t : ℝ} (hx : Encloses X x) (ht : Encloses T t) :
    Finite (cellBound Float64.Trig.invPi Float64.Trig.halfPi K n v f W X T).hi.toBits ∧
      |rser ω K.toNat n.toNat v f x t| ≤
        value (cellBound Float64.Trig.invPi Float64.Trig.halfPi K n v f W X T).hi.toBits := by
  unfold cellBound at hB ⊢
  by_cases hc : (X.status == 0 && T.status == 0 && finite (Polynomial.center X) &&
      finite (Polynomial.center T) && (reach X (Polynomial.center X)).status == 0 &&
      (reach T (Polynomial.center T)).status == 0) = true
  · rw [ite_eq_left hc] at hB ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hXs, hTs⟩, fxc⟩, ftc⟩, hrx⟩, hrt⟩ := hc
    rw [finite_iff] at fxc ftc
    obtain ⟨-, hXlo, hXhi, hx1, hx2⟩ := hx hXs
    obtain ⟨-, hTlo, hThi, ht1, ht2⟩ := ht hTs
    obtain ⟨cx1, cx2⟩ := Polynomial.center_mem hXlo hXhi (hx1.trans hx2) fxc
    obtain ⟨ct1, ct2⟩ := Polynomial.center_mem hTlo hThi (ht1.trans ht2) ftc
    obtain ⟨-, -, hρx⟩ := reach_sound hrx
    obtain ⟨-, -, hρt⟩ := reach_sound hrt
    set xc := value (Polynomial.center X).toBits
    set tc := value (Polynomial.center T).toBits
    set R := rser ω K.toNat n.toNat v f
    obtain ⟨ξ, hξ, hmx⟩ := exists_mvt (g := fun y => R y t)
      (fun y => hasDerivAt_rser_x _ _ _ v f y t) xc x
    obtain ⟨τ, hτ, hmt⟩ := exists_mvt (g := fun s => R xc s)
      (fun s => hasDerivAt_rser_t _ _ _ v f xc s) tc t
    have hξX := encloses_between hXs hXlo hXhi ⟨cx1, cx2⟩ ⟨hx1, hx2⟩ hξ
    have hτT := encloses_between hTs hTlo hThi ⟨ct1, ct2⟩ ⟨ht1, ht2⟩ hτ
    have hxcX := encloses_between hXs hXlo hXhi ⟨cx1, cx2⟩ ⟨cx1, cx2⟩ (left_mem_uIcc)
    have e0 := residualI_encloses K n v f hW (Heat.encloses_point (Polynomial.center X))
      (Heat.encloses_point (Polynomial.center T)) hs
    have eX := residualXI_encloses K n v f hW hξX (fun _ => ⟨hTs, hTlo, hThi, ht1, ht2⟩) hs
    have eT := residualTI_encloses K n v f hW hxcX hτT hs
    have eB := encloses_add (encloses_abs e0) (encloses_add
      (encloses_mul (Heat.encloses_point (reach X (Polynomial.center X)).value) (encloses_abs eX))
      (encloses_mul (Heat.encloses_point (reach T (Polynomial.center T)).value) (encloses_abs eT)))
    obtain ⟨-, -, hBhi, -, hle⟩ := eB hB
    refine ⟨hBhi, ?_⟩
    have hdx := hρx x hx1 hx2
    have hdt := hρt t ht1 ht2
    have hsplit : R x t = R xc tc + rxser ω K.toNat n.toNat v f ξ t * (x - xc) +
        rtser ω K.toNat n.toNat v f xc τ * (t - tc) := by
      linarith
    rw [hsplit]
    refine (abs_add_three _ _ _).trans (le_trans ?_ hle)
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul_of_nonneg_left hdx (abs_nonneg (rxser ω K.toNat n.toNat v f ξ t))
    have a2 := mul_le_mul_of_nonneg_left hdt (abs_nonneg (rtser ω K.toNat n.toNat v f xc τ))
    linarith
  · rw [ite_eq_right hc] at hB
    exact absurd hB (by decide)

/-! ### One slab -/

/-- What the scan of one slab establishes: finite, nonnegative maxima that bound `|r|` and
`-v_x / 2` at every point of `[0, L]` and every time that `T` encloses. -/
def SlabOK (ω L : ℝ) (K n : ℕ) (v f : Array Float) (T : Interval) (s : Bool × Float × Float) :
    Prop :=
  s.1 = true → Finite s.2.1.toBits ∧ Finite s.2.2.toBits ∧ 0 ≤ value s.2.1.toBits ∧
    0 ≤ value s.2.2.toBits ∧ ∀ x ∈ Icc 0 L, ∀ t, Encloses T t →
      |rser ω K n v f x t| ≤ value s.2.1.toBits ∧
        -serD K n ω v 1 0 x t * (1 / 2) ≤ value s.2.2.toBits

theorem slabScan_good (len : Float) (K n nx : UInt64) (v f : Array Float) {W T : Interval}
    {ω : ℝ} (hW : Encloses W ω) (hs : Sizes K n) (hnx1 : 1 ≤ nx.toNat) (hnx : nx.toNat ≤ 2 ^ 16)
    (hL : 0 ≤ value len.toBits) {t0 : ℝ} (ht0 : Encloses T t0) :
    SlabOK ω (value len.toBits) K.toNat n.toNat v f T
      (slabScan Float64.Trig.invPi Float64.Trig.halfPi len K n nx v f W T) := by
  set L := value len.toBits
  have inv := loop_induction (n := nx) (init := ((true, 0.0, 0.0) : Bool × Float × Float))
    (f := fun a s =>
      let X := Heat.cellI len nx a
      let B := cellBound Float64.Trig.invPi Float64.Trig.halfPi K n v f W X T
      let G := Library.Numerics.Burgers.slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T
      if s.1 && B.status == 0 && G.status == 0 then (true, fmax s.2.1 B.hi, fmax s.2.2 G.hi)
      else (false, s.2.1, s.2.2))
    (fun a s => s.1 = true → Finite s.2.1.toBits ∧ Finite s.2.2.toBits ∧ 0 ≤ value s.2.1.toBits ∧
      0 ≤ value s.2.2.toBits ∧ ∀ a' < a, ∀ x, InCell L nx.toNat a' x → ∀ t, Encloses T t →
        |rser ω K.toNat n.toNat v f x t| ≤ value s.2.1.toBits ∧
          -serD K.toNat n.toNat ω v 1 0 x t * (1 / 2) ≤ value s.2.2.toBits)
    (fun _ => ⟨zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.ge, zero_lit_value.2.ge,
      fun a' ha' => absurd ha' (Nat.not_lt_zero _)⟩)
    (fun a s ha hs' => by
      dsimp only
      by_cases hc : (s.1 && (cellBound Float64.Trig.invPi Float64.Trig.halfPi K n v f W
          (Heat.cellI len nx (UInt64.ofNat a)) T).status == 0 &&
          (Library.Numerics.Burgers.slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W
            (Heat.cellI len nx (UInt64.ofNat a)) T).status == 0) = true
      · rw [ite_eq_left hc]
        intro _
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨h1, hB⟩, hG⟩ := hc
        obtain ⟨f1, f2, n1, n2, hold⟩ := hs' h1
        have hcell : ∀ x, InCell L nx.toNat a x → Encloses (Heat.cellI len nx (UInt64.ofNat a)) x :=
          fun x hx => encloses_cellI len hnx (by rw [ofNat_toNat ha]; exact ha)
            (by rw [ofNat_toNat ha]; exact hx)
        have hw := hcell _ (inCell_left hL (by omega) a)
        obtain ⟨fB, -⟩ := cellBound_sound K n v f hW hs hB hw ht0
        obtain ⟨fG, -⟩ := slopeI_sound K n v hW hw ht0 hs hG
        obtain ⟨fm1, vm1⟩ := fmax_value f1 fB
        obtain ⟨fm2, vm2⟩ := fmax_value f2 fG
        refine ⟨fm1, fm2, by rw [vm1]; exact le_max_of_le_left n1,
          by rw [vm2]; exact le_max_of_le_left n2, fun a' ha' x hx t ht => ?_⟩
        rw [vm1, vm2]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with ha'' | rfl
        · obtain ⟨b1, b2⟩ := hold a' ha'' x hx t ht
          exact ⟨le_max_of_le_left b1, le_max_of_le_left b2⟩
        · exact ⟨le_max_of_le_right (cellBound_sound K n v f hW hs hB (hcell x hx) ht).2,
            le_max_of_le_right (slopeI_sound K n v hW (hcell x hx) ht hs hG).2⟩
      · rw [ite_eq_right hc]
        intro h
        exact absurd h (by simp))
  intro h
  obtain ⟨f1, f2, n1, n2, hall⟩ := inv h
  refine ⟨f1, f2, n1, n2, fun x hx t ht => ?_⟩
  obtain ⟨a, ha, hxa⟩ := exists_cell (N := nx.toNat) (by omega) hx.1 hx.2
  exact hall a ha x hxa t ht

/-! ### The slabs of times -/

theorem continuous_serD_x (K n : ℕ) (ω : ℝ) (c : Array Float) (p q : ℕ) (t : ℝ) :
    Continuous fun x => serD K n ω c p q x t := by
  unfold serD Library.Numerics.Burgers.cosD Library.Numerics.Burgers.sinD
    Library.Numerics.Burgers.tfac
  fun_prop

theorem continuous_rser (ω : ℝ) (K n : ℕ) (v f : Array Float) (t : ℝ) :
    Continuous fun x => rser ω K n v f x t := by
  unfold rser
  have h := continuous_serD_x K n ω
  exact ((((h v 0 1 t).add ((h v 0 0 t).mul (h v 1 0 t))).add (h v 2 0 t)).add (h v 4 0 t)).sub
    (h f 0 0 t)

theorem rser_eq (L : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    rser (omega L) K n v f x t = serD K n (omega L) v 0 1 x t +
      tpoly K n L v x t * serD K n (omega L) v 1 0 x t + serD K n (omega L) v 2 0 x t +
        serD K n (omega L) v 4 0 x t - tpoly K n L f x t := by
  unfold rser
  rw [serD_zero, serD_zero]

theorem quarter_value : value (0.25 : Float).toBits = 1 / 4 := by
  have hb : (0.25 : Float).toBits = 0x3FD0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FD0000000000000 = 2 ^ 1072 := by decide +kernel
  simp only [hb, value, hs]; push_cast; norm_num

/-- What the scan over the first `j` slabs establishes: finite, nonnegative values; the residual
and slope bounds on the slabs scanned; and the error bound up to the end of slab `j`. -/
def OuterOK (L T : ℝ) (K n : ℕ) (v f u0 : Array Float) (N j : ℕ)
    (s : Bool × Float × Float × Float) : Prop :=
  s.1 = true → Finite s.2.1.toBits ∧ Finite s.2.2.1.toBits ∧ Finite s.2.2.2.toBits ∧
    0 ≤ value s.2.1.toBits ∧ 0 ≤ value s.2.2.1.toBits ∧ 0 ≤ value s.2.2.2.toBits ∧
    (∀ t, (∃ j' < j, InCell T N j' t) →
      ∫ x in (0 : ℝ)..L, rser (omega L) K n v f x t ^ 2 ≤ value s.2.2.1.toBits ^ 2) ∧
    (∀ t, (∃ j' < j, InCell T N j' t) → ∀ x ∈ Icc 0 L,
      -serD K n (omega L) v 1 0 x t * (1 / 2) ≤ value s.2.2.2.toBits) ∧
    ∀ u, IsKSSolution L T (tpoly K n L f) (tpoly0 K L u0) u →
      ∀ t ∈ Icc 0 (gridPt T N j),
        Real.sqrt (∫ x in (0 : ℝ)..L, (tpoly K n L v x t - u x t) ^ 2) ≤ value s.2.1.toBits

/-- The facts on the input that the scans need. -/
structure Setup (len horizon : Float) (K n nx nt : UInt64) : Prop where
  sizes : Sizes K n
  nx1 : 1 ≤ nx.toNat
  nx2 : nx.toNat ≤ 2 ^ 16
  nt1 : 1 ≤ nt.toNat
  nt2 : nt.toNat ≤ 2 ^ 16
  len0 : 0 < value len.toBits
  hor0 : 0 < value horizon.toBits

theorem slabStep_good (len horizon : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (hset : Setup len horizon K n nx nt) {W sq D : Interval}
    (hW : Encloses W (omega (value len.toBits))) (hsq : Encloses sq (Real.sqrt (value len.toBits)))
    (hD : Encloses D (value horizon.toBits / nt.toNat)) {j : ℕ} (hj : j < nt.toNat)
    {s : Bool × Float × Float × Float}
    (hs : OuterOK (value len.toBits) (value horizon.toBits) K.toNat n.toNat v f u0 nt.toNat j s) :
    OuterOK (value len.toBits) (value horizon.toBits) K.toNat n.toNat v f u0 nt.toNat (j + 1)
      (slabStep Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable len K n nx v f W sq D
        (Heat.cellI horizon nt (UInt64.ofNat j)) s) := by
  set L := value len.toBits
  set T := value horizon.toBits
  have hL := hset.len0
  have hT := hset.hor0
  have hNpos : (0 : ℝ) < nt.toNat := by exact_mod_cast (show 0 < nt.toNat by have := hset.nt1; omega)
  set Tj := Heat.cellI horizon nt (UInt64.ofNat j)
  have hTj : ∀ t, InCell T nt.toNat j t → Encloses Tj t := fun t ht =>
    encloses_cellI horizon hset.nt2 (by rw [ofNat_toNat hj]; exact hj)
      (by rw [ofNat_toNat hj]; exact ht)
  have hw := inCell_left hT.le (N := nt.toNat) (by have := hset.nt1; omega) j
  have hsc := slabScan_good len K n nx v f hW hset.sizes hset.nx1 hset.nx2 hL.le (hTj _ hw)
  unfold slabStep
  dsimp only
  set sc := slabScan Float64.Trig.invPi Float64.Trig.halfPi len K n nx v f W Tj
  set R := mul sq (point sc.2.1)
  set lam := add (point sc.2.2) (point 0.25)
  set E := expIWith Float64.Exp.expTable (mul lam D)
  set Q := add (mul E (point s.2.1)) (div (mul R (sub E (point 1.0))) lam)
  by_cases hc : (s.1 && sc.1 && R.status == 0 && E.status == 0 && Q.status == 0) = true
  · rw [ite_eq_left hc]
    intro _
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, hRs⟩, hEs⟩, hQs⟩ := hc
    obtain ⟨fQ, fR, fG, nQ, nR, nG, oldR, oldG, oldE⟩ := hs h1
    obtain ⟨fε, fγ, nε, nγ, hall⟩ := hsc h2
    set ε := value sc.2.1.toBits
    set γ := value sc.2.2.toBits
    set Δ := T / nt.toNat
    have hΔ : 0 < Δ := div_pos hT hNpos
    have hΛ : 0 < γ + 1 / 4 := by linarith
    -- the residual bound of the slab
    have eR : Encloses R (Real.sqrt L * ε) := encloses_mul hsq (Heat.encloses_point sc.2.1)
    obtain ⟨-, -, fRhi, -, hRhi⟩ := eR hRs
    have hRr : 0 ≤ Real.sqrt L * ε := mul_nonneg (Real.sqrt_nonneg _) nε
    -- the rate and the factor `exp ((γ + 1/4) Δ)`
    have elam : Encloses lam (γ + 1 / 4) := by
      have := encloses_add (Heat.encloses_point sc.2.2) (Heat.encloses_point 0.25)
      rwa [quarter_value] at this
    have eE : Encloses E (Real.exp ((γ + 1 / 4) * Δ)) := encloses_expI (encloses_mul elam hD)
    have hE1 : 1 ≤ Real.exp ((γ + 1 / 4) * Δ) := Real.one_le_exp (mul_nonneg hΛ.le hΔ.le)
    -- the new error bound
    have eQ : Encloses Q (Real.exp ((γ + 1 / 4) * Δ) * value s.2.1.toBits +
        Real.sqrt L * ε * (Real.exp ((γ + 1 / 4) * Δ) - 1) / (γ + 1 / 4)) :=
      encloses_add (encloses_mul eE (Heat.encloses_point s.2.1))
        (encloses_div (encloses_mul eR (encloses_sub eE encloses_one)) elam)
    clear_value Q
    obtain ⟨-, -, fQhi, -, hQhi⟩ := eQ hQs
    have hgrow : 0 ≤ Real.sqrt L * ε * (Real.exp ((γ + 1 / 4) * Δ) - 1) / (γ + 1 / 4) :=
      div_nonneg (mul_nonneg hRr (by linarith)) hΛ.le
    have hQmono : value s.2.1.toBits ≤ value Q.hi.toBits := by
      have := mul_le_mul_of_nonneg_right hE1 nQ
      linarith
    obtain ⟨fR', vR'⟩ := fmax_value fR fRhi
    obtain ⟨fG', vG'⟩ := fmax_value fG fγ
    refine ⟨fQhi, fR', fG', nQ.trans hQmono, by rw [vR']; exact le_max_of_le_left nR,
      by rw [vG']; exact le_max_of_le_left nG, ?_, ?_, ?_⟩
    · -- residual bounds
      intro t ⟨j', hj', ht⟩
      rw [vR']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'' | rfl
      · exact (oldR t ⟨j', hj'', ht⟩).trans (pow_le_pow_left₀ nR (le_max_left _ _) 2)
      · have hint := integral_sq_le hL.le (continuous_rser (omega L) K.toNat n.toNat v f t)
          fun x hx => (hall x hx t (hTj t ht)).1
        refine hint.trans ?_
        have : L * ε ^ 2 = (Real.sqrt L * ε) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hL.le]
        rw [this]
        exact pow_le_pow_left₀ hRr (hRhi.trans (le_max_right _ _)) 2
    · -- slope bounds
      intro t ⟨j', hj', ht⟩ x hx
      rw [vG']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'' | rfl
      · exact (oldG t ⟨j', hj'', ht⟩ x hx).trans (le_max_left _ _)
      · exact (hall x hx t (hTj t ht)).2.trans (le_max_right _ _)
    · -- the error bound
      intro u hu t ht
      by_cases htj : t ≤ gridPt T nt.toNat j
      · exact (oldE u hu t ⟨ht.1, htj⟩).trans hQmono
      · push Not at htj
        have hslab := ks_slab (L := L) (T := T) hu
          (smooth4_tpoly K.toNat n.toNat L T v) (periodic_tpoly K.toNat n.toNat hL.ne' T v)
          (a := gridPt T nt.toNat j) (b := gridPt T nt.toNat (j + 1)) (γ := γ)
          (R := Real.sqrt L * ε) (by unfold gridPt; positivity)
          (by unfold gridPt; rw [div_le_iff₀ hNpos]; push_cast
              have : ((j : ℝ) + 1) ≤ nt.toNat := by exact_mod_cast hj
              nlinarith)
          nγ hRr
          (fun x hx t' ht' => by
            have := (hall x hx t' (hTj t' ⟨ht'.1.le, ht'.2.le⟩)).2
            linarith)
          (fun t' ht' => by
            have hint := integral_sq_le hL.le (continuous_rser (omega L) K.toNat n.toNat v f t')
              fun x hx => (hall x hx t' (hTj t' ⟨ht'.1.le, ht'.2.le⟩)).1
            have e1 : ∀ x, serD K.toNat n.toNat (omega L) v 0 1 x t' +
                tpoly K.toNat n.toNat L v x t' * serD K.toNat n.toNat (omega L) v 1 0 x t' +
                serD K.toNat n.toNat (omega L) v 2 0 x t' +
                serD K.toNat n.toNat (omega L) v 4 0 x t' - tpoly K.toNat n.toNat L f x t' =
                rser (omega L) K.toNat n.toNat v f x t' := fun x => (rser_eq L _ _ v f x t').symm
            simp_rw [e1]
            refine hint.trans (le_of_eq ?_)
            rw [mul_pow, Real.sq_sqrt hL.le])
          hL.le t ⟨htj.le, ht.2⟩
        refine hslab.trans ?_
        have hτ1 : t - gridPt T nt.toNat j ≤ Δ := by
          have := gridPt_succ T (N := nt.toNat) (by have := hset.nt1; omega) j
          linarith [ht.2]
        have hstart := oldE u hu (gridPt T nt.toNat j) ⟨by unfold gridPt; positivity, le_rfl⟩
        set τ := t - gridPt T nt.toNat j
        have he : Real.exp ((γ + 1 / 4) * τ) ≤ Real.exp ((γ + 1 / 4) * Δ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ1 hΛ.le)
        have hpos := Real.exp_pos ((γ + 1 / 4) * τ)
        have a1 := mul_le_mul he hstart (Real.sqrt_nonneg _) (by linarith)
        have a2 : Real.sqrt L * ε * (Real.exp ((γ + 1 / 4) * τ) - 1) / (γ + 1 / 4) ≤
            Real.sqrt L * ε * (Real.exp ((γ + 1 / 4) * Δ) - 1) / (γ + 1 / 4) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hRr) hΛ.le
        linarith
  · rw [ite_eq_right hc]
    intro h
    exact absurd h (by simp)

theorem slabLoop_good (len horizon : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (hset : Setup len horizon K n nx nt) {W sq D Q0 : Interval}
    (hW : Encloses W (omega (value len.toBits))) (hsq : Encloses sq (Real.sqrt (value len.toBits)))
    (hD : Encloses D (value horizon.toBits / nt.toNat)) (hQ0 : Q0 = mul sq (Burgers.initialSum K n v u0)) :
    OuterOK (value len.toBits) (value horizon.toBits) K.toNat n.toNat v f u0 nt.toNat nt.toNat
      (slabLoop Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable len horizon K n nx nt
        v f W sq D Q0) := by
  unfold slabLoop
  refine loop_induction (P := fun j s => OuterOK (value len.toBits) (value horizon.toBits)
    K.toNat n.toNat v f u0 nt.toNat j s) ?_ ?_
  · intro h
    have hQs : Q0.status = 0 := by simpa using h
    obtain ⟨fQ, nQ, hQ⟩ := initial_error K n v u0 hset.len0.le hset.sizes hsq hQ0 hQs
    refine ⟨fQ, zero_lit_value.1, zero_lit_value.1, nQ, zero_lit_value.2.ge, zero_lit_value.2.ge,
      fun t ⟨j', hj', _⟩ => absurd hj' (Nat.not_lt_zero _),
      fun t ⟨j', hj', _⟩ => absurd hj' (Nat.not_lt_zero _), fun u hu t ht => ?_⟩
    have ht0 : t = 0 := by
      have : gridPt (value horizon.toBits) nt.toNat 0 = 0 := by simp [gridPt]
      rw [this] at ht; exact le_antisymm ht.2 ht.1
    subst ht0
    obtain ⟨-, -, -, -, -, -, -, -, hu0⟩ := hu
    simp_rw [hu0]
    exact (Real.sqrt_le_sqrt hQ).trans (Real.sqrt_sq nQ).le
  · intro j s hj hs
    exact slabStep_good len horizon K n nx nt v f u0 hset hW hsq hD hj hs

/-- The flag of the scan over the slabs starts as the acceptance of `Q0` and never changes from
false to true. -/
theorem slabLoop_flag (len horizon : Float) (K n nx nt : UInt64) (v f : Array Float)
    (W sq D Q0 : Interval)
    (h : (slabLoop Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable len horizon K n nx
      nt v f W sq D Q0).1 = true) : Q0.status = 0 := by
  have := loop_induction (n := nt) (init := ((Q0.status == 0, Q0.hi, 0.0, 0.0) :
      Bool × Float × Float × Float))
    (f := fun j s => slabStep Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable len
      K n nx v f W sq D (Heat.cellI horizon nt j) s)
    (fun _ s => s.1 = true → Q0.status = 0) (fun h => by simpa using h)
    (fun j s _ ih h' => by
      unfold slabStep at h'
      dsimp only at h'
      split at h'
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        exact ih hc.1.1.1.1
      · exact absurd h' (by simp))
  exact this h

/-! ### The input check -/

theorem valid_iff (len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (hv : v.size < 2 ^ 64) (hf : f.size < 2 ^ 64) (hu : u0.size < 2 ^ 64) :
    valid len horizon tol K n nx nt v f u0 = true ↔
      Valid len horizon tol K n nx nt v f u0 := by
  unfold valid Valid
  simp only [Bool.and_eq_true, and_assoc]
  simp only [word_le_iff, one_toNat, limit_toNat, limit12_toNat]
  constructor
  · rintro ⟨h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩
    have f2 := (finite_iff _).mp h2
    have f3 := (finite_iff _).mp h3
    exact ⟨f2, f3, (finite_iff _).mp h4,
      (pos_iff f2).mp (of_decide_eq_true h6), (pos_iff f3).mp (of_decide_eq_true h7), h8, h9,
      h10, h11, h12, h13, h14, h15, (size2_iff v K n hv h9 h11).mp h16,
      (size2_iff f K n hf h9 h11).mp h17, (size1_iff u0 K hu h9).mp h18,
      (allFinite_iff v hv).mp h19, (allFinite_iff f hf).mp h20, (allFinite_iff u0 hu).mp h21⟩
  · rintro ⟨h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩
    exact ⟨(finite_iff _).mpr h2, (finite_iff _).mpr h3, (finite_iff _).mpr h4,
      decide_eq_true ((pos_iff h2).mpr h6), decide_eq_true ((pos_iff h3).mpr h7), h8, h9, h10,
      h11, h12, h13, h14, h15, (size2_iff v K n hv h9 h11).mpr h16,
      (size2_iff f K n hf h9 h11).mpr h17, (size1_iff u0 K hu h9).mpr h18,
      (allFinite_iff v hv).mpr h19, (allFinite_iff f hf).mpr h20, (allFinite_iff u0 hu).mpr h21⟩

/-! ### The checker -/

/-- **The checker's soundness.**  `ksCheck` meets `Certifies` on all arguments whose arrays have
fewer than `2^64` elements. -/
theorem ksCheck_sound (len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (hv : v.size < 2 ^ 64) (hf : f.size < 2 ^ 64) (hu : u0.size < 2 ^ 64) :
    Certifies len horizon tol K n nx nt v f u0 (ksCheck len horizon tol K n nx nt v f u0) := by
  have hiff := valid_iff len horizon tol K n nx nt v f u0 hv hf hu
  unfold Certifies ksCheck ksCheckWith
  by_cases hval : valid len horizon tol K n nx nt v f u0 = true
  · have hV := hiff.mp hval
    obtain ⟨fL, fT, ftol, pL, pT, K1, K2, n1, n2, nx1, nx2, nt1, nt2, -, -, -, -, -, -⟩ := hV
    have hset : Setup len horizon K n nx nt :=
      ⟨⟨K1, K2, n1, n2⟩, nx1, nx2, nt1, nt2, pL, pT⟩
    rw [ite_eq_left hval]
    dsimp only
    have hW := encloses_omega len
    have hsq := encloses_sqrt (Heat.encloses_point len)
    have hD := encloses_div (Heat.encloses_point horizon) (encloses_nat (k := nt) (by omega))
    have hout := slabLoop_good len horizon K n nx nt v f u0 hset hW hsq hD rfl
    have hflag := slabLoop_flag len horizon K n nx nt v f (div (mul (point 2.0) piI) (point len))
      (sqrt (point len)) (div (point horizon) (point nt.toFloat))
      (mul (sqrt (point len)) (Burgers.initialSum K n v u0))
    generalize slabLoop Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable len horizon K
      n nx nt v f (div (mul (point 2.0) piI) (point len)) (sqrt (point len))
      (div (point horizon) (point nt.toFloat)) (mul (sqrt (point len)) (Burgers.initialSum K n v u0)) = s
      at hout hflag ⊢
    set L := value len.toBits
    set T := value horizon.toBits
    by_cases hs1 : s.1 = true
    · rw [ite_eq_left hs1]
      obtain ⟨fQ, fR, fG, nQ, nR, nG, hR, hG, hE⟩ := hout hs1
      obtain ⟨fQ0, nQ0, hQ0⟩ := initial_error K n v u0 pL.le ⟨K1, K2, n1, n2⟩ hsq rfl (hflag hs1)
      have hNpos : 0 < nt.toNat := by omega
      have hgN : gridPt T nt.toNat nt.toNat = T := by
        unfold gridPt; field_simp
      have hbounds : Bounds L T K.toNat n.toNat v f u0 (value s.2.2.1.toBits)
          (value (mul (sqrt (point len)) (Burgers.initialSum K n v u0)).hi.toBits)
          (value s.2.2.2.toBits) (value s.2.1.toBits) := by
        refine ⟨⟨nR, fun t ht => ?_⟩, ⟨nQ0, hQ0⟩, ⟨nG, fun x hx t ht => ?_⟩, nQ,
          fun u hu' t ht => ?_⟩
        · obtain ⟨j', hj', hjt⟩ := exists_cell (N := nt.toNat) hNpos ht.1 ht.2
          have := hR t ⟨j', hj', hjt⟩
          simp_rw [residual_eq]
          exact this
        · obtain ⟨j', hj', hjt⟩ := exists_cell (N := nt.toNat) hNpos ht.1 ht.2
          have := hG t ⟨j', hj', hjt⟩ x hx
          have hd : deriv (fun y => tpoly K.toNat n.toNat L v y t) x =
              serD K.toNat n.toNat (omega L) v 1 0 x t := by
            have e : (fun y => tpoly K.toNat n.toNat L v y t) =
                fun y => serD K.toNat n.toNat (omega L) v 0 0 y t :=
              funext fun y => (serD_zero K.toNat n.toNat L v y t).symm
            rw [e]
            exact (hasDerivAt_serD_x _ _ _ v 0 0 x t).deriv
          rw [hd]
          linarith
        · have h := hE u hu' t ⟨ht.1, by rw [hgN]; exact ht.2⟩
          have hx : 0 ≤ ∫ x in (0 : ℝ)..L, (tpoly K.toNat n.toNat L v x t - u x t) ^ 2 :=
            intervalIntegral.integral_nonneg pL.le fun x _ => sq_nonneg _
          calc ∫ x in (0 : ℝ)..L, (tpoly K.toNat n.toNat L v x t - u x t) ^ 2 =
              Real.sqrt (∫ x in (0 : ℝ)..L, (tpoly K.toNat n.toNat L v x t - u x t) ^ 2) ^ 2 :=
                (Real.sq_sqrt hx).symm
            _ ≤ value s.2.1.toBits ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      by_cases htol : s.2.1 ≤ tol
      · rw [ite_eq_left htol]
        exact ⟨Or.inl rfl, ⟨fun h => by simp at h, fun h => absurd (hiff.mp hval) h⟩,
          fun _ => ⟨fR, fQ0, fG, fQ, hbounds⟩, fun _ => (le_iff_value fQ ftol).mp htol,
          fun h => by simp at h⟩
      · rw [ite_eq_right htol]
        exact ⟨Or.inr (Or.inr (Or.inl rfl)),
          ⟨fun h => by simp at h, fun h => absurd (hiff.mp hval) h⟩,
          fun _ => ⟨fR, fQ0, fG, fQ, hbounds⟩, fun h => by simp at h,
          fun _ => lt_of_not_ge fun h => htol ((le_iff_value fQ ftol).mpr h)⟩
    · rw [ite_eq_right hs1]
      exact ⟨Or.inr (Or.inr (Or.inr rfl)),
        ⟨fun h => by simp at h, fun h => absurd (hiff.mp hval) h⟩,
        fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  · rw [ite_eq_right hval]
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ h => hval (hiff.mpr h), fun _ => rfl⟩,
      fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩

end Library.Numerics.KuramotoSivashinsky
