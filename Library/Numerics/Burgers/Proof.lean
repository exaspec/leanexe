module

public import Library.Numerics.Burgers.Enclose
public import Library.Numerics.Heat.Proof
public import Library.Numerics.Interval.Elementary.ExpLogProof

@[expose] public section

/-!
The soundness of `burgersCheck`.  `cellBound_sound` bounds the residual on a cell by its
mean-value form from the center of the cell, with one mean value theorem in `x` and one in `t`;
`slabScan_good` shows that the scan of one slab bounds `|r|` and `-v_x / 2` at every point of
one period; `initial_error` bounds the initial error from the coefficients; and the scan over the
slabs applies `burgers_slab` to each slab, with `exp(γ Δ)` enclosed by the interval library's
exponential.
-/

namespace Library.Numerics.Burgers

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds Library.Numerics.Heat LeanExe.Dialect Set
open MeasureTheory intervalIntegral

set_option exponentiation.threshold 4096

/-- The mean value theorem in either order of the ends. -/
theorem exists_mvt {g g' : ℝ → ℝ} (hd : ∀ y, HasDerivAt g (g' y) y) (a b : ℝ) :
    ∃ ξ ∈ uIcc a b, g b - g a = g' ξ * (b - a) := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope g g' h hc.continuousOn fun y _ => hd y
    refine ⟨ξ, by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
    rw [he]; field_simp [sub_ne_zero.mpr h.ne']
  · exact ⟨a, by simp, by ring⟩
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope g g' h hc.continuousOn fun y _ => hd y
    refine ⟨ξ, by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hξ, ?_⟩
    rw [he]; field_simp [sub_ne_zero.mpr h.ne']; ring

/-- A point between two points of an accepted interval with finite ends lies in it. -/
theorem encloses_between {X : Interval} (hX : X.status = 0) (hlo : Finite X.lo.toBits)
    (hhi : Finite X.hi.toBits) {a b y : ℝ} (ha : value X.lo.toBits ≤ a ∧ a ≤ value X.hi.toBits)
    (hb : value X.lo.toBits ≤ b ∧ b ≤ value X.hi.toBits) (hy : y ∈ uIcc a b) : Encloses X y :=
  fun _ => ⟨hX, hlo, hhi, le_trans (le_min ha.1 hb.1) hy.1, le_trans hy.2 (max_le ha.2 hb.2)⟩

/-- **The cell bound.**  An accepted `cellBound` bounds `|r|` at every point of the cell. -/
theorem cellBound_sound (nu : Float) (K n : UInt64) (v f : Array Float) {W X T : Interval}
    {ω : ℝ} (hW : Encloses W ω) (hs : Sizes K n)
    (hB : (cellBounds Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W X T).1.status = 0)
    {x t : ℝ} (hx : Encloses X x) (ht : Encloses T t) :
    Finite (cellBounds Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W X T).1.hi.toBits ∧
      |rser (value nu.toBits) ω K.toNat n.toNat v f x t| ≤
        value (cellBounds Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W X T).1.hi.toBits := by
  simp only [cellBounds, cellBound] at hB ⊢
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
    set R := rser (value nu.toBits) ω K.toNat n.toNat v f
    obtain ⟨ξ, hξ, hmx⟩ := exists_mvt (g := fun y => R y t)
      (fun y => hasDerivAt_rser_x _ _ _ _ v f y t) xc x
    obtain ⟨τ, hτ, hmt⟩ := exists_mvt (g := fun s => R xc s)
      (fun s => hasDerivAt_rser_t _ _ _ _ v f xc s) tc t
    have hξX := encloses_between hXs hXlo hXhi ⟨cx1, cx2⟩ ⟨hx1, hx2⟩ hξ
    have hτT := encloses_between hTs hTlo hThi ⟨ct1, ct2⟩ ⟨ht1, ht2⟩ hτ
    have hxcX := encloses_between hXs hXlo hXhi ⟨cx1, cx2⟩ ⟨cx1, cx2⟩ (left_mem_uIcc)
    have e0 := residualI_encloses nu K n v f hW (Heat.encloses_point (Polynomial.center X))
      (Heat.encloses_point (Polynomial.center T)) hs
    have eX := residualXI_encloses nu K n v f hW hξX (fun _ => ⟨hTs, hTlo, hThi, ht1, ht2⟩) hs
    have eT := residualTI_encloses nu K n v f hW hxcX hτT hs
    have eB := encloses_add (encloses_abs e0) (encloses_add
      (encloses_mul (Heat.encloses_point (reach X (Polynomial.center X)).value) (encloses_abs eX))
      (encloses_mul (Heat.encloses_point (reach T (Polynomial.center T)).value) (encloses_abs eT)))
    obtain ⟨-, -, hBhi, -, hle⟩ := eB hB
    refine ⟨hBhi, ?_⟩
    have hdx := hρx x hx1 hx2
    have hdt := hρt t ht1 ht2
    have hsplit : R x t = R xc tc + rxser (value nu.toBits) ω K.toNat n.toNat v f ξ t * (x - xc) +
        rtser (value nu.toBits) ω K.toNat n.toNat v f xc τ * (t - tc) := by
      linarith
    rw [hsplit]
    refine (abs_add_three _ _ _).trans (le_trans ?_ hle)
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul_of_nonneg_left hdx (abs_nonneg
      (rxser (value nu.toBits) ω K.toNat n.toNat v f ξ t))
    have a2 := mul_le_mul_of_nonneg_left hdt (abs_nonneg
      (rtser (value nu.toBits) ω K.toNat n.toNat v f xc τ))
    linarith
  · rw [ite_eq_right hc] at hB
    exact absurd hB (by decide)

/-- An accepted slope interval bounds `-v_x / 2` at every point of the cell, and its upper end is
finite. -/
theorem slopeI_sound (K n : UInt64) (v : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n)
    (hG : (slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T).status = 0) :
    Finite (slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T).hi.toBits ∧
      -serD K.toNat n.toNat ω v 1 0 x t * (1 / 2) ≤
        value (slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T).hi.toBits := by
  obtain ⟨-, -, hf, -, hle⟩ := slopeI_encloses K n v hW hX hT hs hG
  exact ⟨hf, hle⟩

/-! ### One slab -/

/-- What the scan of one slab establishes: finite, nonnegative maxima that bound `|r|` and
`-v_x / 2` at every point of `[0, L]` and every time that `T` encloses. -/
def SlabOK (ν ω L : ℝ) (K n : ℕ) (v f : Array Float) (T : Interval) (s : Bool × Float × Float) :
    Prop :=
  s.1 = true → Finite s.2.1.toBits ∧ Finite s.2.2.toBits ∧ 0 ≤ value s.2.1.toBits ∧
    0 ≤ value s.2.2.toBits ∧ ∀ x ∈ Icc 0 L, ∀ t, Encloses T t →
      |rser ν ω K n v f x t| ≤ value s.2.1.toBits ∧
        -serD K n ω v 1 0 x t * (1 / 2) ≤ value s.2.2.toBits

theorem slabScan_good (nu len : Float) (K n nx : UInt64) (v f : Array Float) {W T : Interval}
    {ω : ℝ} (hW : Encloses W ω) (hs : Sizes K n) (hnx1 : 1 ≤ nx.toNat) (hnx : nx.toNat ≤ 2 ^ 16)
    (hL : 0 ≤ value len.toBits) {t0 : ℝ} (ht0 : Encloses T t0) :
    SlabOK (value nu.toBits) ω (value len.toBits) K.toNat n.toNat v f T
      (slabScan Float64.Trig.invPi Float64.Trig.halfPi nu len K n nx v f W T) := by
  set L := value len.toBits
  set ν := value nu.toBits
  have inv := loop_induction (n := nx) (init := ((true, 0.0, 0.0) : Bool × Float × Float))
    (f := fun a s =>
      let X := Heat.cellI len nx a
      let B := (cellBounds Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W X T).1
      let G := slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W X T
      if s.1 && B.status == 0 && G.status == 0 then (true, fmax s.2.1 B.hi, fmax s.2.2 G.hi)
      else (false, s.2.1, s.2.2))
    (fun a s => s.1 = true → Finite s.2.1.toBits ∧ Finite s.2.2.toBits ∧ 0 ≤ value s.2.1.toBits ∧
      0 ≤ value s.2.2.toBits ∧ ∀ a' < a, ∀ x, InCell L nx.toNat a' x → ∀ t, Encloses T t →
        |rser ν ω K.toNat n.toNat v f x t| ≤ value s.2.1.toBits ∧
          -serD K.toNat n.toNat ω v 1 0 x t * (1 / 2) ≤ value s.2.2.toBits)
    (fun _ => ⟨zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.ge, zero_lit_value.2.ge,
      fun a' ha' => absurd ha' (Nat.not_lt_zero _)⟩)
    (fun a s ha hs' => by
      dsimp only
      by_cases hc : (s.1 && (cellBounds Float64.Trig.invPi Float64.Trig.halfPi nu K n v f W
          (Heat.cellI len nx (UInt64.ofNat a)) T).1.status == 0 &&
          (slopeI Float64.Trig.invPi Float64.Trig.halfPi K n v W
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
        obtain ⟨fB, -⟩ := cellBound_sound nu K n v f hW hs hB hw ht0
        obtain ⟨fG, -⟩ := slopeI_sound K n v hW hw ht0 hs hG
        obtain ⟨fm1, vm1⟩ := fmax_value f1 fB
        obtain ⟨fm2, vm2⟩ := fmax_value f2 fG
        refine ⟨fm1, fm2, by rw [vm1]; exact le_max_of_le_left n1,
          by rw [vm2]; exact le_max_of_le_left n2, fun a' ha' x hx t ht => ?_⟩
        rw [vm1, vm2]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha' with ha'' | rfl
        · obtain ⟨b1, b2⟩ := hold a' ha'' x hx t ht
          exact ⟨le_max_of_le_left b1, le_max_of_le_left b2⟩
        · exact ⟨le_max_of_le_right (cellBound_sound nu K n v f hW hs hB (hcell x hx) ht).2,
            le_max_of_le_right (slopeI_sound K n v hW (hcell x hx) ht hs hG).2⟩
      · rw [ite_eq_right hc]
        intro h
        exact absurd h (by simp))
  intro h
  obtain ⟨f1, f2, n1, n2, hall⟩ := inv h
  refine ⟨f1, f2, n1, n2, fun x hx t ht => ?_⟩
  obtain ⟨a, ha, hxa⟩ := exists_cell (N := nx.toNat) (by omega) hx.1 hx.2
  exact hall a ha x hxa t ht

/-! ### The initial error -/

theorem tpoly_zero (K n : ℕ) (hn : 1 ≤ n) (L : ℝ) (c : Array Float) (x : ℝ) :
    tpoly K n L c x 0 = ∑ k ∈ Finset.range K, (cv c (2 * k * n) * Real.cos (k * omega L * x) +
      cv c ((2 * k + 1) * n) * Real.sin (k * omega L * x)) := by
  unfold tpoly cv
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp

/-- The initial error at every point is at most the sum of the magnitudes of the coefficients'
differences. -/
theorem initial_pointwise (K n : ℕ) (hn : 1 ≤ n) (L : ℝ) (v u0 : Array Float) (x : ℝ) :
    |tpoly K n L v x 0 - tpoly0 K L u0 x| ≤ ∑ k ∈ Finset.range K,
      (|cv v (2 * k * n) - cv u0 (2 * k)| + |cv v ((2 * k + 1) * n) - cv u0 (2 * k + 1)|) := by
  rw [tpoly_zero K n hn, tpoly0, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  unfold cv
  have e : value v[2 * k * n]!.toBits * Real.cos (k * omega L * x) +
      value v[(2 * k + 1) * n]!.toBits * Real.sin (k * omega L * x) -
      (value u0[2 * k]!.toBits * Real.cos (k * omega L * x) +
        value u0[2 * k + 1]!.toBits * Real.sin (k * omega L * x)) =
      (value v[2 * k * n]!.toBits - value u0[2 * k]!.toBits) * Real.cos (k * omega L * x) +
        (value v[(2 * k + 1) * n]!.toBits - value u0[2 * k + 1]!.toBits) *
          Real.sin (k * omega L * x) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- `∫₀ᴸ g² ≤ L S²` for `|g| ≤ S` on `[0, L]`. -/
theorem integral_sq_le {g : ℝ → ℝ} {L S : ℝ} (hL : 0 ≤ L) (hg : Continuous g)
    (hb : ∀ x ∈ Icc 0 L, |g x| ≤ S) : ∫ x in (0 : ℝ)..L, g x ^ 2 ≤ L * S ^ 2 := by
  have hg2 : Continuous fun x => g x ^ 2 := by fun_prop
  have h := intervalIntegral.integral_mono_on hL (hg2.intervalIntegrable 0 L)
    (intervalIntegrable_const (μ := volume) (c := S ^ 2)) fun x hx => by
      have := hb x hx
      nlinarith [abs_nonneg (g x), sq_abs (g x)]
  simpa [mul_comm] using h

theorem index_facts {K n : UInt64} (hs : Sizes K n) {m : ℕ} (hm : m < K.toNat) :
    (2 * UInt64.ofNat m).toNat = 2 * m ∧ (2 * UInt64.ofNat m + 1).toNat = 2 * m + 1 ∧
      (2 * UInt64.ofNat m * n).toNat = 2 * m * n.toNat ∧
      ((2 * UInt64.ofNat m + 1) * n).toNat = (2 * m + 1) * n.toNat := by
  have hk : (UInt64.ofNat m).toNat = m := ofNat_toNat hm
  have hK := hs.K2
  have hN := hs.n2
  have h2 : (2 * UInt64.ofNat m).toNat = 2 * m := by
    rw [UInt64.toNat_mul, hk]; exact Nat.mod_eq_of_lt (by simp; omega)
  have h21 : (2 * UInt64.ofNat m + 1).toNat = 2 * m + 1 := by
    rw [UInt64.toNat_add, h2]; exact Nat.mod_eq_of_lt (by simp; omega)
  have hmn : 2 * m * n.toNat ≤ 2 ^ 13 * 2 ^ 12 := Nat.mul_le_mul (by omega) hN
  have hmn1 : (2 * m + 1) * n.toNat ≤ 2 ^ 13 * 2 ^ 12 := Nat.mul_le_mul (by omega) hN
  refine ⟨h2, h21, ?_, ?_⟩
  · rw [UInt64.toNat_mul, h2]; exact Nat.mod_eq_of_lt (by omega)
  · rw [UInt64.toNat_mul, h21]; exact Nat.mod_eq_of_lt (by omega)

/-- The sum of the initial differences' magnitudes. -/
noncomputable def initSum (K n : ℕ) (v u0 : Array Float) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (|cv v (2 * k * n) - cv u0 (2 * k)| +
    |cv v ((2 * k + 1) * n) - cv u0 (2 * k + 1)|)

theorem initialSum_encloses (K n : UInt64) (v u0 : Array Float) (hs : Sizes K n) :
    Encloses (initialSum K n v u0) (initSum K.toNat n.toNat v u0 K.toNat) := by
  unfold initialSum
  refine loop_induction (n := K) (init := point 0.0)
    (f := fun k acc => add acc (add (abs (sub (point v[(2 * k * n).toNat]!)
      (point u0[(2 * k).toNat]!))) (abs (sub (point v[((2 * k + 1) * n).toNat]!)
      (point u0[(2 * k + 1).toNat]!)))))
    (P := fun m s => Encloses s (initSum K.toNat n.toNat v u0 m)) ?_ ?_
  · simpa [initSum] using encloses_zero
  · intro m s hm hs'
    obtain ⟨h2, h21, h3, h4⟩ := index_facts hs hm
    have e := encloses_add hs' (encloses_add
      (encloses_abs (encloses_sub (Heat.encloses_point v[(2 * UInt64.ofNat m * n).toNat]!)
        (Heat.encloses_point u0[(2 * UInt64.ofNat m).toNat]!)))
      (encloses_abs (encloses_sub (Heat.encloses_point v[((2 * UInt64.ofNat m + 1) * n).toNat]!)
        (Heat.encloses_point u0[(2 * UInt64.ofNat m + 1).toNat]!))))
    have hr : initSum K.toNat n.toNat v u0 (m + 1) = initSum K.toNat n.toNat v u0 m +
        (|value v[(2 * UInt64.ofNat m * n).toNat]!.toBits -
            value u0[(2 * UInt64.ofNat m).toNat]!.toBits| +
          |value v[((2 * UInt64.ofNat m + 1) * n).toNat]!.toBits -
            value u0[(2 * UInt64.ofNat m + 1).toNat]!.toBits|) := by
      unfold initSum cv
      rw [Finset.sum_range_succ, h2, h21, h3, h4]
    rw [hr]
    exact e

/-! ### The slabs of times -/

theorem continuous_serD_x (K n : ℕ) (ω : ℝ) (c : Array Float) (p q : ℕ) (t : ℝ) :
    Continuous fun x => serD K n ω c p q x t := by
  unfold serD cosD sinD tfac
  fun_prop

theorem continuous_rser (ν ω : ℝ) (K n : ℕ) (v f : Array Float) (t : ℝ) :
    Continuous fun x => rser ν ω K n v f x t := by
  unfold rser
  have h := continuous_serD_x K n ω
  exact (((h v 0 1 t).add ((h v 0 0 t).mul (h v 1 0 t))).sub (continuous_const.mul (h v 2 0 t))).sub
    (h f 0 0 t)

theorem rser_eq (ν L : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    rser ν (omega L) K n v f x t = serD K n (omega L) v 0 1 x t +
      tpoly K n L v x t * serD K n (omega L) v 1 0 x t - ν * serD K n (omega L) v 2 0 x t -
        tpoly K n L f x t := by
  unfold rser
  rw [serD_zero, serD_zero]

/-- What the scan over the first `j` slabs establishes: finite, nonnegative values; the residual
and slope bounds on the slabs scanned; and the error bound up to the end of slab `j`. -/
def OuterOK (ν L T : ℝ) (K n : ℕ) (v f u0 : Array Float) (N j : ℕ)
    (s : Bool × Float × Float × Float) : Prop :=
  s.1 = true → Finite s.2.1.toBits ∧ Finite s.2.2.1.toBits ∧ Finite s.2.2.2.toBits ∧
    0 ≤ value s.2.1.toBits ∧ 0 ≤ value s.2.2.1.toBits ∧ 0 ≤ value s.2.2.2.toBits ∧
    (∀ t, (∃ j' < j, InCell T N j' t) →
      ∫ x in (0 : ℝ)..L, rser ν (omega L) K n v f x t ^ 2 ≤ value s.2.2.1.toBits ^ 2) ∧
    (∀ t, (∃ j' < j, InCell T N j' t) → ∀ x ∈ Icc 0 L,
      -serD K n (omega L) v 1 0 x t * (1 / 2) ≤ value s.2.2.2.toBits) ∧
    ∀ u, IsBurgersSolution ν L T (tpoly K n L f) (tpoly0 K L u0) u →
      ∀ t ∈ Icc 0 (gridPt T N j),
        Real.sqrt (∫ x in (0 : ℝ)..L, (tpoly K n L v x t - u x t) ^ 2) ≤ value s.2.1.toBits

/-- The facts on the input that the scans need. -/
structure Setup (nu len horizon : Float) (K n nx nt : UInt64) : Prop where
  sizes : Sizes K n
  nx1 : 1 ≤ nx.toNat
  nx2 : nx.toNat ≤ 2 ^ 16
  nt1 : 1 ≤ nt.toNat
  nt2 : nt.toNat ≤ 2 ^ 16
  nu0 : 0 ≤ value nu.toBits
  len0 : 0 < value len.toBits
  hor0 : 0 < value horizon.toBits

theorem gridPt_succ (T : ℝ) {N : ℕ} (_hN : 0 < N) (j : ℕ) :
    gridPt T N (j + 1) - gridPt T N j = T / N := by
  unfold gridPt; push_cast; ring

theorem slabStep_good (nu len horizon : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (hset : Setup nu len horizon K n nx nt) {W sq D : Interval}
    (hW : Encloses W (omega (value len.toBits))) (hsq : Encloses sq (Real.sqrt (value len.toBits)))
    (hD : Encloses D (value horizon.toBits / nt.toNat)) {j : ℕ} (hj : j < nt.toNat)
    {s : Bool × Float × Float × Float}
    (hs : OuterOK (value nu.toBits) (value len.toBits) (value horizon.toBits) K.toNat n.toNat v f
      u0 nt.toNat j s) :
    OuterOK (value nu.toBits) (value len.toBits) (value horizon.toBits) K.toNat n.toNat v f u0
      nt.toNat (j + 1) (slabStep Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable nu len
        K n nx v f W sq D
        (Heat.cellI horizon nt (UInt64.ofNat j)) s) := by
  set ν := value nu.toBits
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
  have hsc := slabScan_good nu len K n nx v f hW hset.sizes hset.nx1 hset.nx2 hL.le (hTj _ hw)
  unfold slabStep
  dsimp only
  set sc := slabScan Float64.Trig.invPi Float64.Trig.halfPi nu len K n nx v f W Tj
  set R := mul sq (point sc.2.1)
  set E := expIWith Float64.Exp.expTable (mul (point sc.2.2) D)
  set Q := mul E (add (point s.2.1) (mul R D))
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
    -- the residual bound of the slab
    have eR := encloses_mul hsq (Heat.encloses_point sc.2.1)
    obtain ⟨-, -, fRhi, -, hRhi⟩ := eR hRs
    have hRr : 0 ≤ Real.sqrt L * ε := mul_nonneg (Real.sqrt_nonneg _) nε
    -- the factor `exp (γ Δ)`
    have eE : Encloses E (Real.exp (γ * Δ)) :=
      encloses_expI (encloses_mul (Heat.encloses_point sc.2.2) hD)
    have hexp : ∀ τ, τ ≤ Δ → Real.exp (γ * τ) ≤ Real.exp (γ * Δ) := fun τ h1 =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 nγ)
    have hE1 : 1 ≤ Real.exp (γ * Δ) := Real.one_le_exp (mul_nonneg nγ hΔ.le)
    -- the new error bound
    have eQ := encloses_mul eE (encloses_add (Heat.encloses_point s.2.1) (encloses_mul eR hD))
    obtain ⟨-, -, fQhi, -, hQhi⟩ := eQ hQs
    have hQmono : value s.2.1.toBits ≤ value Q.hi.toBits := by
      have := mul_le_mul hE1 (le_add_of_nonneg_right (mul_nonneg hRr hΔ.le)) nQ (by linarith)
      linarith
    obtain ⟨fR', vR'⟩ := fmax_value fR fRhi
    obtain ⟨fG', vG'⟩ := fmax_value fG fγ
    have hRhi0 : 0 ≤ value R.hi.toBits := hRr.trans hRhi
    refine ⟨fQhi, fR', fG', nQ.trans hQmono, by rw [vR']; exact le_max_of_le_left nR,
      by rw [vG']; exact le_max_of_le_left nG, ?_, ?_, ?_⟩
    · -- residual bounds
      intro t ⟨j', hj', ht⟩
      rw [vR']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'' | rfl
      · exact (oldR t ⟨j', hj'', ht⟩).trans (pow_le_pow_left₀ nR (le_max_left _ _) 2)
      · have hint := integral_sq_le hL.le (continuous_rser ν (omega L) K.toNat n.toNat v f t)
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
        have ha := hset.nu0
        have hslab := burgers_slab (ν := ν) (L := L) (T := T) hset.nu0 hu
          (smooth_tpoly K.toNat n.toNat L T v) (periodic_tpoly K.toNat n.toNat hL.ne' T v)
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
            have hint := integral_sq_le hL.le (continuous_rser ν (omega L) K.toNat n.toNat v f t')
              fun x hx => (hall x hx t' (hTj t' ⟨ht'.1.le, ht'.2.le⟩)).1
            have e1 : ∀ x, serD K.toNat n.toNat (omega L) v 0 1 x t' +
                tpoly K.toNat n.toNat L v x t' * serD K.toNat n.toNat (omega L) v 1 0 x t' -
                ν * serD K.toNat n.toNat (omega L) v 2 0 x t' - tpoly K.toNat n.toNat L f x t' =
                rser ν (omega L) K.toNat n.toNat v f x t' := fun x => (rser_eq ν L _ _ v f x t').symm
            simp_rw [e1]
            refine hint.trans (le_of_eq ?_)
            rw [mul_pow, Real.sq_sqrt hL.le])
          hL.le t ⟨htj.le, ht.2⟩
        refine hslab.trans ?_
        have hτ0 : 0 ≤ t - gridPt T nt.toNat j := by linarith
        have hτ1 : t - gridPt T nt.toNat j ≤ Δ := by
          have := gridPt_succ T (N := nt.toNat) (by have := hset.nt1; omega) j
          linarith [ht.2]
        have hstart := oldE u hu (gridPt T nt.toNat j) ⟨by unfold gridPt; positivity, le_rfl⟩
        calc Real.exp (γ * (t - gridPt T nt.toNat j)) * (Real.sqrt (∫ x in (0 : ℝ)..L,
              (tpoly K.toNat n.toNat L v x (gridPt T nt.toNat j) -
                u x (gridPt T nt.toNat j)) ^ 2) + Real.sqrt L * ε * (t - gridPt T nt.toNat j))
            ≤ Real.exp (γ * Δ) * (value s.2.1.toBits + Real.sqrt L * ε * Δ) := by
              refine mul_le_mul (hexp _ hτ1) ?_ (by positivity) (by linarith)
              have := mul_le_mul_of_nonneg_left hτ1 hRr
              linarith
          _ ≤ value Q.hi.toBits := hQhi
  · rw [ite_eq_right hc]
    intro h
    exact absurd h (by simp)

/-- The initial error bound at time 0. -/
theorem initial_error (K n : UInt64) (v u0 : Array Float) {L : ℝ} (hL : 0 ≤ L) (hs : Sizes K n)
    {Q0 sq : Interval} (hsq : Encloses sq (Real.sqrt L))
    (hQ0 : Q0 = mul sq (initialSum K n v u0)) (hQs : Q0.status = 0) :
    Finite Q0.hi.toBits ∧ 0 ≤ value Q0.hi.toBits ∧
      ∫ x in (0 : ℝ)..L, (tpoly K.toNat n.toNat L v x 0 - tpoly0 K.toNat L u0 x) ^ 2 ≤
        value Q0.hi.toBits ^ 2 := by
  have e := encloses_mul hsq (initialSum_encloses K n v u0 hs)
  rw [← hQ0] at e
  obtain ⟨-, -, fhi, -, hhi⟩ := e hQs
  have hS0 : 0 ≤ initSum K.toNat n.toNat v u0 K.toNat :=
    Finset.sum_nonneg fun k _ => by positivity
  have hP0 : 0 ≤ Real.sqrt L * initSum K.toNat n.toNat v u0 K.toNat :=
    mul_nonneg (Real.sqrt_nonneg _) hS0
  refine ⟨fhi, hP0.trans hhi, ?_⟩
  have hint := integral_sq_le hL (g := fun x => tpoly K.toNat n.toNat L v x 0 - tpoly0 K.toNat L u0 x)
    (by
      have h1 : Continuous fun x => tpoly K.toNat n.toNat L v x 0 := by
        unfold tpoly; fun_prop
      have h2 : Continuous fun x => tpoly0 K.toNat L u0 x := by
        unfold tpoly0; fun_prop
      exact h1.sub h2)
    fun x _ => initial_pointwise K.toNat n.toNat hs.n1 L v u0 x
  rw [show (∑ k ∈ Finset.range K.toNat, (|cv v (2 * k * n.toNat) - cv u0 (2 * k)| +
      |cv v ((2 * k + 1) * n.toNat) - cv u0 (2 * k + 1)|)) = initSum K.toNat n.toNat v u0 K.toNat
      from rfl] at hint
  refine hint.trans ?_
  have : L * initSum K.toNat n.toNat v u0 K.toNat ^ 2 =
      (Real.sqrt L * initSum K.toNat n.toNat v u0 K.toNat) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL]
  rw [this]
  exact pow_le_pow_left₀ hP0 hhi 2

theorem slabLoop_good (nu len horizon : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (hset : Setup nu len horizon K n nx nt) {W sq D Q0 : Interval}
    (hW : Encloses W (omega (value len.toBits))) (hsq : Encloses sq (Real.sqrt (value len.toBits)))
    (hD : Encloses D (value horizon.toBits / nt.toNat)) (hQ0 : Q0 = mul sq (initialSum K n v u0)) :
    OuterOK (value nu.toBits) (value len.toBits) (value horizon.toBits) K.toNat n.toNat v f u0
      nt.toNat nt.toNat
      (slabLoop Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable nu len horizon K n nx
        nt v f W sq D Q0) := by
  unfold slabLoop
  refine loop_induction (P := fun j s => OuterOK (value nu.toBits) (value len.toBits)
    (value horizon.toBits) K.toNat n.toNat v f u0 nt.toNat j s) ?_ ?_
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
    obtain ⟨-, -, -, -, -, -, hu0⟩ := hu
    simp_rw [hu0]
    exact (Real.sqrt_le_sqrt hQ).trans (Real.sqrt_sq nQ).le
  · intro j s hj hs
    exact slabStep_good nu len horizon K n nx nt v f u0 hset hW hsq hD hj hs

/-- The flag of the scan over the slabs starts as the acceptance of `Q0` and never changes from
false to true. -/
theorem slabLoop_flag (nu len horizon : Float) (K n nx nt : UInt64) (v f : Array Float)
    (W sq D Q0 : Interval)
    (h : (slabLoop Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable nu len horizon K n
      nx nt v f W sq D
      Q0).1 = true) : Q0.status = 0 := by
  have := loop_induction (n := nt) (init := ((Q0.status == 0, Q0.hi, 0.0, 0.0) :
      Bool × Float × Float × Float))
    (f := fun j s => slabStep Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable nu len
      K n nx v f W sq D
      (Heat.cellI horizon nt j) s)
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

theorem size2_iff (xs : Array Float) (K n : UInt64) (h : xs.size < 2 ^ 64)
    (hK : K.toNat ≤ 2 ^ 12) (hn : n.toNat ≤ 2 ^ 12) :
    (xs.size.toUInt64 == 2 * K * n) = true ↔ xs.size = 2 * K.toNat * n.toNat := by
  have h2K : (2 * K).toNat = 2 * K.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by simp; omega)
  have hmn : 2 * K.toNat * n.toNat ≤ 2 ^ 13 * 2 ^ 12 := Nat.mul_le_mul (by omega) hn
  rw [beq_iff_eq, ← UInt64.toNat_inj, size_toUInt64 xs h, UInt64.toNat_mul, h2K,
    Nat.mod_eq_of_lt (by omega)]

theorem size1_iff (xs : Array Float) (K : UInt64) (h : xs.size < 2 ^ 64)
    (hK : K.toNat ≤ 2 ^ 12) : (xs.size.toUInt64 == 2 * K) = true ↔ xs.size = 2 * K.toNat := by
  have h2K : (2 * K).toNat = 2 * K.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [beq_iff_eq, ← UInt64.toNat_inj, size_toUInt64 xs h, h2K]

theorem limit12_toNat : (4096 : UInt64).toNat = 2 ^ 12 := rfl

theorem valid_iff (nu len horizon tol : Float) (K n nx nt : UInt64) (v f u0 : Array Float)
    (hv : v.size < 2 ^ 64) (hf : f.size < 2 ^ 64) (hu : u0.size < 2 ^ 64) :
    valid nu len horizon tol K n nx nt v f u0 = true ↔
      Valid nu len horizon tol K n nx nt v f u0 := by
  unfold valid Valid
  simp only [Bool.ite_eq_true_distrib, Bool.false_eq_true, ite_false_right, Bool.and_eq_true, and_assoc]
  simp only [word_le_iff, one_toNat, limit_toNat, limit12_toNat]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩
    have f1 := (finite_iff _).mp h1
    have f2 := (finite_iff _).mp h2
    have f3 := (finite_iff _).mp h3
    exact ⟨f1, f2, f3, (finite_iff _).mp h4, (pos_iff f1).mp (of_decide_eq_true h5),
      (pos_iff f2).mp (of_decide_eq_true h6), (pos_iff f3).mp (of_decide_eq_true h7), h8, h9,
      h10, h11, h12, h13, h14, h15, (size2_iff v K n hv h9 h11).mp h16,
      (size2_iff f K n hf h9 h11).mp h17, (size1_iff u0 K hu h9).mp h18,
      (allFinite_iff v hv).mp h19, (allFinite_iff f hf).mp h20, (allFinite_iff u0 hu).mp h21⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21⟩
    exact ⟨(finite_iff _).mpr h1, (finite_iff _).mpr h2, (finite_iff _).mpr h3,
      (finite_iff _).mpr h4, decide_eq_true ((pos_iff h1).mpr h5),
      decide_eq_true ((pos_iff h2).mpr h6), decide_eq_true ((pos_iff h3).mpr h7), h8, h9, h10,
      h11, h12, h13, h14, h15, (size2_iff v K n hv h9 h11).mpr h16,
      (size2_iff f K n hf h9 h11).mpr h17, (size1_iff u0 K hu h9).mpr h18,
      (allFinite_iff v hv).mpr h19, (allFinite_iff f hf).mpr h20, (allFinite_iff u0 hu).mpr h21⟩

/-! ### The checker -/

/-- **The checker's soundness.**  `burgersCheck` meets `Certifies` on all arguments whose arrays
have fewer than `2^64` elements. -/
theorem burgersCheck_sound (nu len horizon tol : Float) (K n nx nt : UInt64)
    (v f u0 : Array Float) (hv : v.size < 2 ^ 64) (hf : f.size < 2 ^ 64)
    (hu : u0.size < 2 ^ 64) :
    Certifies nu len horizon tol K n nx nt v f u0
      (burgersCheck nu len horizon tol K n nx nt v f u0) := by
  have hiff := valid_iff nu len horizon tol K n nx nt v f u0 hv hf hu
  unfold Certifies burgersCheck burgersCheckWith
  by_cases hval : valid nu len horizon tol K n nx nt v f u0 = true
  · have hV := hiff.mp hval
    obtain ⟨fν, fL, fT, ftol, pν, pL, pT, K1, K2, n1, n2, nx1, nx2, nt1, nt2, -, -, -, -, -, -⟩ :=
      hV
    have hset : Setup nu len horizon K n nx nt :=
      ⟨⟨K1, K2, n1, n2⟩, nx1, nx2, nt1, nt2, pν.le, pL, pT⟩
    rw [ite_eq_left hval]
    dsimp only
    have hW := encloses_omega len
    have hsq := encloses_sqrt (Heat.encloses_point len)
    have hD := encloses_div (Heat.encloses_point horizon) (encloses_nat (k := nt) (by omega))
    have hout := slabLoop_good nu len horizon K n nx nt v f u0 hset hW hsq hD rfl
    have hflag := slabLoop_flag nu len horizon K n nx nt v f (div (mul (point 2.0) piI) (point len))
      (sqrt (point len)) (div (point horizon) (point nt.toFloat))
      (mul (sqrt (point len)) (initialSum K n v u0))
    generalize slabLoop Float64.Trig.invPi Float64.Trig.halfPi Float64.Exp.expTable nu len horizon K
      n nx nt v f
      (div (mul (point 2.0) piI) (point len)) (sqrt (point len))
      (div (point horizon) (point nt.toFloat)) (mul (sqrt (point len)) (initialSum K n v u0)) = s
      at hout hflag ⊢
    set ν := value nu.toBits
    set L := value len.toBits
    set T := value horizon.toBits
    by_cases hs1 : s.1 = true
    · rw [ite_eq_left hs1]
      obtain ⟨fQ, fR, fG, nQ, nR, nG, hR, hG, hE⟩ := hout hs1
      obtain ⟨fQ0, nQ0, hQ0⟩ := initial_error K n v u0 pL.le ⟨K1, K2, n1, n2⟩ hsq rfl (hflag hs1)
      have hNpos : 0 < nt.toNat := by omega
      have hgN : gridPt T nt.toNat nt.toNat = T := by
        unfold gridPt; field_simp
      have hbounds : Bounds ν L T K.toNat n.toNat v f u0 (value s.2.2.1.toBits)
          (value (mul (sqrt (point len)) (initialSum K n v u0)).hi.toBits)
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

end Library.Numerics.Burgers
