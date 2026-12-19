module

public import Library.Numerics.Fourier.Fno.LayerProof

@[expose] public section

/-!
Bounds of accepted jets for the acceptance theorem.  Each lemma states that an operation on jets of
moderate magnitude is accepted and gives a bound of its result's magnitude: `jetAdd_small` from the
distance clause of the jet family's `JetAddSpec`, `jetTanh_small` from the bounds of the jet
family's tanh jet, and `affineCell_small` from the acceptance and distance clauses of the jet
family's `JetAffineSpec` with the affine family's `abs_affLower_le`.  `accum_le` bounds a sum of
terms that is rounded outward at each step.
-/

set_option exponentiation.threshold 4096

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Polynomial (Bounded Bounded.mono add_bounded sub_bounded mul_bounded
  point_bounded)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64 ofNat_toNat vec magnitude)
open Library.Numerics.LinearAlgebra.Interval.Affine (mat affLower affUpper)
open Library.Numerics.Fourier.Layer (cellAt jetTanh_valid)

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) h

theorem small_mono {J : Jet2} {B B' : ℝ} (h : Small J B) (hB : B ≤ B') : Small J B' :=
  fun I hI => ⟨(h I hI).1, (h I hI).2.trans hB⟩

theorem mag_le_of_bounded {I : Interval} {B : ℝ} (h : Bounded I B) : mag I ≤ B :=
  max_le h.2.2.2.1 h.2.2.2.2

theorem small_of {J : Jet2} {B : ℝ} (hv : JetValid J) (h0 : mag J.val ≤ B) (h1 : mag J.d1 ≤ B)
    (h2 : mag J.d2 ≤ B) : Small J B := by
  intro I hI
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl
  · exact ⟨hv.1, h0⟩
  · exact ⟨hv.2.1, h1⟩
  · exact ⟨hv.2.2, h2⟩

theorem mag_nonneg (I : Interval) : 0 ≤ mag I := (abs_nonneg _).trans (le_max_left _ _)

theorem small_nonneg {J : Jet2} {B : ℝ} (h : Small J B) : 0 ≤ B :=
  (mag_nonneg _).trans (h J.val (by simp)).2

/-! ### Sums -/

/-- A sum of two jets of magnitudes at most `a` and `b`, each at most `2^880`, is accepted, and its
magnitude is at most `(a + b)(1 + 2^-50) + 2^-1074`. -/
theorem jetAdd_small {A B : Jet2} {a b : ℝ} (hA : Small A a) (hB : Small B b) (ha : a ≤ 2 ^ 880)
    (hb : b ≤ 2 ^ 880) : Small (jetAdd A B) ((a + b) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 1074) := by
  obtain ⟨-, -, hT, hS⟩ := jetAdd_sound A B
  have h888 : (2 : ℝ) ^ 880 ≤ 2 ^ 888 := two_pow_le (by norm_num)
  have hacc := hS (small_mono hA (ha.trans h888)) (small_mono hB (hb.trans h888))
  obtain ⟨-, -, -, hnear⟩ := hT hacc
  have hv := jetAdd_valid hacc
  have ha0 := small_nonneg hA
  have hb0 := small_nonneg hB
  have hδ : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by positivity
  generalize (1 : ℝ) / 2 ^ 1074 = δ at hnear hδ ⊢
  have one : ∀ (X Y Z : Interval), mag X ≤ a → mag Y ≤ b →
      Near Z (lo X + lo Y) (hi X + hi Y) ((mag X + mag Y) / 2 ^ 51 + δ) →
      mag Z ≤ (a + b) * (1 + 1 / 2 ^ 50) + δ := by
    rintro X Y Z hX hY ⟨-, -, nl, nh⟩
    have lX := (le_max_left _ _).trans hX
    have hX' := (le_max_right _ _).trans hX
    have lY := (le_max_left _ _).trans hY
    have hY' := (le_max_right _ _).trans hY
    have e1 : (mag X + mag Y) / 2 ^ 51 ≤ (a + b) / 2 ^ 50 := by
      have : mag X + mag Y ≤ a + b := add_le_add hX hY
      have : (mag X + mag Y) / 2 ^ 51 ≤ (a + b) / 2 ^ 51 :=
        div_le_div_of_nonneg_right this (by norm_num)
      have : (a + b) / 2 ^ 51 ≤ (a + b) / 2 ^ 50 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
      linarith
    have e2 : (a + b) * (1 + 1 / 2 ^ 50) = (a + b) + (a + b) / 2 ^ 50 := by ring
    apply max_le
    · have := abs_sub_abs_le_abs_sub (lo Z) (lo X + lo Y)
      have := abs_add_le (lo X) (lo Y)
      linarith
    · have := abs_sub_abs_le_abs_sub (hi Z) (hi X + hi Y)
      have := abs_add_le (hi X) (hi Y)
      linarith
  have hA0 := (hA A.val (by simp)).2
  have hA1 := (hA A.d1 (by simp)).2
  have hA2 := (hA A.d2 (by simp)).2
  have hB0 := (hB B.val (by simp)).2
  have hB1 := (hB B.d1 (by simp)).2
  have hB2 := (hB B.d2 (by simp)).2
  exact small_of hv (one _ _ _ hA0 hB0 (hnear (A.val, B.val, (jetAdd A B).val) (by simp)))
    (one _ _ _ hA1 hB1 (hnear (A.d1, B.d1, (jetAdd A B).d1) (by simp)))
    (one _ _ _ hA2 hB2 (hnear (A.d2, B.d2, (jetAdd A B).d2) (by simp)))

/-- A sum of `j` terms of magnitude at most `T`, rounded outward at each step, stays below
`2 j T + j`. -/
theorem accum_le {T acc acc' : ℝ} {j : ℕ} (hT : 0 ≤ T) (hj : j ≤ 2 ^ 40)
    (h : acc ≤ 2 * j * T + j) (h' : acc' ≤ (acc + T) * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 1074) :
    acc' ≤ 2 * ((j + 1 : ℕ) : ℝ) * T + ((j + 1 : ℕ) : ℝ) := by
  have hj' : (j : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  have h1 : (acc + T) * (1 / 2 ^ 50) ≤ (2 * j * T + j + T) * (1 / 2 ^ 50) :=
    mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
  have h2 : (2 * j * T + j + T) * (1 / 2 ^ 50) ≤ T + 1 / 2 := by
    have : (2 * j + 1) * T ≤ 2 ^ 50 * T := by nlinarith
    have : (j : ℝ) * (1 / 2 ^ 50) ≤ 1 / 2 ^ 10 := by
      rw [show (1 : ℝ) / 2 ^ 10 = 2 ^ 40 * (1 / 2 ^ 50) by norm_num]
      exact mul_le_mul_of_nonneg_right hj' (by norm_num)
    nlinarith
  have h3 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by simpa using two_pow_le (a := 1) (b := 1074) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1074 = δ at h' h3
  nlinarith

/-! ### tanh -/

theorem tanh_poly {M : ℝ} (h1 : 1 ≤ M) :
    (1 : ℝ) ≤ 2 ^ 8 * M ^ 2 ∧ 2 * (1 * M) + 1 ≤ 2 ^ 8 * M ^ 2 ∧
      2 * (1 * (2 * (M + (2 * ((2 * (1 + 1) + 1) * (2 * (M * M) + 1)) + 1)) + 1)) + 1 ≤
        2 ^ 8 * M ^ 2 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The bound of a tanh jet from bounds of its three intervals, stated for variable intervals so
that the projections of `jetTanhOf` reduce without unfolding its arguments. -/
theorem jetTanhOf_small_of {y s : Interval} {Z : Jet2} {B : ℝ} (hv : JetValid (jetTanhOf y s Z))
    (h0 : mag y ≤ B) (h1 : mag (mul s Z.d1) ≤ B)
    (h2 : mag (mul s (sub Z.d2 (mul (add y y) (Interval.sq Z.d1)))) ≤ B) :
    Small (jetTanhOf y s Z) B :=
  small_of hv h0 h1 h2

/-- The tanh of a jet of magnitude at most `M`, with `1 ≤ M ≤ 2^200`, is accepted, and its
magnitude is at most `2^8 M^2`. -/
theorem jetTanh_small {Z : Jet2} {M : ℝ} (hZ : Small Z M) (h1 : 1 ≤ M) (hM : M ≤ 2 ^ 200) :
    Small (jetTanh Z) (2 ^ 8 * M ^ 2) := by
  have hZ' := small_mono hZ hM
  obtain ⟨Bv, B1, B2⟩ := hZ.bounded
  obtain ⟨sv, fvl, fvh, hord⟩ := hZ.valid.1
  have hok : jetOk Z = true := (jetOk_iff Z).mpr hZ.valid.wellFormed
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
  have hp1 : Bounded (point 1.0) 1 := by
    have := point_bounded one_value.1
    rwa [one_value.2, abs_one] at this
  have hs0 := bsub hp1 hsq (by norm_num)
  have cs0 : Contains (sub (point 1.0) (sq (tanhVal Z.val)))
      (1 - Real.tanh (lo Z.val) * Real.tanh (lo Z.val)) :=
    encloses_sub encloses_one (encloses_sq (fun _ => cy)) hs0.1
  have hs : Bounded (tanhSlope (tanhVal Z.val)) 1 :=
    clamp_bounded cs0 zero_lit_value.1 one_value.1
      (by rw [zero_lit_value.2]; linarith [tanh_sq_le_one (lo Z.val)])
      (by rw [one_value.2]; linarith [mul_self_nonneg (Real.tanh (lo Z.val))])
      (by rw [zero_lit_value.2]; norm_num) (by rw [one_value.2]; norm_num)
  have hM2 : M * M ≤ 2 ^ 400 := by
    have : M * M ≤ 2 ^ 200 * 2 ^ 200 := mul_le_mul hM hM (by linarith) (by positivity)
    rwa [← pow_add] at this
  have hM4 : M ≤ 2 ^ 400 := hM.trans (two_pow_le (by norm_num))
  have hd1 := bmul hs B1 (by linarith)
  have esq : Interval.sq Z.d1 = mul (Interval.abs Z.d1) (Interval.abs Z.d1) := rfl
  have hq : Bounded (Interval.sq Z.d1) (2 * (M * M) + 1) := by
    rw [esq]; exact bmul (abs_bounded B1) (abs_bounded B1) (by linarith)
  have hyy := badd hy hy (by linarith)
  have hr := bmul hyy hq (by nlinarith)
  have ht2 := bsub B2 hr (by nlinarith)
  have hd2 := bmul hs ht2 (by nlinarith)
  have hacc : Accepted (jetTanh Z) := by
    rw [jetTanh_eq_of Z hok]; exact ⟨hy.1, hd1.1, hd2.1⟩
  have hv := jetTanh_valid hZ.valid hacc
  rw [jetTanh_eq_of Z hok] at hv ⊢
  obtain ⟨p0, p1, p2⟩ := tanh_poly h1
  exact jetTanhOf_small_of hv ((mag_le_of_bounded hy).trans p0)
    ((mag_le_of_bounded hd1).trans p1) ((mag_le_of_bounded hd2).trans p2)

/-! ### One row of the affine map -/

/-- An end within `(k + 1) (E / 2^49 + 2^-1071)` of an exact end of magnitude at most `E ≤ X`, for
`k ≤ 256`, is at most `2 X + 1` in magnitude. -/
theorem end_le {v e E X : ℝ} {k : ℕ} (hk : k ≤ 256) (hE : E ≤ X) (he : |e| ≤ E)
    (h : |v - e| ≤ (k + 1) * (E / 2 ^ 49 + 1 / 2 ^ 1071)) : |v| ≤ 2 * X + 1 := by
  have hk' : (k : ℝ) + 1 ≤ 257 := by exact_mod_cast (show k + 1 ≤ 257 by omega)
  have hE0 : 0 ≤ E := (abs_nonneg e).trans he
  have hδ : (0 : ℝ) ≤ 1 / 2 ^ 1071 := by positivity
  have hδ1 : (257 : ℝ) * (1 / 2 ^ 1071) ≤ 1 := by norm_num
  generalize (1 : ℝ) / 2 ^ 1071 = δ at h hδ hδ1
  have h1 : ((k : ℝ) + 1) * (E / 2 ^ 49 + δ) ≤ 257 * (E / 2 ^ 49 + δ) :=
    mul_le_mul_of_nonneg_right hk' (by positivity)
  have := abs_sub_abs_le_abs_sub v e
  nlinarith

/-- An affine row on jets of magnitude at most `M`, with weights and bias at most `B`, is accepted,
and its magnitude is at most `2 (cin B M + B) + 1`. -/
theorem affineCell_small {P vlo vhi d1lo d1hi d2lo d2hi : Array Float}
    {off cin cout n c i : UInt64} (hcin : cin.toNat ≤ 256) (hcout : cout.toNat ≤ 256)
    (hn : n.toNat ≤ 2 ^ 20) (hc : c.toNat < cout.toNat) (hi : i.toNat < n.toNat)
    (hoff : off.toNat ≤ 2 ^ 40) (hPs : off.toNat + cout.toNat * cin.toNat + cout.toNat ≤ P.size)
    (hfin : ∀ j < P.size, Finite P[j]!.toBits) {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ j < P.size, |value P[j]!.toBits| ≤ B)
    (hz : ∀ j < cin.toNat, Small (cellAt vlo vhi d1lo d1hi d2lo d2hi (j * n.toNat + i.toNat)) M)
    (hBM : cin.toNat * B * M + B ≤ 2 ^ 880) :
    Small (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i)
      (2 * (cin.toNat * B * M + B) + 1) := by
  have hb1 : ∀ v : Float, (LeanExe.build (1 : UInt64) fun _ => v).size = 1 := fun v => by
    rw [LeanExe.Dialect.build_size]; rfl
  have hbc : ∀ f : UInt64 → Float, (LeanExe.build cin f).size = cin.toNat := fun f => by
    rw [LeanExe.Dialect.build_size]
  have hg : ∀ (f : UInt64 → Float) (j : ℕ), j < cin.toNat →
      (LeanExe.build cin f)[j]! = f (UInt64.ofNat j) := fun f j hj =>
    LeanExe.Dialect.build_get hj
  have hidx : ∀ j < cin.toNat, (UInt64.ofNat j * n + i).toNat = j * n.toNat + i.toNat :=
    fun j hj => by
      have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
      have m1 : j * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul (by omega) hn
      rw [toNat_mul_add (by rw [hj']; omega), hj']
  have hwidx : ∀ j < cin.toNat, (off + c * cin + UInt64.ofNat j).toNat =
      off.toNat + c.toNat * cin.toNat + j := fun j hj => by
    have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have m1 : c.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul (by omega) hcin
    rw [toNat_add_mul_add (by rw [hj']; omega), hj']
  have hbidx : (off + cout * cin + c).toNat = off.toNat + cout.toNat * cin.toNat + c.toNat := by
    have m1 : cout.toNat * cin.toNat ≤ 256 * 256 := Nat.mul_le_mul hcout hcin
    rw [toNat_add_mul_add (by omega)]
  have hwin : ∀ j < cin.toNat, off.toNat + c.toNat * cin.toNat + j < P.size := fun j hj => by
    have : c.toNat * cin.toNat + cin.toNat ≤ cout.toNat * cin.toNat := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    omega
  have hbin : off.toNat + cout.toNat * cin.toNat + c.toNat < P.size := by omega
  set Wr := LeanExe.build cin fun j => P[(off + c * cin + j).toNat]! with hWr
  set br := LeanExe.build (1 : UInt64) fun _ => P[(off + cout * cin + c).toNat]! with hbr
  set V := fun (A : Array Float) => LeanExe.build cin fun j => A[(j * n + i).toNat]! with hV
  set Aff := jetAffine Wr br (V vlo) (V vhi) (V d1lo) (V d1hi) (V d2lo) (V d2hi) 1 cin with hAff
  have eW : ∀ j < cin.toNat, Wr[j]! = P[off.toNat + c.toNat * cin.toNat + j]! := fun j hj => by
    rw [hWr, hg _ _ hj, hwidx _ hj]
  have eV : ∀ (A : Array Float) (j : ℕ), j < cin.toNat → (V A)[j]! = A[j * n.toNat + i.toNat]! :=
    fun A j hj => by simp only [hV]; rw [hg _ _ hj, hidx _ hj]
  have eb : br[0]! = P[off.toNat + cout.toNat * cin.toNat + c.toNat]! := by
    rw [hbr, LeanExe.Dialect.build_get (by norm_num), hbidx]
  -- the cells' intervals
  have cell : ∀ j < cin.toNat, ∀ I ∈ [(⟨0, vlo[j * n.toNat + i.toNat]!, vhi[j * n.toNat + i.toNat]!⟩ :
      Interval), ⟨0, d1lo[j * n.toNat + i.toNat]!, d1hi[j * n.toNat + i.toNat]!⟩,
      ⟨0, d2lo[j * n.toNat + i.toNat]!, d2hi[j * n.toNat + i.toNat]!⟩], Proper I ∧ mag I ≤ M :=
    fun j hj => hz j hj
  have cellOf : ∀ (l h : Array Float), (∀ j < cin.toNat, Proper (⟨0, l[j * n.toNat + i.toNat]!,
      h[j * n.toNat + i.toNat]!⟩ : Interval) ∧ mag (⟨0, l[j * n.toNat + i.toNat]!,
      h[j * n.toNat + i.toNat]!⟩ : Interval) ≤ M) →
      (∀ j < cin.toNat, Finite (V l)[j]!.toBits ∧ Finite (V h)[j]!.toBits ∧
        value (V l)[j]!.toBits ≤ value (V h)[j]!.toBits) ∧
      magnitude (mat 1 cin.toNat Wr ⟨0, by norm_num⟩) (vec cin.toNat (V l)) (vec cin.toNat (V h)) ≤
        cin.toNat * B * M := by
    intro l h hlh
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨⟨-, f1, f2, o⟩, -⟩ := hlh j hj
      rw [eV l j hj, eV h j hj]; exact ⟨f1, f2, o⟩
    · unfold magnitude
      have : ∀ j : Fin cin.toNat, |mat 1 cin.toNat Wr ⟨0, by norm_num⟩ j| *
          max |vec cin.toNat (V l) j| |vec cin.toNat (V h) j| ≤ B * M := fun j => by
        obtain ⟨-, hm⟩ := hlh j j.isLt
        have hw : |mat 1 cin.toNat Wr ⟨0, by norm_num⟩ j| ≤ B := by
          simp only [mat, zero_mul, zero_add]
          rw [eW j j.isLt]; exact hB _ (hwin j j.isLt)
        have hv : max |vec cin.toNat (V l) j| |vec cin.toNat (V h) j| ≤ M := by
          simp only [vec]; rw [eV l j j.isLt, eV h j j.isLt]; exact hm
        exact mul_le_mul hw hv (le_trans (abs_nonneg _) (le_max_left _ _)) hB0
      calc _ ≤ ∑ _j : Fin cin.toNat, B * M := Finset.sum_le_sum fun j _ => this j
        _ = cin.toNat * B * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨cv, mv⟩ := cellOf vlo vhi fun j hj => cell j hj _ (by simp)
  obtain ⟨c1, m1⟩ := cellOf d1lo d1hi fun j hj => cell j hj _ (by simp)
  obtain ⟨c2, m2⟩ := cellOf d2lo d2hi fun j hj => cell j hj _ (by simp)
  have fb : Finite br[0]!.toBits := by rw [eb]; exact hfin _ hbin
  have bb : |vec 1 br ⟨0, by norm_num⟩| ≤ B := by
    simp only [vec]; rw [eb]; exact hB _ hbin
  have fW : ∀ k < 1 * cin.toNat, Finite Wr[k]!.toBits := fun k hk => by
    rw [eW k (by omega)]; exact hfin _ (hwin k (by omega))
  have hvalid : ValidJetAffine Wr br (V vlo) (V vhi) (V d1lo) (V d1hi) (V d2lo) (V d2hi) 1
      cin.toNat := by
    refine ⟨⟨⟨by norm_num, by omega, by rw [hbc]; ring, hbc _, hbc _, fW, cv⟩, hb1 _,
      fun k hk => by rw [show k = 0 by omega]; exact fb⟩,
      ⟨by norm_num, by omega, by rw [hbc]; ring, hbc _, hbc _, fW, c1⟩,
      ⟨by norm_num, by omega, by rw [hbc]; ring, hbc _, hbc _, fW, c2⟩⟩
  have spec := jetAffine_sound (m := 1) (n := cin) (W := Wr) (b := br) (vlo := V vlo)
    (vhi := V vhi) (d1lo := V d1lo) (d1hi := V d1hi) (d2lo := V d2lo) (d2hi := V d2hi)
    (by rw [hbc]; omega) (by rw [hb1]; norm_num) (by rw [hbc]; omega) (by rw [hbc]; omega)
    (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega) (by rw [hbc]; omega)
  rw [← hAff, show (1 : UInt64).toNat = 1 from rfl] at spec
  obtain ⟨-, -, h0, hacc⟩ := spec
  have hX : cin.toNat * B * M + B ≤ 2 ^ 898 := hBM.trans (by norm_num)
  have hs : Aff.status = 0 := hacc hvalid fun k => by
    rw [show k = ⟨0, by norm_num⟩ from Fin.ext (by omega)]
    refine ⟨by linarith, by linarith [m1, hX, hB0], by linarith [m2, hX, hB0]⟩
  obtain ⟨-, hfin', -, hdist⟩ := h0 hs
  have hloc : affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n c i =
      jetAt Aff.vlo Aff.vhi Aff.d1lo Aff.d1hi Aff.d2lo Aff.d2hi 0 := by
    show (if Aff.status == 0 then jetAt Aff.vlo Aff.vhi Aff.d1lo Aff.d1hi Aff.d2lo Aff.d2hi 0
      else rejectedJet) = _
    rw [ite_eq_left (by simpa using hs)]
  have hv := affineCell_valid (P := P) (off := off) (cout := cout) (vlo := vlo) (vhi := vhi)
    (d1lo := d1lo) (d1hi := d1hi) (d2lo := d2lo) (d2hi := d2hi) (n := n) (c := c) (i := i) hcin
    (by rw [hloc]; exact ⟨rfl, rfl, rfl⟩)
  rw [hloc] at hv ⊢
  obtain ⟨d0l, d0h, d1l, d1h, d2l, d2h⟩ := hdist ⟨0, by norm_num⟩
  have k1 := le_of_eq (show ((cin.toNat : ℝ)) = cin.toNat from rfl)
  have aL := abs_affLower_le (mat 1 cin.toNat Wr) (vec 1 br) (vec cin.toNat (V vlo))
    (vec cin.toNat (V vhi)) ⟨0, by norm_num⟩
  have aU := abs_affUpper_le (mat 1 cin.toNat Wr) (vec 1 br) (vec cin.toNat (V vlo))
    (vec cin.toNat (V vhi)) ⟨0, by norm_num⟩
  have aL1 := abs_affLower_le (mat 1 cin.toNat Wr) 0 (vec cin.toNat (V d1lo))
    (vec cin.toNat (V d1hi)) ⟨0, by norm_num⟩
  have aU1 := abs_affUpper_le (mat 1 cin.toNat Wr) 0 (vec cin.toNat (V d1lo))
    (vec cin.toNat (V d1hi)) ⟨0, by norm_num⟩
  have aL2 := abs_affLower_le (mat 1 cin.toNat Wr) 0 (vec cin.toNat (V d2lo))
    (vec cin.toNat (V d2hi)) ⟨0, by norm_num⟩
  have aU2 := abs_affUpper_le (mat 1 cin.toNat Wr) 0 (vec cin.toNat (V d2lo))
    (vec cin.toNat (V d2hi)) ⟨0, by norm_num⟩
  simp only [Pi.zero_apply, abs_zero, add_zero] at aL1 aU1 aL2 aU2
  have X0 : 0 ≤ cin.toNat * B * M := by positivity
  have q0l := end_le (k := cin.toNat) hcin (add_le_add mv bb) aL d0l
  have q0h := end_le (k := cin.toNat) hcin (add_le_add mv bb) aU d0h
  have r1 : ∀ {v e E : ℝ}, E ≤ cin.toNat * B * M → |e| ≤ E →
      |v - e| ≤ cin.toNat * (E / 2 ^ 49 + 1 / 2 ^ 1071) →
      |v| ≤ 2 * (cin.toNat * B * M + B) + 1 := fun hE he h => by
    have := end_le (k := cin.toNat) hcin (hE.trans (le_add_of_nonneg_right hB0)) he
      (h.trans (mul_le_mul_of_nonneg_right (by linarith)
        (add_nonneg (div_nonneg ((abs_nonneg _).trans he) (by norm_num)) (by norm_num))))
    linarith
  have q1l := r1 m1 aL1 d1l
  have q1h := r1 m1 aU1 d1h
  have q2l := r1 m2 aL2 d2l
  have q2h := r1 m2 aU2 d2h
  rw [jetAt_zero] at hv ⊢
  exact small_of hv (max_le q0l q0h) (max_le q1l q1h) (max_le q2l q2h)

end Library.Numerics.Fourier.Fno
