module

public import Library.Numerics.Interval.Crown.AcceptForward
public import Library.Numerics.Interval.AffineForms.TanhProof

@[expose] public section

/-!
The acceptance of the backward steps on moderate input.  Through a map, coefficients of magnitude
at most `G` become at most `2^13 G` (`backAffine_accepts`); through tanh, with slopes of magnitude
at most 16 and intercepts at most `2^503`, at most `2^5 G` (`backTanh_accepts`); each step adds at
most `2^861` to the constant (`advance_accepts`).
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset
open scoped Matrix

set_option exponentiation.threshold 4096

/-- An accepted interval dot product of moderate magnitude has a finite upper end near the exact
one. -/
theorem dot_accepts {w lo hi : Array Float} {n : ℕ} {S : ℝ} (hs : w.size = n) (hn : n ≤ 256)
    (hv : Valid w lo hi) (hS : magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) ≤ S)
    (hS0 : S ≤ 2 ^ 880) :
    (intervalDot w lo hi).status = 0 ∧ Finite (intervalDot w lo hi).hi.toBits ∧
      Finite (intervalDot w lo hi).lo.toBits ∧
      |value (intervalDot w lo hi).hi.toBits| ≤ 2 * S + 1 ∧
      |value (intervalDot w lo hi).lo.toBits| ≤ 2 * S + 1 := by
  have hm0 : 0 ≤ magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) := by
    unfold magnitude; positivity
  obtain ⟨st, dl, dh⟩ := intervalDot_accepts (by omega) hv (hS.trans (by linarith))
  obtain ⟨-, hc⟩ := intervalDot_sound (by omega) (by rw [hv.1]; omega) (by rw [hv.2.1]; omega) st
  have hz : vec w.size lo ∈ Set.Icc (vec w.size lo) (vec w.size hi) :=
    ⟨le_refl _, fun i => ((hv.2.2 i i.isLt).2.2.2)⟩
  obtain ⟨-, fl, fh, -, -⟩ := hc _ hz
  have hn' : (w.size : ℝ) ≤ 256 := by rw [hs]; exact_mod_cast hn
  have e : (w.size : ℝ) * (magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 49 +
      1 / 2 ^ 1071) ≤ S + 1 := by
    have : (w.size : ℝ) * (magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 49 +
        1 / 2 ^ 1071) ≤ 256 * (S / 2 ^ 49 + 1 / 2 ^ 1071) := by
      apply mul_le_mul hn' _ (add_nonneg (div_nonneg hm0 (by norm_num)) (by norm_num))
        (by norm_num)
      have := div_le_div_of_nonneg_right hS (show (0 : ℝ) ≤ 2 ^ 49 by norm_num)
      linarith
    have hS0' : 0 ≤ S := hm0.trans hS
    nlinarith
  have u1 := upperEnd_abs (vec w.size w) (vec w.size lo) (vec w.size hi)
  have l1 := lowerEnd_abs (vec w.size w) (vec w.size lo) (vec w.size hi)
  have a1 := abs_sub_abs_le_abs_sub (value (intervalDot w lo hi).hi.toBits)
    (upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi))
  have a2 := abs_sub_abs_le_abs_sub (value (intervalDot w lo hi).lo.toBits)
    (lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi))
  exact ⟨st, fh, fl, by linarith, by linarith⟩

/-- The magnitude bounds of a box of finite ends in order lie in `[0, c]`. -/
theorem mags_facts {lo hi : Array Float} {n : UInt64} {c : ℝ} {j : ℕ} (hj : j < n.toNat)
    (f1 : Finite lo[j]!.toBits) (f2 : Finite hi[j]!.toBits) (le : val lo j ≤ val hi j)
    (b1 : |val lo j| ≤ c) (b2 : |val hi j| ≤ c) :
    Finite (mags lo hi n)[j]!.toBits ∧ 0 ≤ val (mags lo hi n) j ∧ val (mags lo hi n) j ≤ c := by
  unfold val at *
  unfold mags
  rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
  unfold bound
  obtain ⟨fn, vn⟩ := neg_value f1
  obtain ⟨fm, vm⟩ := fmax_value fn f2
  show Finite (fmax (-lo[j]!) hi[j]!).toBits ∧ 0 ≤ value (fmax (-lo[j]!) hi[j]!).toBits ∧
    value (fmax (-lo[j]!) hi[j]!).toBits ≤ c
  rw [vm, vn]
  have := abs_le.mp b1; have := abs_le.mp b2
  refine ⟨fm, ?_, max_le (by linarith) (by linarith)⟩
  rcases le_total 0 (value hi[j]!.toBits) with h | h
  · exact h.trans (le_max_right _ _)
  · exact (by linarith : (0 : ℝ) ≤ -value lo[j]!.toBits).trans (le_max_left _ _)

theorem ones_facts {n : UInt64} {j : ℕ} (hj : j < n.toNat) :
    Finite (LeanExe.build n fun _ => (1.0 : Float))[j]!.toBits ∧
      0 ≤ val (LeanExe.build n fun _ => (1.0 : Float)) j ∧
      val (LeanExe.build n fun _ => (1.0 : Float)) j ≤ 1 := by
  rw [ones_val hj, LeanExe.Dialect.build_get hj]
  exact ⟨one_value.1, by norm_num, le_rfl⟩

/-- **The affine step's acceptance**: coefficients at most `G` become at most `2^13 G`. -/
theorem backAffine_accepts {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) {k : ℕ} (hk : k < depth ns)
    {S : Back} {G : ℝ} (hG1 : 1 ≤ G) (hG : G ≤ 2 ^ 380) (hp : S.p.size = dim ns (k + 1))
    (hpf : ∀ i < dim ns (k + 1), Finite S.p[i]!.toBits ∧ |val S.p i| ≤ G)
    (fd : Finite S.d.toBits) (hd : |value S.d.toBits| ≤ 2 ^ 870) :
    (backAffine W b ns lo hi (UInt64.ofNat k) S).status = 0 ∧
      (∀ j < dim ns k, |val (backAffine W b ns lo hi (UInt64.ofNat k) S).p j| ≤ 2 ^ 13 * G) ∧
      |value (backAffine W b ns lo hi (UInt64.ofNat k) S).d.toBits| ≤
        |value S.d.toBits| + 2 ^ 861 := by
  have hD := hN.dims
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  have d1 := hN.small (k + 1)
  have d2 := hN.small k
  unfold backAffine
  rw [ek1_toNat hk1, ek_toNat hk1]
  dsimp only
  set Wt := weightsT W ns (UInt64.ofNat k) with hWt
  set bk := biases b ns (UInt64.ofNat k) with hbk
  have Wts : Wt.size = dim ns k * dim ns (k + 1) := weightsT_size hD hk1
  have bks : bk.size = dim ns (k + 1) := biases_size hk1
  -- the coefficient intervals
  have hV : ValidMatVec Wt S.p S.p (dim ns k) (dim ns (k + 1)) := by
    refine ⟨by omega, by omega, Wts, hp, hp, fun e he => ?_, fun i hi => ?_⟩
    · have hm : 0 < dim ns (k + 1) := by
        rcases Nat.eq_zero_or_pos (dim ns (k + 1)) with h | h
        · rw [h] at he; simp at he
        · exact h
      have he' : e = e / dim ns (k + 1) * dim ns (k + 1) + e % dim ns (k + 1) :=
        (Nat.div_add_mod' e (dim ns (k + 1))).symm
      have hj : e / dim ns (k + 1) < dim ns k := by
        rw [Nat.div_lt_iff_lt_mul hm]; exact he
      rw [hWt, he', weightsT_get hD hk1 (Nat.mod_lt _ hm) hj]
      exact (hN.wt hk (Nat.mod_lt _ hm) hj).2.1
    · exact ⟨(hpf i hi).1, (hpf i hi).1, le_rfl⟩
  have hmag : ∀ j : Fin (dim ns k), magnitude (mat (dim ns k) (dim ns (k + 1)) Wt j)
      (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) ≤ 2 ^ 12 * G := fun j => by
    unfold magnitude
    simp only [max_self]
    calc ∑ i : Fin (dim ns (k + 1)), |mat (dim ns k) (dim ns (k + 1)) Wt j i| *
          |vec (dim ns (k + 1)) S.p i| ≤ ∑ _i : Fin (dim ns (k + 1)), 16 * G := by
          refine sum_le_sum fun i _ => ?_
          rw [mat_weightsT hD hk1 j i]
          exact mul_le_mul (hN.wt hk i.isLt j.isLt).2.2 (hpf i i.isLt).2 (abs_nonneg _)
            (by norm_num)
      _ ≤ 256 * (16 * G) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast d1
      _ = 2 ^ 12 * G := by ring
  have sQ := intervalMatVec_accepts (by have h1 := hD.lt (k + 1); have h2 : ns[k + 1]!.toNat < 2 ^ 16 := h1; omega) hV
    fun j => (hmag j).trans (by nlinarith)
  obtain ⟨-, sl, sh, fin, mem⟩ := intervalMatVec_sound (by rw [Wts]; nlinarith)
    (by rw [hp]; omega) (by rw [hp]; omega) sQ
  have hz : vec (dim ns (k + 1)) S.p ∈ Set.Icc (vec (dim ns (k + 1)) S.p)
      (vec (dim ns (k + 1)) S.p) := ⟨le_refl _, le_refl _⟩
  have hm := mem _ hz
  have Qb : ∀ j < dim ns k,
      Finite (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo[j]!.toBits ∧
      Finite (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi[j]!.toBits ∧
      val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo j ≤
        val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi j ∧
      |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo j| ≤ 2 ^ 13 * G ∧
      |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi j| ≤ 2 ^ 13 * G := fun j hj => by
    obtain ⟨dl, dh⟩ := intervalMatVec_near (by rw [Wts]; nlinarith) (by rw [hp]; omega)
      (by rw [hp]; omega) (by have h1 := hD.lt (k + 1); have h2 : ns[k + 1]!.toNat < 2 ^ 16 := h1; omega) sQ ⟨j, hj⟩
    rw [affLower_apply] at dl
    rw [affUpper_apply] at dh
    have dl : |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo j -
        (lowerEnd (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩) (vec (dim ns (k + 1)) S.p)
          (vec (dim ns (k + 1)) S.p) + (0 : Fin (dim ns k) → ℝ) ⟨j, hj⟩)| ≤
        (dim ns (k + 1) : ℝ) * (magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
          (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) / 2 ^ 49 + 1 / 2 ^ 1071) := dl
    have dh : |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi j -
        (upperEnd (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩) (vec (dim ns (k + 1)) S.p)
          (vec (dim ns (k + 1)) S.p) + (0 : Fin (dim ns k) → ℝ) ⟨j, hj⟩)| ≤
        (dim ns (k + 1) : ℝ) * (magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
          (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) / 2 ^ 49 + 1 / 2 ^ 1071) := dh
    simp only [Pi.zero_apply, add_zero] at dl dh
    have l1 := lowerEnd_abs (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
      (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p)
    have u1 := upperEnd_abs (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
      (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p)
    have hmj := hmag ⟨j, hj⟩
    have hm0 : 0 ≤ magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
        (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) := by unfold magnitude; positivity
    have hn' : ((dim ns (k + 1) : ℕ) : ℝ) ≤ 256 := by exact_mod_cast d1
    have e : ((dim ns (k + 1) : ℕ) : ℝ) * (magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
        (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) / 2 ^ 49 + 1 / 2 ^ 1071) ≤ G := by
      have : ((dim ns (k + 1) : ℕ) : ℝ) * (magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
          (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) / 2 ^ 49 + 1 / 2 ^ 1071) ≤
          256 * (2 ^ 12 * G / 2 ^ 49 + 1 / 2 ^ 1071) := by
        apply mul_le_mul hn' _ (add_nonneg (div_nonneg hm0 (by norm_num)) (by norm_num))
          (by norm_num)
        have := div_le_div_of_nonneg_right hmj (show (0 : ℝ) ≤ 2 ^ 49 by norm_num)
        linarith
      nlinarith
    have a1 := abs_sub_abs_le_abs_sub (val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo j)
      (lowerEnd (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩) (vec (dim ns (k + 1)) S.p)
        (vec (dim ns (k + 1)) S.p))
    have a2 := abs_sub_abs_le_abs_sub (val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi j)
      (upperEnd (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩) (vec (dim ns (k + 1)) S.p)
        (vec (dim ns (k + 1)) S.p))
    refine ⟨(fin j hj).1, (fin j hj).2, (hm.1 ⟨j, hj⟩).trans (hm.2 ⟨j, hj⟩), ?_, ?_⟩ <;>
      nlinarith
  -- the constant
  have hvB : Valid S.p bk bk := ⟨by rw [bks, hp], by rw [bks, hp], fun i hi => by
    rw [hp] at hi
    have hb := (hN.bs hk hi).2.1
    rw [← biases_get hD hk1 hi] at hb
    exact ⟨(hpf i hi).1, hb, hb, le_rfl⟩⟩
  have hmB : magnitude (vec S.p.size S.p) (vec S.p.size bk) (vec S.p.size bk) ≤ 2 ^ 12 * G := by
    unfold magnitude
    simp only [max_self]
    rw [hp]
    calc ∑ i : Fin (dim ns (k + 1)), |vec (dim ns (k + 1)) S.p i| * |vec (dim ns (k + 1)) bk i|
        ≤ ∑ _i : Fin (dim ns (k + 1)), G * 16 := by
          refine sum_le_sum fun i _ => ?_
          have hb : |vec (dim ns (k + 1)) bk i| ≤ 16 := by
            show |val bk i| ≤ 16
            rw [biases_val hD hk1 i.isLt]; exact (hN.bs hk i.isLt).2.2
          exact mul_le_mul (hpf i i.isLt).2 hb (abs_nonneg _) (by linarith)
      _ ≤ 256 * (G * 16) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast d1
      _ = 2 ^ 12 * G := by ring
  obtain ⟨sB, fB, -, bB, -⟩ := dot_accepts hp d1 hvB hmB (by nlinarith)
  -- the magnitudes of layer `k`
  set M := (if UInt64.ofNat k == 0 then mags lo hi ns[k]! else
    LeanExe.build ns[k]! fun _ => (1.0 : Float)) with hM
  have Msize : M.size = ns[k]!.toNat := by
    rw [hM]; split <;> simp [mags, LeanExe.Dialect.build_size]
  have Mb : ∀ j < ns[k]!.toNat, Finite M[j]!.toBits ∧ 0 ≤ val M j ∧ val M j ≤ 2 ^ 30 := by
    intro j hj
    rw [hM]
    by_cases k0 : k = 0
    · subst k0
      rw [ite_eq_left (by decide)]
      obtain ⟨-, -, bb⟩ := hbox
      obtain ⟨f1, f2, le, b1, b2⟩ := bb j hj
      obtain ⟨g1, g2, g3⟩ := mags_facts hj f1 f2 le b1 b2
      exact ⟨g1, g2, g3.trans (by norm_num)⟩
    · have hne : (UInt64.ofNat k == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro he
        have := congrArg UInt64.toNat he
        rw [ek_toNat hk1] at this; exact k0 this
      rw [hne, ite_eq_right (by decide)]
      obtain ⟨g1, g2, g3⟩ := ones_facts hj
      exact ⟨g1, g2, g3.trans (by norm_num)⟩
  have hA : (2 : ℝ) ^ 13 * G ≤ 2 ^ 400 := by nlinarith
  have hn256 : (ns[k]!).toNat ≤ 256 := d2
  obtain ⟨st, pb, db⟩ := advance_accepts (A := 2 ^ 13 * G) hn256 sQ sB (fun j hj => Qb j hj)
    (by positivity) hA fB (by nlinarith) Msize Mb fd hd
  exact ⟨st, fun j hj => pb j hj, db⟩

/-- The selected slope or intercept is finite and bounded when both choices are. -/
theorem sel_facts {p x y : Float} {c : ℝ} (fp : Finite p.toBits) (fx : Finite x.toBits)
    (fy : Finite y.toBits) (bx : |value x.toBits| ≤ c) (by' : |value y.toBits| ≤ c) :
    Finite (if 0.0 ≤ p then x else y).toBits ∧ |value (if 0.0 ≤ p then x else y).toBits| ≤ c := by
  by_cases h : (0.0 : Float) ≤ p
  · rw [ite_eq_left h]; exact ⟨fx, bx⟩
  · rw [ite_eq_right h]; exact ⟨fy, by'⟩

/-- **The tanh step's acceptance**: coefficients at most `G` become at most `2^5 G`. -/
theorem backTanh_accepts {R : Array Relax} {Y : IntervalVec} {m : UInt64} {S : Back} {G : ℝ}
    (hm : m.toNat ≤ 256) (hG1 : 1 ≤ G) (hG : G ≤ 2 ^ 340) (hp : S.p.size = m.toNat)
    (hpf : ∀ i < m.toNat, Finite S.p[i]!.toBits ∧ |val S.p i| ≤ G)
    (hR : ∀ i < m.toNat, Finite R[i]!.aL.toBits ∧ Finite R[i]!.bL.toBits ∧
      Finite R[i]!.aU.toBits ∧ Finite R[i]!.bU.toBits ∧ |value R[i]!.aL.toBits| ≤ 16 ∧
      |value R[i]!.aU.toBits| ≤ 16 ∧ |value R[i]!.bL.toBits| ≤ 2 ^ 503 ∧
      |value R[i]!.bU.toBits| ≤ 2 ^ 503)
    (hY : BoxB Y m.toNat (2 ^ 18)) (fd : Finite S.d.toBits) (hd : |value S.d.toBits| ≤ 2 ^ 870) :
    (backTanh R Y m S).status = 0 ∧ (∀ i < m.toNat, |val (backTanh R Y m S).p i| ≤ 2 ^ 5 * G) ∧
      |value (backTanh R Y m S).d.toBits| ≤ |value S.d.toBits| + 2 ^ 861 := by
  unfold backTanh
  dsimp only
  set a := LeanExe.build m fun i =>
    if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.aU else R[i.toNat]!.aL with ha
  set c := LeanExe.build m fun i =>
    if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.bU else R[i.toNat]!.bL with hc
  have afacts : ∀ i < m.toNat, Finite a[i]!.toBits ∧ |val a i| ≤ 16 := fun i hi => by
    unfold val
    rw [ha, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
    obtain ⟨f1, -, f3, -, b1, b2, -, -⟩ := hR i hi
    exact sel_facts (hpf i hi).1 f3 f1 b2 b1
  have cfacts : ∀ i < m.toNat, Finite c[i]!.toBits ∧ |val c i| ≤ 2 ^ 503 := fun i hi => by
    unfold val
    rw [hc, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
    obtain ⟨-, f2, -, f4, -, -, b3, b4⟩ := hR i hi
    exact sel_facts (hpf i hi).1 f4 f2 b4 b3
  have csize : c.size = m.toNat := by rw [hc, LeanExe.Dialect.build_size]
  -- the coefficient intervals
  set rows := LeanExe.build m fun i => dotTerm S.p[i.toNat]! a[i.toNat]! a[i.toNat]! with hrows
  have er : ∀ i < m.toNat, rows[i]! = dotTerm S.p[i]! a[i]! a[i]! := fun i hi => by
    rw [hrows, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
  have rowf : ∀ i < m.toNat, (dotTerm S.p[i]! a[i]! a[i]!).status = 0 ∧
      Finite (dotTerm S.p[i]! a[i]! a[i]!).lo.toBits ∧
      Finite (dotTerm S.p[i]! a[i]! a[i]!).hi.toBits ∧
      value (dotTerm S.p[i]! a[i]! a[i]!).lo.toBits ≤ value (dotTerm S.p[i]! a[i]! a[i]!).hi.toBits ∧
      |value (dotTerm S.p[i]! a[i]! a[i]!).lo.toBits| ≤ 2 ^ 5 * G ∧
      |value (dotTerm S.p[i]! a[i]! a[i]!).hi.toBits| ≤ 2 ^ 5 * G := fun i hi => by
    obtain ⟨fp, bp⟩ := hpf i hi
    obtain ⟨fa, ba⟩ := afacts i hi
    unfold val at bp ba
    have hpa : |value S.p[i]!.toBits| * max |value a[i]!.toBits| |value a[i]!.toBits| ≤ 16 * G := by
      rw [max_self, mul_comm]; exact mul_le_mul ba bp (abs_nonneg _) (by norm_num)
    obtain ⟨st, f1, f2, dl, dh⟩ := dotTerm_close fp fa fa (hpa.trans (by nlinarith))
    obtain ⟨-, -, -, c1, c2⟩ := dotTerm_contains st (z := value a[i]!.toBits) le_rfl le_rfl
    simp only [ite_self] at dl dh
    have e1 : |value S.p[i]!.toBits * value a[i]!.toBits| ≤ 16 * G := by
      rw [abs_mul, mul_comm]; exact mul_le_mul ba bp (abs_nonneg _) (by norm_num)
    have e2 : |value S.p[i]!.toBits| * max |value a[i]!.toBits| |value a[i]!.toBits| / 2 ^ 51 ≤
        16 * G / 2 ^ 51 := div_le_div_of_nonneg_right hpa (by norm_num)
    have a1 := abs_sub_abs_le_abs_sub (value (dotTerm S.p[i]! a[i]! a[i]!).lo.toBits)
      (value S.p[i]!.toBits * value a[i]!.toBits)
    have a2 := abs_sub_abs_le_abs_sub (value (dotTerm S.p[i]! a[i]! a[i]!).hi.toBits)
      (value S.p[i]!.toBits * value a[i]!.toBits)
    refine ⟨st, f1, f2, c1.trans c2, by nlinarith, by nlinarith⟩
  obtain ⟨c0, -, c2, -⟩ := collect_spec rows m
  have sQ : (collect rows m).status = 0 := c0.mpr fun i hi => by rw [er i hi]; exact (rowf i hi).1
  obtain ⟨-, -, ends⟩ := c2 sQ
  have Qb : ∀ j < m.toNat, Finite (collect rows m).lo[j]!.toBits ∧
      Finite (collect rows m).hi[j]!.toBits ∧ val (collect rows m).lo j ≤ val (collect rows m).hi j ∧
      |val (collect rows m).lo j| ≤ 2 ^ 5 * G ∧ |val (collect rows m).hi j| ≤ 2 ^ 5 * G :=
    fun j hj => by
      obtain ⟨el, eh⟩ := ends j hj
      rw [er j hj] at el eh
      unfold val
      rw [el, eh]
      exact (rowf j hj).2
  -- the constant
  have hvB : Valid S.p c c := ⟨by rw [csize, hp], by rw [csize, hp], fun i hi => by
    rw [hp] at hi
    exact ⟨(hpf i hi).1, (cfacts i hi).1, (cfacts i hi).1, le_rfl⟩⟩
  have hmB : magnitude (vec S.p.size S.p) (vec S.p.size c) (vec S.p.size c) ≤ 2 ^ 851 := by
    unfold magnitude
    simp only [max_self]
    rw [hp]
    calc ∑ i : Fin m.toNat, |vec m.toNat S.p i| * |vec m.toNat c i|
        ≤ ∑ _i : Fin m.toNat, G * 2 ^ 503 := by
          refine sum_le_sum fun i _ => ?_
          exact mul_le_mul (hpf i i.isLt).2 (cfacts i i.isLt).2 (abs_nonneg _) (by linarith)
      _ ≤ 256 * (G * 2 ^ 503) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast hm
      _ ≤ 2 ^ 851 := by nlinarith
  obtain ⟨sB, fB, -, bB, -⟩ := dot_accepts hp hm hvB hmB (by norm_num)
  -- the magnitudes of the preactivations
  have Msize : (mags Y.lo Y.hi m).size = m.toNat := by simp [mags, LeanExe.Dialect.build_size]
  have Mb : ∀ j < m.toNat, Finite (mags Y.lo Y.hi m)[j]!.toBits ∧ 0 ≤ val (mags Y.lo Y.hi m) j ∧
      val (mags Y.lo Y.hi m) j ≤ 2 ^ 30 := fun j hj => by
    obtain ⟨f1, f2, le, b1, b2⟩ := hY.2.2 j hj
    obtain ⟨g1, g2, g3⟩ := mags_facts hj f1 f2 le b1 b2
    exact ⟨g1, g2, g3.trans (by norm_num)⟩
  exact advance_accepts hm sQ sB Qb (by positivity) (by nlinarith) fB (by nlinarith) Msize Mb fd hd

end Library.Numerics.Interval.Crown
