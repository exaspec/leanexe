module

public import Library.Numerics.Interval.Crown.AcceptStep
public import Library.Numerics.Interval.Jets.SharpProof

@[expose] public section

/-!
The acceptance of the forward interval propagation on moderate input: with weights and biases of
magnitude at most 16 and sizes at most 256, every box of a layer is accepted with ends of magnitude
at most 16 (`actBox_accepts`), and every box of a map's preactivations with ends of magnitude at most
`2^18` (`preBox_accepts`), from the acceptance and distance clauses of the interval affine maps and
the jet family's `tanhVal_proper`.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset
open scoped Matrix

set_option exponentiation.threshold 4096

/-- The network's arrays are valid and moderate. -/
structure NetOk (W b : Array Float) (ns : Array UInt64) : Prop where
  dims : Dims ns
  small : ∀ k, dim ns k ≤ 256
  wsize : W.size = wOff ns (depth ns)
  bsize : b.size = bOff ns (depth ns)
  wfin : ∀ i < W.size, Finite W[i]!.toBits
  bfin : ∀ i < b.size, Finite b[i]!.toBits
  wbnd : ∀ i < W.size, |val W i| ≤ 16
  bbnd : ∀ i < b.size, |val b i| ≤ 16

theorem wOff_mono (ns : Array UInt64) {k k' : ℕ} (h : k ≤ k') : wOff ns k ≤ wOff ns k' := by
  induction k' with
  | zero => have : k = 0 := by omega
            subst this; exact le_rfl
  | succ k' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (by omega)).trans (by show wOff ns k' ≤ wOff ns k' + _; omega)
    · rw [h']

theorem bOff_mono (ns : Array UInt64) {k k' : ℕ} (h : k ≤ k') : bOff ns k ≤ bOff ns k' := by
  induction k' with
  | zero => have : k = 0 := by omega
            subst this; exact le_rfl
  | succ k' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (by omega)).trans (by show bOff ns k' ≤ bOff ns k' + _; omega)
    · rw [h']

/-- A weight of a map of the network lies in `W` and has magnitude at most 16. -/
theorem NetOk.wt {W b : Array Float} {ns : Array UInt64} (hN : NetOk W b ns) {k i j : ℕ}
    (hk : k < depth ns) (hi : i < dim ns (k + 1)) (hj : j < dim ns k) :
    wOff ns k + i * dim ns k + j < W.size ∧ Finite W[wOff ns k + i * dim ns k + j]!.toBits ∧
      |wt W ns k i j| ≤ 16 := by
  have h1 : wOff ns k + i * dim ns k + j < wOff ns (k + 1) := by
    show _ < wOff ns k + dim ns (k + 1) * dim ns k
    nlinarith
  have h2 := wOff_mono ns (show k + 1 ≤ depth ns by omega)
  have hl : wOff ns k + i * dim ns k + j < W.size := by rw [hN.wsize]; omega
  exact ⟨hl, hN.wfin _ hl, hN.wbnd _ hl⟩

theorem NetOk.bs {W b : Array Float} {ns : Array UInt64} (hN : NetOk W b ns) {k i : ℕ}
    (hk : k < depth ns) (hi : i < dim ns (k + 1)) :
    bOff ns k + i < b.size ∧ Finite b[bOff ns k + i]!.toBits ∧ |bs b ns k i| ≤ 16 := by
  have h1 : bOff ns k + i < bOff ns (k + 1) := by show _ < bOff ns k + dim ns (k + 1); omega
  have h2 := bOff_mono ns (show k + 1 ≤ depth ns by omega)
  have hl : bOff ns k + i < b.size := by rw [hN.bsize]; omega
  exact ⟨hl, hN.bfin _ hl, hN.bbnd _ hl⟩

/-- `B` holds `n` finite intervals in order with ends of magnitude at most `c`. -/
def BoxB (B : IntervalVec) (n : ℕ) (c : ℝ) : Prop :=
  B.lo.size = n ∧ B.hi.size = n ∧ ∀ i < n, Finite B.lo[i]!.toBits ∧ Finite B.hi[i]!.toBits ∧
    val B.lo i ≤ val B.hi i ∧ |val B.lo i| ≤ c ∧ |val B.hi i| ≤ c

/-- The interval affine map of a moderate box of layer `k` is accepted with ends of magnitude at
most `2^18`. -/
theorem affine_accepts {W b : Array Float} {ns : Array UInt64} (hN : NetOk W b ns) {k : ℕ}
    (hk : k < depth ns) {B : IntervalVec} (hB : BoxB B (dim ns k) 16) :
    (intervalAffine (weights W ns (UInt64.ofNat k)) (biases b ns (UInt64.ofNat k)) B.lo B.hi
      ns[(UInt64.ofNat k + 1).toNat]! ns[(UInt64.ofNat k).toNat]!).status = 0 ∧
    BoxB (intervalAffine (weights W ns (UInt64.ofNat k)) (biases b ns (UInt64.ofNat k)) B.lo B.hi
      ns[(UInt64.ofNat k + 1).toNat]! ns[(UInt64.ofNat k).toNat]!) (dim ns (k + 1)) (2 ^ 18) := by
  have hD := hN.dims
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  rw [ek1_toNat hk1, ek_toNat hk1]
  have d1 := hN.small (k + 1)
  have d2 := hN.small k
  obtain ⟨bl, bh, bb⟩ := hB
  set Wk := weights W ns (UInt64.ofNat k) with hWk
  set bk := biases b ns (UInt64.ofNat k) with hbk
  have Wks : Wk.size = dim ns (k + 1) * dim ns k := weights_size hD hk1
  have bks : bk.size = dim ns (k + 1) := biases_size hk1
  have hV : ValidAffine Wk bk B.lo B.hi (dim ns (k + 1)) (dim ns k) := by
    refine ⟨⟨by omega, by omega, Wks, bl, bh, fun e he => ?_, fun j hj => ?_⟩, bks, fun i hi => ?_⟩
    · rw [hWk, weights_get hD hk1 he]
      have h1 : wOff ns k + e < wOff ns (k + 1) := by show _ < wOff ns k + _; omega
      have h2 := wOff_mono ns (show k + 1 ≤ depth ns by omega)
      exact hN.wfin _ (by rw [hN.wsize]; omega)
    · obtain ⟨f1, f2, le, -, -⟩ := bb j hj
      exact ⟨f1, f2, le⟩
    · rw [hbk, biases_get hD hk1 hi]
      exact (hN.bs hk hi).2.1
  have hmag : ∀ i : Fin (dim ns (k + 1)),
      magnitude (mat (dim ns (k + 1)) (dim ns k) Wk i) (vec (dim ns k) B.lo) (vec (dim ns k) B.hi) +
        |vec (dim ns (k + 1)) bk i| ≤ 2 ^ 17 := fun i => by
    unfold magnitude
    have hsum : ∑ j : Fin (dim ns k), |mat (dim ns (k + 1)) (dim ns k) Wk i j| *
        max |vec (dim ns k) B.lo j| |vec (dim ns k) B.hi j| ≤ ∑ _j : Fin (dim ns k), (16 * 16 : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [mat_weights hD hk1 i j]
      obtain ⟨-, -, -, b1, b2⟩ := bb j j.isLt
      exact mul_le_mul (hN.wt hk i.isLt j.isLt).2.2 (max_le b1 b2) (by positivity) (by norm_num)
    have hb : |vec (dim ns (k + 1)) bk i| ≤ 16 := by
      show |val bk i| ≤ 16
      rw [biases_val hD hk1 i.isLt]; exact (hN.bs hk i.isLt).2.2
    have : ∑ _j : Fin (dim ns k), (16 * 16 : ℝ) ≤ 256 * (16 * 16) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr; exact_mod_cast d2
    have : (256 : ℝ) * (16 * 16) + 16 ≤ 2 ^ 17 := by norm_num
    linarith
  have st := intervalAffine_accepts (by have := hD.lt k; unfold dim at this; omega) hV fun i => (hmag i).trans
    (by norm_num)
  refine ⟨st, ?_⟩
  obtain ⟨-, sl, sh, fin, mem⟩ := intervalAffine_sound (by rw [Wks]; nlinarith)
    (by rw [bks]; omega) (by rw [bl]; omega) (by rw [bh]; omega) st
  have hz : vec (dim ns k) B.lo ∈ Set.Icc (vec (dim ns k) B.lo) (vec (dim ns k) B.hi) :=
    ⟨le_refl _, fun j => (bb j j.isLt).2.2.1⟩
  have hm := mem _ hz
  refine ⟨sl, sh, fun i hi => ⟨(fin i hi).1, (fin i hi).2, ?_, ?_, ?_⟩⟩
  · exact (hm.1 ⟨i, hi⟩).trans (hm.2 ⟨i, hi⟩)
  · obtain ⟨d, -⟩ := intervalAffine_near (by rw [Wks]; nlinarith) (by rw [bks]; omega)
      (by rw [bl]; omega) (by rw [bh]; omega) (by have := hD.lt k; unfold dim at this; omega) st ⟨i, hi⟩
    rw [affLower_apply] at d
    have d : |vec (dim ns (k + 1)) (intervalAffine Wk bk B.lo B.hi ns[k + 1]! ns[k]!).lo ⟨i, hi⟩ -
        (lowerEnd (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
          (vec (dim ns k) B.hi) + vec (dim ns (k + 1)) bk ⟨i, hi⟩)| ≤
        ((dim ns k : ℕ) + 1 : ℝ) * ((magnitude (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩)
          (vec (dim ns k) B.lo) (vec (dim ns k) B.hi) + |vec (dim ns (k + 1)) bk ⟨i, hi⟩|) /
            2 ^ 49 + 1 / 2 ^ 1071) := d
    have hl := lowerEnd_abs (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
      (vec (dim ns k) B.hi)
    have hm1 := hmag ⟨i, hi⟩
    have := abs_sub_abs_le_abs_sub (vec (dim ns (k + 1))
      (intervalAffine Wk bk B.lo B.hi ns[k + 1]! ns[k]!).lo ⟨i, hi⟩)
      (lowerEnd (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
        (vec (dim ns k) B.hi) + vec (dim ns (k + 1)) bk ⟨i, hi⟩)
    have ha := abs_add_le (lowerEnd (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩)
      (vec (dim ns k) B.lo) (vec (dim ns k) B.hi)) (vec (dim ns (k + 1)) bk ⟨i, hi⟩)
    have hn : ((dim ns k : ℕ) : ℝ) + 1 ≤ 257 := by
      have : ((dim ns k : ℕ) : ℝ) ≤ 256 := by exact_mod_cast d2
      linarith
    have hm0 : 0 ≤ magnitude (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
        (vec (dim ns k) B.hi) + |vec (dim ns (k + 1)) bk ⟨i, hi⟩| := by
      unfold magnitude; positivity
    have : ((dim ns k : ℕ) + 1 : ℝ) * ((magnitude (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩)
        (vec (dim ns k) B.lo) (vec (dim ns k) B.hi) + |vec (dim ns (k + 1)) bk ⟨i, hi⟩|) / 2 ^ 49 +
        1 / 2 ^ 1071) ≤ 257 * (2 ^ 17 / 2 ^ 49 + 1) := by
      apply mul_le_mul hn _ (by positivity) (by norm_num)
      have := div_le_div_of_nonneg_right hm1 (show (0 : ℝ) ≤ 2 ^ 49 by norm_num)
      have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
      linarith
    have : (257 : ℝ) * (2 ^ 17 / 2 ^ 49 + 1) ≤ 2 ^ 10 := by norm_num
    show |vec (dim ns (k + 1)) (intervalAffine Wk bk B.lo B.hi ns[k + 1]! ns[k]!).lo ⟨i, hi⟩| ≤ _
    linarith
  · obtain ⟨-, d⟩ := intervalAffine_near (by rw [Wks]; nlinarith) (by rw [bks]; omega)
      (by rw [bl]; omega) (by rw [bh]; omega) (by have := hD.lt k; unfold dim at this; omega) st ⟨i, hi⟩
    rw [affUpper_apply] at d
    have d : |vec (dim ns (k + 1)) (intervalAffine Wk bk B.lo B.hi ns[k + 1]! ns[k]!).hi ⟨i, hi⟩ -
        (upperEnd (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
          (vec (dim ns k) B.hi) + vec (dim ns (k + 1)) bk ⟨i, hi⟩)| ≤
        ((dim ns k : ℕ) + 1 : ℝ) * ((magnitude (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩)
          (vec (dim ns k) B.lo) (vec (dim ns k) B.hi) + |vec (dim ns (k + 1)) bk ⟨i, hi⟩|) /
            2 ^ 49 + 1 / 2 ^ 1071) := d
    have hl := upperEnd_abs (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
      (vec (dim ns k) B.hi)
    have hm1 := hmag ⟨i, hi⟩
    have := abs_sub_abs_le_abs_sub (vec (dim ns (k + 1))
      (intervalAffine Wk bk B.lo B.hi ns[k + 1]! ns[k]!).hi ⟨i, hi⟩)
      (upperEnd (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
        (vec (dim ns k) B.hi) + vec (dim ns (k + 1)) bk ⟨i, hi⟩)
    have ha := abs_add_le (upperEnd (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩)
      (vec (dim ns k) B.lo) (vec (dim ns k) B.hi)) (vec (dim ns (k + 1)) bk ⟨i, hi⟩)
    have hn : ((dim ns k : ℕ) : ℝ) + 1 ≤ 257 := by
      have : ((dim ns k : ℕ) : ℝ) ≤ 256 := by exact_mod_cast d2
      linarith
    have hm0 : 0 ≤ magnitude (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩) (vec (dim ns k) B.lo)
        (vec (dim ns k) B.hi) + |vec (dim ns (k + 1)) bk ⟨i, hi⟩| := by
      unfold magnitude; positivity
    have : ((dim ns k : ℕ) + 1 : ℝ) * ((magnitude (mat (dim ns (k + 1)) (dim ns k) Wk ⟨i, hi⟩)
        (vec (dim ns k) B.lo) (vec (dim ns k) B.hi) + |vec (dim ns (k + 1)) bk ⟨i, hi⟩|) / 2 ^ 49 +
        1 / 2 ^ 1071) ≤ 257 * (2 ^ 17 / 2 ^ 49 + 1) := by
      apply mul_le_mul hn _ (by positivity) (by norm_num)
      have := div_le_div_of_nonneg_right hm1 (show (0 : ℝ) ≤ 2 ^ 49 by norm_num)
      have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
      linarith
    have : (257 : ℝ) * (2 ^ 17 / 2 ^ 49 + 1) ≤ 2 ^ 10 := by norm_num
    show |vec (dim ns (k + 1)) (intervalAffine Wk bk B.lo B.hi ns[k + 1]! ns[k]!).hi ⟨i, hi⟩| ≤ _
    linarith

theorem BoxB.mono {B : IntervalVec} {n : ℕ} {c c' : ℝ} (h : BoxB B n c) (hc : c ≤ c') :
    BoxB B n c' :=
  ⟨h.1, h.2.1, fun i hi => let t := h.2.2 i hi; ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1.trans hc,
    t.2.2.2.2.trans hc⟩⟩

/-- `tanhBox` of an accepted box of finite ends in order is accepted with ends in `[-1, 1]`. -/
theorem tanhBox_accepts {Y : IntervalVec} {n : UInt64} {c : ℝ} (hY : Y.status = 0)
    (hB : BoxB Y n.toNat c) : (tanhBox Y n).status = 0 ∧ BoxB (tanhBox Y n) n.toNat 1 := by
  unfold tanhBox
  rw [ite_eq_left (by simpa using hY)]
  set rows := LeanExe.build n fun i => tanhVal ⟨0, Y.lo[i.toNat]!, Y.hi[i.toNat]!⟩ with hrows
  have er : ∀ i < n.toNat, rows[i]! = tanhVal ⟨0, Y.lo[i]!, Y.hi[i]!⟩ := fun i hi => by
    rw [hrows, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans n.toNat_lt)]
  have hp : ∀ i < n.toNat, Proper (tanhVal ⟨0, Y.lo[i]!, Y.hi[i]!⟩) ∧
      -1 ≤ lo (tanhVal ⟨0, Y.lo[i]!, Y.hi[i]!⟩) ∧ hi (tanhVal ⟨0, Y.lo[i]!, Y.hi[i]!⟩) ≤ 1 :=
    fun i hi => by
      obtain ⟨f1, f2, le, -, -⟩ := hB.2.2 i hi
      obtain ⟨p, r1, r2, -⟩ := tanhVal_proper (v := ⟨0, Y.lo[i]!, Y.hi[i]!⟩) ⟨rfl, f1, f2, le⟩
      exact ⟨p, r1, r2⟩
  obtain ⟨c0, -, c2, -⟩ := collect_spec rows n
  have st : (collect rows n).status = 0 := c0.mpr fun i hi => by rw [er i hi]; exact (hp i hi).1.1
  obtain ⟨sl, sh, ends⟩ := c2 st
  refine ⟨st, sl, sh, fun i hi => ?_⟩
  obtain ⟨el, eh⟩ := ends i hi
  rw [er i hi] at el eh
  obtain ⟨⟨-, f1, f2, le⟩, r1, r2⟩ := hp i hi
  unfold Jets.lo at le r1
  unfold Jets.hi at le r2
  unfold val
  rw [el, eh]
  refine ⟨f1, f2, le, abs_le.mpr ⟨r1, le.trans r2⟩, abs_le.mpr ⟨r1.trans le, r2⟩⟩

/-- Every box of a layer is accepted with ends of magnitude at most 16. -/
theorem actBox_accepts {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) {k : ℕ} (hk : k < depth ns) :
    (actBox W b ns lo hi (UInt64.ofNat k)).status = 0 ∧
      BoxB (actBox W b ns lo hi (UInt64.ofNat k)) (dim ns k) 16 := by
  have hD := hN.dims
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  unfold actBox
  have key := LeanExe.Dialect.loop_induction (n := UInt64.ofNat k)
    (init := (⟨0, lo, hi⟩ : IntervalVec))
    (f := fun j B =>
      if B.status == 0 then
        tanhBox (intervalAffine (weights W ns j) (biases b ns j) B.lo B.hi ns[(j + 1).toNat]!
          ns[j.toNat]!) ns[(j + 1).toNat]!
      else B)
    (fun j B => j ≤ k → B.status = 0 ∧ BoxB B (dim ns j) 16)
    (fun _ => ⟨rfl, hbox⟩)
    (fun j B hj ih hjk => by
      rw [ek_toNat hk1] at hj
      have hj1 : j < 1024 := by omega
      obtain ⟨hs, hb⟩ := ih (by omega)
      rw [ite_eq_left (by simpa using hs)]
      obtain ⟨sA, bA⟩ := affine_accepts hN (by omega) hb
      have hm : (ns[(UInt64.ofNat j + 1).toNat]!).toNat = dim ns (j + 1) := by
        rw [ek1_toNat hj1]; rfl
      obtain ⟨sT, bT⟩ := tanhBox_accepts (n := ns[(UInt64.ofNat j + 1).toNat]!) sA
        (by rw [hm]; exact bA)
      rw [hm] at bT
      exact ⟨sT, bT.mono (by norm_num)⟩)
  rw [ek_toNat hk1] at key
  exact key le_rfl

/-- Every box of a map's preactivations is accepted with ends of magnitude at most `2^18`. -/
theorem preBox_accepts {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) {k : ℕ} (hk : k < depth ns) :
    (preBox W b ns lo hi (UInt64.ofNat k)).status = 0 ∧
      BoxB (preBox W b ns lo hi (UInt64.ofNat k)) (dim ns (k + 1)) (2 ^ 18) := by
  obtain ⟨sB, bB⟩ := actBox_accepts hN hbox hk
  unfold preBox
  rw [ite_eq_left (by simpa using sB)]
  exact affine_accepts hN hk bB

end Library.Numerics.Interval.Crown
