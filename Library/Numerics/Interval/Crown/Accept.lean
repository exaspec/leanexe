module

public import Library.Numerics.Interval.Crown.AcceptBack

@[expose] public section

/-!
The acceptance of `crownBound` on moderate input.  Every relaxation of a hidden layer is accepted
without proposals, with slope at most 1 and intercepts at most `2^503` (`relax_small` and
`intercepts_small` of the affine forms), and with proposals each is accepted or reported with
status 2 (`relax_accepts`).  Through the backward loop the coefficients stay at most
`2^(22 + 20 r)` and the constant at most `16 + r 2^862` (`AccInv`), so that every interval
operation is accepted.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset

set_option exponentiation.threshold 4096

/-- An accepted proposal has finite coefficients. -/
theorem propose_finite {aL bL aU bU l u : Float} {K : UInt64}
    (h : (propose aL bL aU bU l u K).status = 0) :
    Finite aL.toBits ∧ Finite bL.toBits ∧ Finite aU.toBits ∧ Finite bU.toBits := by
  unfold propose at h
  by_cases hc : (tanhCheck (nodes l u K) aL bL aU bU == 0) = true
  · have hs : (nodes l u K).size = (K + 1).toNat := by rw [nodes, LeanExe.Dialect.build_size]
    obtain ⟨-, -, h0⟩ := tanhCheck_spec (x := nodes l u K) (aL := aL) (bL := bL) (aU := aU)
      (bU := bU) (by rw [hs]; exact UInt64.toNat_lt _)
    obtain ⟨⟨-, -, f1, f2, f3, f4, -⟩, -⟩ := h0 (beq_iff_eq.mp hc)
    exact ⟨f1, f2, f3, f4⟩
  · rw [ite_eq_right hc] at h
    exact absurd h (by decide)

theorem propose_status (aL bL aU bU l u : Float) (K : UInt64) :
    (propose aL bL aU bU l u K).status = 0 ∨ (propose aL bL aU bU l u K).status = 2 := by
  unfold propose; split <;> simp

/-- Relaxations of status 0 or 2 give `relaxStatus` 0 or 2, and 0 when all are 0. -/
theorem relaxStatus_02 (R : Array Relax) (m : UInt64)
    (h : ∀ i < m.toNat, R[i]!.status = 0 ∨ R[i]!.status = 2) :
    (relaxStatus R m = 0 ∨ relaxStatus R m = 2) ∧
      ((∀ i < m.toNat, R[i]!.status = 0) → relaxStatus R m = 0) := by
  unfold relaxStatus
  have key := LeanExe.Dialect.loop_induction (n := m) (init := (0 : UInt64))
    (f := fun i s =>
      let t := R[i.toNat]!.status
      if t == 0 then s else if t == 2 || s == 2 then 2 else 1)
    (fun j s => (s = 0 ∨ s = 2) ∧ ((∀ i < j, R[i]!.status = 0) → s = 0))
    ⟨Or.inl rfl, fun _ => rfl⟩
    (fun j s hj ih => by
      obtain ⟨i0, i1⟩ := ih
      have ej : (UInt64.ofNat j).toNat = j := ofNat_toNat (hj.trans m.toNat_lt)
      dsimp only
      rw [ej]
      rcases h j hj with ht | ht
      · rw [ite_eq_left (by simpa using ht)]
        exact ⟨i0, fun hall => i1 fun i hi => hall i (by omega)⟩
      · rw [ite_eq_right (by simp [ht]), ite_eq_left (by simp [ht])]
        exact ⟨Or.inr rfl, fun hall => absurd (hall j (by omega)) (by rw [ht]; decide)⟩)
  exact key

/-- **The relaxations' acceptance.** -/
theorem relax_accepts {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float}
    {K : UInt64} (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) {k : ℕ}
    (hk : k + 1 < depth ns)
    (hP : P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16))
    {R : Array Relax} (hR : R = relaxAt W b ns lo hi P K (UInt64.ofNat k)) :
    (relaxStatus R ns[(UInt64.ofNat k + 1).toNat]! = 0 ∨
      relaxStatus R ns[(UInt64.ofNat k + 1).toNat]! = 2) ∧
      (P.size = 0 → relaxStatus R ns[(UInt64.ofNat k + 1).toNat]! = 0) ∧
      (relaxStatus R ns[(UInt64.ofNat k + 1).toNat]! = 0 → ∀ i < dim ns (k + 1), Finite R[i]!.aL.toBits ∧ Finite R[i]!.bL.toBits ∧
        Finite R[i]!.aU.toBits ∧ Finite R[i]!.bU.toBits ∧ |value R[i]!.aL.toBits| ≤ 16 ∧
        |value R[i]!.aU.toBits| ≤ 16 ∧ |value R[i]!.bL.toBits| ≤ 2 ^ 503 ∧
        |value R[i]!.bU.toBits| ≤ 2 ^ 503) := by
  have hD := hN.dims
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  have hm : (ns[(UInt64.ofNat k + 1).toNat]!).toNat = dim ns (k + 1) := by rw [ek1_toNat hk1]; rfl
  obtain ⟨sY, bY⟩ := preBox_accepts (W := W) (b := b) hN hbox (k := k) (by omega)
  set Y := preBox W b ns lo hi (UInt64.ofNat k) with hYd
  have ei : ∀ i < dim ns (k + 1), (UInt64.ofNat i).toNat = i := fun i h =>
    ofNat_toNat (by have := hD.lt (k + 1); omega)
  -- each relaxation
  have each : ∀ i < dim ns (k + 1), (R[i]!.status = 0 ∨ R[i]!.status = 2) ∧
      (P.size = 0 → R[i]!.status = 0) ∧
      (R[i]!.status = 0 → Finite R[i]!.aL.toBits ∧ Finite R[i]!.bL.toBits ∧
        Finite R[i]!.aU.toBits ∧ Finite R[i]!.bU.toBits ∧ |value R[i]!.aL.toBits| ≤ 16 ∧
        |value R[i]!.aU.toBits| ≤ 16 ∧ |value R[i]!.bL.toBits| ≤ 2 ^ 503 ∧
        |value R[i]!.bU.toBits| ≤ 2 ^ 503) := fun i hik => by
    obtain ⟨f1, f2, le, b1, b2⟩ := bY.2.2 i hik
    have l5 : |value Y.lo[i]!.toBits| ≤ 2 ^ 500 := b1.trans (by norm_num)
    have h5 : |value Y.hi[i]!.toBits| ≤ 2 ^ 500 := b2.trans (by norm_num)
    rw [hR]
    unfold relaxAt
    rw [← hYd, ite_eq_left (by simpa using sY)]
    by_cases hp0 : (P.size.toUInt64 == 0) = true
    · rw [ite_eq_left hp0, LeanExe.Dialect.build_get (by rw [hm]; exact hik), ei i hik]
      obtain ⟨st0, ha, -, -, -⟩ := relax_small f1 f2 le l5 h5
      obtain ⟨-, -, h0, -⟩ := tanhRelax_spec Y.lo[i]! Y.hi[i]!
      obtain ⟨fa, fbl, fbu, eU, -, -⟩ := h0 st0
      obtain ⟨ib1, ib2⟩ := intercepts_small f1 f2 le l5 h5
      refine ⟨Or.inl st0, fun _ => st0, fun _ => ⟨fa, fbl, by rw [eU]; exact fa, fbu,
        ha.trans (by norm_num), by rw [eU]; exact ha.trans (by norm_num), ib1, ib2⟩⟩
    · rw [ite_eq_right hp0, LeanExe.Dialect.build_get (by rw [hm]; exact hik), ei i hik]
      dsimp only
      have hPne : P.size ≠ 0 := fun h => hp0 (by simp [h])
      rcases hP with hP | ⟨hPsz, hPb⟩
      · exact absurd hP hPne
      refine ⟨propose_status _ _ _ _ _ _ _, fun h => absurd h hPne, fun hs => ?_⟩
      obtain ⟨he, -⟩ := propose_facts hs
      obtain ⟨g1, g2, g3, g4⟩ := propose_finite hs
      rw [he]
      have bo := bOff_le hD k
      have d1 := hD.lt (k + 1)
      have hsmall : bOff ns k + i < 2 ^ 32 := by nlinarith
      have a1 : (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i).toNat = bOff ns k + i := by
        rw [UInt64.toNat_add, bOffAt_toNat hD (by omega), ei i hik]
        exact Nat.mod_eq_of_lt (by omega)
      have eo : (4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i)).toNat =
          4 * (bOff ns k + i) := by
        rw [UInt64.toNat_mul, a1, show (4 : UInt64).toNat = 4 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have eo' : ∀ c : ℕ, c < 4 → (4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) +
          UInt64.ofNat c).toNat = 4 * (bOff ns k + i) + c := fun c hc => by
        rw [UInt64.toNat_add, eo, ofNat_toNat (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have hidx : ∀ c < 4, 4 * (bOff ns k + i) + c < P.size := fun c hc => by
        have h1 : bOff ns k + i < bOff ns (k + 1) := by show _ < bOff ns k + dim ns (k + 1); omega
        have h2 := bOff_mono ns (show k + 1 ≤ depth ns - 1 by omega)
        rw [hPsz]; omega
      have pb : ∀ c < 4, |value P[4 * (bOff ns k + i) + c]!.toBits| ≤ 2 ^ 503 := fun c hc =>
        (hPb _ (hidx c hc)).trans (by norm_num)
      have pb16 : ∀ c < 4, |value P[4 * (bOff ns k + i) + c]!.toBits| ≤ 16 := fun c hc =>
        hPb _ (hidx c hc)
      refine ⟨g1, g2, g3, g4, ?_, ?_, ?_, ?_⟩
      · show |value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i)).toNat]!.toBits| ≤ 16
        rw [eo]; simpa using pb16 0 (by norm_num)
      · show |value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 2).toNat]!.toBits| ≤ 16
        rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, eo' 2 (by norm_num)]
        exact pb16 2 (by norm_num)
      · show |value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 1).toNat]!.toBits| ≤
          2 ^ 503
        rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, eo' 1 (by norm_num)]
        exact pb 1 (by norm_num)
      · show |value P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 3).toNat]!.toBits| ≤
          2 ^ 503
        rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, eo' 3 (by norm_num)]
        exact pb 3 (by norm_num)
  have h02 := relaxStatus_02 R ns[(UInt64.ofNat k + 1).toNat]! fun i hi => by
    rw [hm] at hi; exact (each i hi).1
  refine ⟨h02.1, fun hP0 => h02.2 fun i hi => by rw [hm] at hi; exact (each i hi).2.1 hP0,
    fun hst i hi => ?_⟩
  have hall := (relaxStatus_spec R ns[(UInt64.ofNat k + 1).toNat]!).1 hst
  rw [hm] at hall
  exact (each i hi).2.2 (hall i hi)

theorem backTanh_shape {R : Array Relax} {Y : IntervalVec} {m : UInt64} {S : Back}
    (h : (backTanh R Y m S).status = 0) :
    (backTanh R Y m S).p.size = m.toNat ∧ Finite (backTanh R Y m S).d.toBits ∧
      ∀ i < m.toNat, Finite (backTanh R Y m S).p[i]!.toBits := by
  unfold backTanh at h ⊢
  obtain ⟨-, -, a, b, c, -⟩ := advance_sound (by simp [mags, LeanExe.Dialect.build_size]) h
  exact ⟨a, b, c⟩

/-- The state after `r` backward steps on moderate input: status 0 or 2, status 0 without
proposals, and with status 0 coefficients at most `2^(22 + 20 r)` and a constant at most
`16 + r 2^862`. -/
def AccInv (ns : Array UInt64) (P : Array Float) (r : ℕ) (S : Back) : Prop :=
  (S.status = 0 ∨ S.status = 2) ∧ (P.size = 0 → S.status = 0) ∧
    (S.status = 0 → S.p.size = dim ns (depth ns - r) ∧ Finite S.d.toBits ∧
      (∀ i < dim ns (depth ns - r), Finite S.p[i]!.toBits ∧ |val S.p i| ≤ 2 ^ (22 + 20 * r)) ∧
      |value S.d.toBits| ≤ 16 + r * 2 ^ 862)

/-- **One backward step's acceptance.** -/
theorem backStep_accepts {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float}
    {K : UInt64} (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16)
    (hdep : depth ns ≤ 16)
    (hP : P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16))
    {L : UInt64} (hL : L.toNat = depth ns) {r : ℕ} (hr : r < depth ns) {S : Back}
    (hS : AccInv ns P r S) :
    AccInv ns P (r + 1) (backStep W b ns lo hi P K L (UInt64.ofNat r) S) := by
  have hD := hN.dims
  have hf2 : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits := fun j hj =>
    ⟨(hbox.2.2 j hj).1, (hbox.2.2 j hj).2.1⟩
  obtain ⟨s02, sP, s0⟩ := hS
  unfold backStep
  by_cases hs : S.status = 0
  · rw [ite_eq_left (by simpa using hs)]
    dsimp only
    obtain ⟨psz, fd, fp, hd⟩ := s0 hs
    set kk := depth ns - 1 - r with hkk
    have hk : L - 1 - UInt64.ofNat r = UInt64.ofNat kk := by
      apply UInt64.toNat_inj.mp
      have h1 : (1 : UInt64) ≤ L := by rw [UInt64.le_iff_toNat_le, hL]; simp; omega
      have h2 : UInt64.ofNat r ≤ L - 1 := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1, hL, ofNat_toNat (by omega)]
        simp; omega
      rw [UInt64.toNat_sub_of_le _ _ h2, UInt64.toNat_sub_of_le _ _ h1, hL, ofNat_toNat (by omega),
        ofNat_toNat (by omega)]
      simp; omega
    rw [hk]
    have hkk1 : kk < 1024 := by omega
    have hdr : (r : ℝ) ≤ 15 := by exact_mod_cast (show r ≤ 15 by omega)
    have hd870 : |value S.d.toBits| ≤ 2 ^ 870 := hd.trans (by nlinarith)
    have hG : (2 : ℝ) ^ (22 + 20 * r) ≤ 2 ^ 322 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hG1 : (1 : ℝ) ≤ 2 ^ (22 + 20 * r) := one_le_pow₀ (by norm_num)
    have e1 : depth ns - (r + 1) = kk := by omega
    have e0 : depth ns - r = kk + 1 := by omega
    rw [e0] at psz fp
    unfold AccInv
    rw [e1]
    by_cases r0 : r = 0
    · subst r0
      rw [ite_eq_left (by simp)]
      obtain ⟨st, pb, db⟩ := backAffine_accepts (W := W) (b := b) (lo := lo) (hi := hi) hN hbox
        (k := kk) (by omega) hG1 (hG.trans (by norm_num)) psz fp fd hd870
      obtain ⟨psz', fd', fp', -⟩ := backAffine_sound hD (by omega) hf2 psz st
      refine ⟨Or.inl st, fun _ => st, fun _ => ⟨psz', fd', fun j hj => ⟨fp' j hj, ?_⟩, ?_⟩⟩
      · exact (pb j hj).trans (by norm_num)
      · push_cast at hd ⊢; linarith
    · have r0' : UInt64.ofNat r ≠ 0 := fun h => r0 (by
        have := congrArg UInt64.toNat h; rwa [ofNat_toNat (by omega)] at this)
      rw [ite_eq_right (by simpa using r0')]
      have hkd : kk + 1 < depth ns := by omega
      obtain ⟨st02, stP, stR⟩ := relax_accepts (W := W) (b := b) (lo := lo) (hi := hi) (K := K)
        hN hbox hkd hP rfl
      set R := relaxAt W b ns lo hi P K (UInt64.ofNat kk) with hR
      set st := relaxStatus R ns[(UInt64.ofNat kk + 1).toNat]! with hst
      by_cases hst0 : st = 0
      · rw [ite_eq_left (by simpa using hst0)]
        have hm : (ns[(UInt64.ofNat kk + 1).toNat]!).toNat = dim ns (kk + 1) := by
          rw [ek1_toNat hkk1]; rfl
        obtain ⟨-, bY⟩ := preBox_accepts (W := W) (b := b) hN hbox (k := kk) (by omega)
        set Y := preBox W b ns lo hi (UInt64.ofNat kk) with hYd
        set m := ns[(UInt64.ofNat kk + 1).toNat]! with hmd
        have hRm : ∀ i < m.toNat, _ := fun i hi => stR hst0 i (by rw [hm] at hi; exact hi)
        obtain ⟨st1, pb1, db1⟩ := backTanh_accepts (R := R) (Y := Y) (m := m) (S := S)
          (by rw [hm]; exact hN.small _) hG1 (hG.trans (by norm_num)) (by rw [hm]; exact psz)
          (fun i hi => fp i (by rw [hm] at hi; exact hi)) hRm (by rw [hm]; exact bY) fd hd870
        set S1 := backTanh R Y m S with hS1
        rw [ite_eq_left (by simpa using st1)]
        obtain ⟨psz1, fd1, fp1⟩ := backTanh_shape st1
        rw [hm] at psz1 fp1 pb1
        have hG' : (2 : ℝ) ^ 5 * 2 ^ (22 + 20 * r) ≤ 2 ^ 380 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hd1 : |value S1.d.toBits| ≤ 2 ^ 870 := by
          have : (r : ℝ) * 2 ^ 862 ≤ 15 * 2 ^ 862 := by nlinarith
          linarith
        obtain ⟨st2, pb2, db2⟩ := backAffine_accepts (W := W) (b := b) (lo := lo) (hi := hi) hN
          hbox (k := kk) (by omega) (by nlinarith) hG' psz1
          (fun i hi => ⟨fp1 i hi, pb1 i hi⟩) fd1 hd1
        obtain ⟨psz2, fd2, fp2, -⟩ := backAffine_sound hD (by omega) hf2 psz1 st2
        refine ⟨Or.inl st2, fun _ => st2, fun _ => ⟨psz2, fd2, fun j hj => ⟨fp2 j hj, ?_⟩, ?_⟩⟩
        · refine (pb2 j hj).trans ?_
          rw [← mul_assoc, ← pow_add, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        · push_cast; linarith
      · rw [ite_eq_right (by simpa using hst0)]
        have h2 : st = 2 := st02.resolve_left hst0
        exact ⟨Or.inr h2, fun hP0 => absurd (stP hP0) hst0, fun h => absurd h hst0⟩
  · rw [ite_eq_right (by simpa using hs)]
    exact ⟨s02, sP, fun h => absurd h hs⟩

/-- **The backward pass's acceptance.** -/
theorem backward_accepts {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float}
    {K : UInt64} {d : Float} {p : Array Float} (hN : NetOk W b ns)
    (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) (h2 : 2 ≤ ns.size) (hdep : depth ns ≤ 16)
    (hP : P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16))
    (hp : p.size = dim ns (depth ns))
    (hpf : ∀ i < dim ns (depth ns), Finite p[i]!.toBits ∧ |val p i| ≤ 16) (fd : Finite d.toBits)
    (hd : |value d.toBits| ≤ 16) :
    AccInv ns P (depth ns)
      (LeanExe.loop (ns.size.toUInt64 - 1) (⟨0, d, p⟩ : Back)
        (backStep W b ns lo hi P K (ns.size.toUInt64 - 1))) := by
  have hD := hN.dims
  have hL : (ns.size.toUInt64 - 1).toNat = depth ns := by
    have hs : ns.size < 2 ^ 64 := by have := hD.1; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_toUInt64 hs]; simp; omega),
      toNat_toUInt64 hs]
    simp [depth]
  have key := LeanExe.Dialect.loop_induction (n := ns.size.toUInt64 - 1)
    (init := (⟨0, d, p⟩ : Back)) (f := backStep W b ns lo hi P K (ns.size.toUInt64 - 1))
    (fun r S => AccInv ns P r S)
    ⟨Or.inl rfl, fun _ => rfl, fun _ => ⟨by simpa using hp, fd,
      fun i hi => ⟨(hpf i (by simpa using hi)).1, (hpf i (by simpa using hi)).2.trans
        (by norm_num)⟩, by simpa using hd⟩⟩
    (fun r S hr ih => backStep_accepts hN hbox hdep hP hL (by rw [hL] at hr; exact hr) ih)
  rw [hL] at key
  exact key

/-- **The upper bound's acceptance.** -/
theorem upper_accepts {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float}
    {K : UInt64} {d : Float} {p : Array Float} (hN : NetOk W b ns)
    (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) (h2 : 2 ≤ ns.size) (hdep : depth ns ≤ 16)
    (hP : P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16))
    (hp : p.size = dim ns (depth ns))
    (hpf : ∀ i < dim ns (depth ns), Finite p[i]!.toBits ∧ |val p i| ≤ 16) (fd : Finite d.toBits)
    (hd : |value d.toBits| ≤ 16) :
    ((upper W b ns lo hi P K d p).status = 0 ∨ (upper W b ns lo hi P K d p).status = 2) ∧
      (P.size = 0 → (upper W b ns lo hi P K d p).status = 0) := by
  obtain ⟨s02, sP, s0⟩ := backward_accepts (W := W) (b := b) (K := K) hN hbox h2 hdep hP hp
    hpf fd hd
  set S := LeanExe.loop (ns.size.toUInt64 - 1) (⟨0, d, p⟩ : Back)
    (backStep W b ns lo hi P K (ns.size.toUInt64 - 1)) with hS
  have hU : upper W b ns lo hi P K d p = if S.status == 0 then
      (if (intervalDot S.p lo hi).status == 0 && (outAdd true S.d (intervalDot S.p lo hi).hi).status == 0
        then ⟨0, (outAdd true S.d (intervalDot S.p lo hi).hi).value⟩ else ⟨1, 0.0⟩)
      else ⟨S.status, 0.0⟩ := rfl
  rw [hU]
  by_cases hs0 : S.status = 0
  · rw [ite_eq_left (by simpa using hs0)]
    obtain ⟨psz, fd', pb, hd'⟩ := s0 hs0
    rw [Nat.sub_self] at psz pb
    have hn0 := hN.small 0
    have hbx := hbox
    obtain ⟨hls, hhs, hb⟩ := hbx
    have hVd : Valid S.p lo hi := ⟨by rw [hls, psz], by rw [hhs, psz], fun i hi => by
      rw [psz] at hi
      exact ⟨(pb i hi).1, (hb i hi).1, (hb i hi).2.1, (hb i hi).2.2.1⟩⟩
    have hG : (2 : ℝ) ^ (22 + 20 * depth ns) ≤ 2 ^ 342 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmag : magnitude (vec S.p.size S.p) (vec S.p.size lo) (vec S.p.size hi) ≤ 2 ^ 354 := by
      unfold magnitude
      calc ∑ i : Fin S.p.size, |vec S.p.size S.p i| *
            max |vec S.p.size lo i| |vec S.p.size hi i| ≤ ∑ _i : Fin S.p.size, 2 ^ 342 * 16 := by
            refine sum_le_sum fun i _ => ?_
            have hi : i.val < dim ns 0 := by rw [← psz]; exact i.isLt
            exact mul_le_mul ((pb i hi).2.trans hG)
              (max_le (hb i hi).2.2.2.1 (hb i hi).2.2.2.2) (by positivity) (by positivity)
        _ ≤ 256 * (2 ^ 342 * 16) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            gcongr; rw [psz]; exact_mod_cast hn0
        _ ≤ 2 ^ 354 := by norm_num
    obtain ⟨st, fh, -, bh, -⟩ := dot_accepts (n := dim ns 0) psz hn0 hVd hmag (by norm_num)
    have hd2 : |value S.d.toBits| ≤ 2 ^ 867 := by
      have : (depth ns : ℝ) ≤ 16 := by exact_mod_cast hdep
      nlinarith
    obtain ⟨sa, -, -⟩ := add_up_bound fd' fh (by linarith)
    rw [ite_eq_left (by simp [st, sa])]
    exact ⟨Or.inl rfl, fun _ => rfl⟩
  · rw [ite_eq_right (by simpa using hs0)]
    exact ⟨s02.resolve_left hs0 |> Or.inr, fun hP0 => absurd (sP hP0) hs0⟩

/-- Valid moderate input gives a network and a box of moderate magnitude. -/
theorem moderate_facts {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} {d0 : Float}
    {p0 P : Array Float} {K : UInt64} (hV : ValidCrown W b ns lo hi d0 p0 P K)
    (hM : Moderate W b ns lo hi d0 p0) :
    NetOk W b ns ∧ BoxB ⟨0, lo, hi⟩ (dim ns 0) 16 := by
  obtain ⟨-, c2, c3, hWs, hbs, -, hls, hhs, hWf, hbf, -, -, hbox, -⟩ := hV
  obtain ⟨mW, mb, -, -, mbox, mdim, -⟩ := hM
  refine ⟨⟨⟨c2, c3⟩, fun k => ?_, hWs, hbs, hWf, hbf, mW, mb⟩, hls, hhs, fun j hj =>
    ⟨(hbox j hj).1, (hbox j hj).2.1, (hbox j hj).2.2, (mbox j hj).1, (mbox j hj).2⟩⟩
  by_cases hk : k < ns.size
  · exact mdim k hk
  · unfold dim
    rw [getElem!_neg ns k hk]
    decide

/-- **The acceptance of `crownBound`**: valid moderate input gives status 0 or 2, and status 0
without proposals. -/
theorem crownBound_accepts {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {d0 : Float} {p0 P : Array Float} {K : UInt64} (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hn : ns.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hp : p0.size < 2 ^ 64) (hPs : P.size < 2 ^ 64) (hV : ValidCrown W b ns lo hi d0 p0 P K)
    (hM : Moderate W b ns lo hi d0 p0) (hP : P.size = 0 ∨ ∀ i < P.size, |val P i| ≤ 16) :
    ((crownBound W b ns lo hi d0 p0 P K).status = 0 ∨
        (crownBound W b ns lo hi d0 p0 P K).status = 2) ∧
      (P.size = 0 → (crownBound W b ns lo hi d0 p0 P K).status = 0) := by
  obtain ⟨hN, hbox⟩ := moderate_facts hV hM
  have hv := (validCrown_iff hW hb hn hl hh hp hPs).mpr hV
  obtain ⟨c1, -, -, -, -, hps, -, -, -, -, hpf, fd, -, hPc⟩ := hV
  obtain ⟨-, -, mp, md, -, -, mdep⟩ := hM
  have hP' : P.size = 0 ∨
      (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16) := by
    rcases hPc with h | ⟨h, -⟩
    · exact Or.inl h
    · rcases hP with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  obtain ⟨nsz, nf⟩ := negs_facts hp
  obtain ⟨fnd, vnd⟩ := neg_value fd
  obtain ⟨u02, uP⟩ := upper_accepts (W := W) (b := b) (lo := lo) (hi := hi) (K := K) (d := d0)
    (p := p0) hN hbox c1 mdep hP' hps
    (fun i hi => ⟨hpf i (by omega), mp i (by omega)⟩) fd md
  obtain ⟨v02, vP⟩ := upper_accepts (W := W) (b := b) (lo := lo) (hi := hi) (K := K) (d := -d0)
    (p := negs p0) hN hbox c1 mdep hP' (by rw [nsz, hps])
    (fun i hi => by
      obtain ⟨f, e⟩ := nf i (by omega) (hpf i (by omega))
      exact ⟨f, by rw [e, abs_neg]; exact mp i (by omega)⟩)
    fnd (by rw [vnd, abs_neg]; exact md)
  unfold crownBound
  rw [ite_eq_left hv]
  dsimp only
  set U := upper W b ns lo hi P K d0 p0 with hU
  set V := upper W b ns lo hi P K (-d0) (negs p0) with hVd
  by_cases h00 : (U.status == 0 && V.status == 0) = true
  · rw [ite_eq_left h00]
    exact ⟨Or.inl rfl, fun _ => rfl⟩
  · rw [ite_eq_right h00]
    have h2 : (U.status == 2 || V.status == 2) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, not_and_or] at h00
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases h00 with h | h
      · exact Or.inl (u02.resolve_left h)
      · exact Or.inr (v02.resolve_left h)
    rw [ite_eq_left h2]
    refine ⟨Or.inr rfl, fun hP0 => absurd ?_ h00⟩
    simp [uP hP0, vP hP0]

end Library.Numerics.Interval.Crown
