module

public import Library.Numerics.Interval.Crown.Back

@[expose] public section

/-!
The relaxations of `crownBound`.  When `relaxStatus` reports 0 for map `k`, every relaxation of its
neurons is accepted, and each satisfies `Relaxes` of the relaxation family on its interval of the
preactivation box: `tanhRelax` by `tanhRelax_spec`, and a proposal by `tanhCheck_spec` on `nodes`,
whose first and last nodes are the interval's ends.  An accepted proposal keeps the coefficients
`P[4 (bOff k + i) + 0..3]`.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation

/-- A partition with at least two nodes starts at `l` and ends at `u`. -/
theorem nodes_ends {l u : Float} {K : UInt64} (h : 2 ≤ (nodes l u K).size) :
    (nodes l u K)[0]! = l ∧ (nodes l u K)[(nodes l u K).size - 1]! = u := by
  have hs : (nodes l u K).size = (K + 1).toNat := by rw [nodes, LeanExe.Dialect.build_size]
  rw [hs] at h ⊢
  have hK : (K + 1).toNat = K.toNat + 1 := by
    rw [UInt64.toNat_add]
    have := K.toNat_lt
    by_contra hc
    have e : (K.toNat + (1 : UInt64).toNat) % 2 ^ 64 = 0 := by
      have : K.toNat + 1 = 2 ^ 64 := by
        have h1 : (K.toNat + (1 : UInt64).toNat) % 2 ^ 64 ≠ K.toNat + 1 := hc
        simp at h1 ⊢; omega
      simp [this]
    simp [UInt64.toNat_add] at h e
    omega
  rw [hK] at h ⊢
  constructor
  · rw [nodes, LeanExe.Dialect.build_get (by rw [hK]; omega)]
    simp
  · rw [nodes, LeanExe.Dialect.build_get (by rw [hK]; omega)]
    have hK0 : K ≠ 0 := by
      intro e; rw [e] at h; simp at h
    simp only [Nat.add_sub_cancel, UInt64.ofNat_toNat]
    rw [if_neg (by simpa using hK0), if_pos (by simp)]

/-- An accepted proposal keeps its coefficients, which are finite and relax `tanh` on `[l, u]`. -/
theorem propose_facts {aL bL aU bU l u : Float} {K : UInt64}
    (h : (propose aL bL aU bU l u K).status = 0) :
    propose aL bL aU bU l u K = ⟨0, aL, bL, aU, bU⟩ ∧
      Relaxes (value l.toBits) (value u.toBits) (value aL.toBits) (value bL.toBits)
        (value aU.toBits) (value bU.toBits) := by
  unfold propose at h ⊢
  by_cases hc : (tanhCheck (nodes l u K) aL bL aU bU == 0) = true
  · rw [ite_eq_left hc]
    refine ⟨rfl, ?_⟩
    have hs : (nodes l u K).size = (K + 1).toNat := by rw [nodes, LeanExe.Dialect.build_size]
    obtain ⟨-, -, h0⟩ := tanhCheck_spec (x := nodes l u K) (aL := aL) (bL := bL) (aU := aU)
      (bU := bU) (by rw [hs]; exact UInt64.toNat_lt _)
    obtain ⟨hv, hr⟩ := h0 (beq_iff_eq.mp hc)
    obtain ⟨e0, e1⟩ := nodes_ends hv.1
    rw [e0, e1] at hr
    exact hr
  · rw [ite_eq_right hc] at h
    exact absurd h (by decide)

/-- `relaxStatus` is 0 exactly when every relaxation is accepted, and 2 only for a relaxation of
status 2. -/
theorem relaxStatus_spec (R : Array Relax) (m : UInt64) :
    (relaxStatus R m = 0 → ∀ i < m.toNat, R[i]!.status = 0) ∧
      (relaxStatus R m = 0 ∨ relaxStatus R m = 1 ∨ relaxStatus R m = 2) ∧
      (relaxStatus R m = 2 → ∃ i < m.toNat, R[i]!.status = 2) := by
  unfold relaxStatus
  have key := LeanExe.Dialect.loop_induction (n := m) (init := (0 : UInt64))
    (f := fun i s =>
      let t := R[i.toNat]!.status
      if t == 0 then s else if t == 2 || s == 2 then 2 else 1)
    (fun j s => (s = 0 → ∀ i < j, R[i]!.status = 0) ∧ (s = 0 ∨ s = 1 ∨ s = 2) ∧
      (s = 2 → ∃ i < j, R[i]!.status = 2))
    ⟨fun _ i hi => absurd hi (by omega), Or.inl rfl, fun h => absurd h (by decide)⟩
    (fun j s hj ih => by
      obtain ⟨i0, i1, i2⟩ := ih
      have ej : (UInt64.ofNat j).toNat = j := ofNat_toNat (hj.trans m.toNat_lt)
      dsimp only
      rw [ej]
      by_cases ht : R[j]!.status = 0
      · rw [if_pos (by simpa using ht)]
        refine ⟨fun hs i hi => ?_, i1, fun hs => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact i0 hs i hi
          · exact ht
        · obtain ⟨i, hi, hr⟩ := i2 hs
          exact ⟨i, by omega, hr⟩
      · rw [if_neg (by simpa using ht)]
        by_cases h2 : (R[j]!.status == 2 || s == 2) = true
        · rw [if_pos h2]
          refine ⟨fun h => absurd h (by decide), Or.inr (Or.inr rfl), fun _ => ?_⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at h2
          rcases h2 with h2 | h2
          · exact ⟨j, by omega, h2⟩
          · obtain ⟨i, hi, hr⟩ := i2 h2
            exact ⟨i, by omega, hr⟩
        · rw [if_neg h2]
          exact ⟨fun h => absurd h (by decide), Or.inr (Or.inl rfl), fun h => absurd h (by decide)⟩)
  exact key

/-- The relaxations of map `k` when `relaxStatus` reports 0: each holds on its interval of the
preactivation box, and with proposals each keeps the coefficients `P[4 (bOff k + i) + 0..3]`. -/
theorem relaxAt_facts {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float} {K : UInt64}
    (hD : Dims ns) {k : ℕ} (hk : k < 1024) (hP : P.size < 2 ^ 64)
    (h : relaxStatus (relaxAt W b ns lo hi P K (UInt64.ofNat k))
      ns[(UInt64.ofNat k + 1).toNat]! = 0) :
    (0 < dim ns (k + 1) → (preBox W b ns lo hi (UInt64.ofNat k)).status = 0) ∧
      ∀ i < dim ns (k + 1),
        Relaxes (val (preBox W b ns lo hi (UInt64.ofNat k)).lo i)
          (val (preBox W b ns lo hi (UInt64.ofNat k)).hi i)
          (value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.aL.toBits)
          (value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.bL.toBits)
          (value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.aU.toBits)
          (value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.bU.toBits) ∧
        (P.size ≠ 0 →
          (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.aL = P[4 * (bOff ns k + i)]! ∧
          (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.bL = P[4 * (bOff ns k + i) + 1]! ∧
          (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.aU = P[4 * (bOff ns k + i) + 2]! ∧
          (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.bU = P[4 * (bOff ns k + i) + 3]!) := by
  rw [ek1_toNat hk] at h
  have hall := (relaxStatus_spec _ _).1 h
  rw [dim_eq] at hall
  have hm : (ns[(UInt64.ofNat k + 1).toNat]!).toNat = dim ns (k + 1) := by rw [ek1_toNat hk]; rfl
  set Y := preBox W b ns lo hi (UInt64.ofNat k) with hYd
  have hY : 0 < dim ns (k + 1) → Y.status = 0 := fun hpos => by
    by_contra hc
    have h0 := hall 0 hpos
    unfold relaxAt at h0
    rw [← hYd, if_neg (by simpa using hc), LeanExe.Dialect.build_get (by rw [hm]; exact hpos)] at h0
    exact absurd h0 (by decide)
  refine ⟨hY, fun i hi => ?_⟩
  have hs := hall i hi
  have hYs := hY (by omega)
  have ei : (UInt64.ofNat i).toNat = i := ofNat_toNat (by have := hD.lt (k + 1); omega)
  unfold relaxAt at hs ⊢
  rw [← hYd, if_pos (by simpa using hYs)] at hs ⊢
  by_cases hp0 : (P.size.toUInt64 == 0) = true
  · rw [if_pos hp0] at hs ⊢
    rw [LeanExe.Dialect.build_get (by rw [hm]; exact hi), ei] at hs ⊢
    obtain ⟨-, -, h0, -⟩ := tanhRelax_spec Y.lo[i]! Y.hi[i]!
    obtain ⟨-, -, -, -, -, hr⟩ := h0 hs
    refine ⟨hr, fun hne => absurd ?_ hne⟩
    have := (beq_iff_eq.mp hp0)
    have e := congrArg UInt64.toNat this
    rw [toNat_toUInt64 hP] at e
    exact e
  · rw [if_neg hp0] at hs ⊢
    rw [LeanExe.Dialect.build_get (by rw [hm]; exact hi), ei] at hs ⊢
    dsimp only at hs ⊢
    obtain ⟨he, hr⟩ := propose_facts hs
    have bo := bOff_le hD k
    have d1 := hD.lt (k + 1)
    have hsmall : bOff ns k + i < 2 ^ 32 := by nlinarith
    have a1 : (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i).toNat = bOff ns k + i := by
      rw [UInt64.toNat_add, bOffAt_toNat hD (by omega), ei]
      exact Nat.mod_eq_of_lt (by omega)
    have eo : (4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i)).toNat = 4 * (bOff ns k + i) := by
      rw [UInt64.toNat_mul, a1, show (4 : UInt64).toNat = 4 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have eo' : ∀ c : ℕ, c < 4 → (4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) +
        UInt64.ofNat c).toNat = 4 * (bOff ns k + i) + c := fun c hc => by
      rw [UInt64.toNat_add, eo, ofNat_toNat (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [he]
    refine ⟨hr, fun _ => ⟨by rw [eo], ?_, ?_, ?_⟩⟩
    · show P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 1).toNat]! = _
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, eo' 1 (by norm_num)]
    · show P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 2).toNat]! = _
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, eo' 2 (by norm_num)]
    · show P[(4 * (bOffAt ns (UInt64.ofNat k) + UInt64.ofNat i) + 3).toNat]! = _
      rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, eo' 3 (by norm_num)]

end Library.Numerics.Interval.Crown
