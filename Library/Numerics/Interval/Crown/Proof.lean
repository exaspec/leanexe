module

public import Library.Numerics.Interval.Crown.Relax

@[expose] public section

/-!
The backward substitution of `crownBound`.  `BackInv` is the state after `r` backward steps: for
status 0, an upper functional `d + pᵀ z⁽ᴸ⁻ʳ⁾` of layer `L - r` that bounds `d₀ + p₀ᵀ y⁽ᴸ⁾` from above
at every input of the box, with the relaxations of the hidden layers passed so far accepted.
`backStep_inv` proves that one step preserves it: step 0 applies the output map, with
`backAffine_sound`, and each later step applies a tanh, with `backTanh_sound` on the preactivation
box of `preBox_box`, and then its map.  `backward_sound` is the backward substitution, and
`upper_sound` adds the concretization over the input box with `intervalDot_sound` of the interval
dot product.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset

theorem advance_status01 (d : Float) (Q : IntervalVec) (B : Interval) (M : Array Float)
    (n : UInt64) : (advance d Q B M n).status = 0 ∨ (advance d Q B M n).status = 1 := by
  unfold advance
  dsimp only
  split_ifs <;> simp

theorem backAffine_status01 (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float)
    (k : UInt64) (S : Back) :
    (backAffine W b ns lo hi k S).status = 0 ∨ (backAffine W b ns lo hi k S).status = 1 :=
  advance_status01 _ _ _ _ _

theorem backTanh_status01 (R : Array Relax) (Y : IntervalVec) (m : UInt64) (S : Back) :
    (backTanh R Y m S).status = 0 ∨ (backTanh R Y m S).status = 1 :=
  advance_status01 _ _ _ _ _

/-- Without proposals, no relaxation has status 2. -/
theorem relaxAt_ne_two {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float} {K : UInt64}
    (hP : P.size = 0) (k : UInt64) (i : ℕ) : (relaxAt W b ns lo hi P K k)[i]!.status ≠ 2 := by
  unfold relaxAt
  dsimp only
  by_cases hi : i < (ns[(k + 1).toNat]!).toNat
  · split_ifs with h1 h2
    · rw [LeanExe.Dialect.build_get hi]
      obtain ⟨hs, -⟩ := tanhRelax_spec _ _
      rcases hs with hs | hs | hs <;> rw [hs] <;> decide
    · exfalso; apply h2; simp [hP]
    · rw [LeanExe.Dialect.build_get hi]; decide
  · split_ifs <;> rw [LeanExe.Dialect.build_get_out (by omega)] <;> decide

/-- The state after `r` backward steps. -/
def BackInv (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float) (K : UInt64)
    (d : Float) (p : Array Float) (r : ℕ) (S : Back) : Prop :=
  (S.status = 0 ∨ S.status = 1 ∨ S.status = 2) ∧ (S.status = 2 → P.size ≠ 0) ∧
    (S.status = 0 →
      S.p.size = dim ns (depth ns - r) ∧ Finite S.d.toBits ∧
      (∀ i < dim ns (depth ns - r), Finite S.p[i]!.toBits) ∧
      (∀ k, depth ns - r ≤ k → k + 1 < depth ns →
        relaxStatus (relaxAt W b ns lo hi P K (UInt64.ofNat k))
          ns[(UInt64.ofNat k + 1).toNat]! = 0) ∧
      ∀ v, InBox lo hi (dim ns 0) v →
        functional W b ns d p v ≤ value S.d.toBits +
          ∑ i ∈ range (dim ns (depth ns - r)), val S.p i * act W b ns v (depth ns - r) i)

/-- The box `lo ≤ hi` of finite ends holds the vector of its lower ends. -/
theorem lo_inBox {lo hi : Array Float} {n : ℕ}
    (hf : ∀ j < n, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ val lo j ≤ val hi j) :
    InBox lo hi n (fun j => val lo j) := fun j hj => ⟨le_rfl, (hf j hj).2.2⟩

/-- **One backward step.** -/
theorem backStep_inv {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float} {K : UInt64}
    {d : Float} {p : Array Float} (hD : Dims ns) (hl : lo.size = dim ns 0)
    (hh : hi.size = dim ns 0)
    (hf : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ val lo j ≤ val hi j)
    (hP : P.size < 2 ^ 64) {L : UInt64} (hL : L.toNat = depth ns) {r : ℕ} (hr : r < depth ns)
    {S : Back} (hS : BackInv W b ns lo hi P K d p r S) :
    BackInv W b ns lo hi P K d p (r + 1) (backStep W b ns lo hi P K L (UInt64.ofNat r) S) := by
  have hdep : depth ns < 1024 := by have := hD.1; unfold depth; omega
  have hf2 : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits :=
    fun j hj => ⟨(hf j hj).1, (hf j hj).2.1⟩
  obtain ⟨s012, s2, s0⟩ := hS
  unfold backStep
  by_cases hs : S.status = 0
  · rw [ite_eq_left (by simpa using hs)]
    dsimp only
    obtain ⟨psz, fd, fp, rels, bnd⟩ := s0 hs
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
    by_cases r0 : r = 0
    · subst r0
      rw [ite_eq_left (by simp)]
      have hkd : kk < depth ns := by omega
      have hk1 : kk + 1 = depth ns := by omega
      refine ⟨backAffine_status01 _ _ _ _ _ _ _ |>.elim Or.inl (fun h => Or.inr (Or.inl h)),
        fun h => absurd h (by rcases backAffine_status01 W b ns lo hi (UInt64.ofNat kk) S with
          h' | h' <;> rw [h'] <;> decide), fun h0 => ?_⟩
      have hp' : S.p.size = dim ns (kk + 1) := by rw [hk1]; simpa using psz
      obtain ⟨psz', fd', fp', main⟩ := backAffine_sound hD hkd hf2 hp' h0
      have e1 : depth ns - (0 + 1) = kk := by omega
      rw [e1]
      refine ⟨psz', fd', fp', fun k h1 h2 => absurd h2 (by omega), fun v hv => ?_⟩
      have b0 := bnd v hv
      rw [show depth ns - 0 = kk + 1 by omega] at b0
      have eact : ∀ i, act W b ns v (kk + 1) i = preact W b ns v kk i := fun i => by
        rw [act_succ, ite_eq_right (by omega)]
      simp only [eact] at b0
      exact b0.trans (main v hv)
    · have r0' : UInt64.ofNat r ≠ 0 := fun h => r0 (by
        have := congrArg UInt64.toNat h; rwa [ofNat_toNat (by omega)] at this)
      rw [ite_eq_right (by simpa using r0')]
      have hkd : kk + 1 < depth ns := by omega
      set R := relaxAt W b ns lo hi P K (UInt64.ofNat kk) with hR
      set st := relaxStatus R ns[(UInt64.ofNat kk + 1).toNat]! with hst
      by_cases hst0 : st = 0
      · rw [ite_eq_left (by simpa using hst0)]
        obtain ⟨hY, facts⟩ := relaxAt_facts hD hkk1 hP hst0
        set Y := preBox W b ns lo hi (UInt64.ofNat kk) with hYd
        have hm : (ns[(UInt64.ofNat kk + 1).toNat]!).toNat = dim ns (kk + 1) := by
          rw [ek1_toNat hkk1]; rfl
        have hp' : S.p.size = (ns[(UInt64.ofNat kk + 1).toNat]!).toNat := by
          rw [hm, psz]; congr 1; omega
        have fp' : ∀ i < (ns[(UInt64.ofNat kk + 1).toNat]!).toNat, Finite S.p[i]!.toBits :=
          fun i hi => fp i (by rw [hm] at hi; rw [show depth ns - r = kk + 1 by omega]; exact hi)
        -- the preactivation box holds the preactivations
        have hYbox : ∀ v, InBox lo hi (dim ns 0) v → 0 < dim ns (kk + 1) →
            BoxOf Y (dim ns (kk + 1)) (preact W b ns v kk) := fun v hv hpos =>
          preBox_box hD (by omega) hl hh hf2 (hY hpos) v hv
        have hYf : ∀ i < (ns[(UInt64.ofNat kk + 1).toNat]!).toNat,
            Finite Y.lo[i]!.toBits ∧ Finite Y.hi[i]!.toBits := fun i hi => by
          rw [hm] at hi
          have bx := hYbox _ (lo_inBox hf) (by omega)
          exact ⟨(bx.2.2 i hi).1, (bx.2.2 i hi).2.1⟩
        have hRel : ∀ i < (ns[(UInt64.ofNat kk + 1).toNat]!).toNat,
            Relaxes (val Y.lo i) (val Y.hi i) (value R[i]!.aL.toBits) (value R[i]!.bL.toBits)
              (value R[i]!.aU.toBits) (value R[i]!.bU.toBits) := fun i hi => by
          rw [hm] at hi; exact (facts i hi).1
        set S1 := backTanh R Y ns[(UInt64.ofNat kk + 1).toNat]! S with hS1
        by_cases h1 : S1.status = 0
        · rw [ite_eq_left (by simpa using h1)]
          obtain ⟨psz1, fd1, fp1, main1⟩ := backTanh_sound hp' fp' hYf hRel h1
          refine ⟨backAffine_status01 _ _ _ _ _ _ _ |>.elim Or.inl (fun h => Or.inr (Or.inl h)),
            fun h => absurd h (by rcases backAffine_status01 W b ns lo hi (UInt64.ofNat kk) S1 with
              h' | h' <;> rw [h'] <;> decide), fun h0 => ?_⟩
          have psz1' : S1.p.size = dim ns (kk + 1) := by rw [psz1, hm]
          obtain ⟨psz2, fd2, fp2, main2⟩ := backAffine_sound hD (by omega) hf2 psz1' h0
          have e1 : depth ns - (r + 1) = kk := by omega
          rw [e1]
          refine ⟨psz2, fd2, fp2, fun k h1 h2 => ?_, fun v hv => ?_⟩
          · rcases Nat.lt_or_ge k (depth ns - r) with hlt | hge
            · have : k = kk := by omega
              subst this; exact hst0
            · exact rels k hge h2
          · have b0 := bnd v hv
            rw [show depth ns - r = kk + 1 by omega] at b0
            have eact : ∀ i, act W b ns v (kk + 1) i = Real.tanh (preact W b ns v kk i) :=
              fun i => by rw [act_succ, ite_eq_left (by omega)]
            simp only [eact] at b0
            by_cases hpos : 0 < dim ns (kk + 1)
            · have hy : ∀ i < (ns[(UInt64.ofNat kk + 1).toNat]!).toNat,
                  val Y.lo i ≤ preact W b ns v kk i ∧ preact W b ns v kk i ≤ val Y.hi i :=
                fun i hi => by
                  rw [hm] at hi
                  have bx := hYbox v hv hpos
                  exact ⟨(bx.2.2 i hi).2.2.1, (bx.2.2 i hi).2.2.2⟩
              have m1 := main1 (preact W b ns v kk) hy
              rw [hm] at m1
              exact b0.trans (m1.trans (main2 v hv))
            · have h0' : dim ns (kk + 1) = 0 := by omega
              have m1 := main1 (preact W b ns v kk) (fun i hi => by rw [hm] at hi; omega)
              rw [hm] at m1
              exact b0.trans (m1.trans (main2 v hv))
        · rw [ite_eq_right (by simpa using h1)]
          rcases backTanh_status01 R Y ns[(UInt64.ofNat kk + 1).toNat]! S with h' | h'
          · exact absurd h' h1
          · exact ⟨Or.inr (Or.inl h'), fun h => absurd (h'.symm.trans h) (by decide),
              fun h => absurd (h'.symm.trans h) (by decide)⟩
      · rw [ite_eq_right (by simpa using hst0)]
        obtain ⟨-, s012', s2'⟩ := relaxStatus_spec R ns[(UInt64.ofNat kk + 1).toNat]!
        refine ⟨?_, fun h2 => ?_, fun h0 => absurd h0 hst0⟩
        · show st = 0 ∨ st = 1 ∨ st = 2
          exact s012'
        have h2' : st = 2 := h2
        obtain ⟨i, -, hi2⟩ := s2' h2'
        intro hP0
        exact relaxAt_ne_two hP0 (UInt64.ofNat kk) i hi2
  · rw [ite_eq_right (by simpa using hs)]
    exact ⟨s012, s2, fun h => absurd h hs⟩

/-- **The backward substitution.**  After all `L` steps from `d + pᵀ y⁽ᴸ⁾`, a state of status 0 is
an upper functional `d' + p'ᵀ z⁽⁰⁾` of the input that bounds `d + pᵀ y⁽ᴸ⁾` at every input of the box,
and every hidden layer's relaxations were accepted. -/
theorem backward_sound {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float}
    {K : UInt64} {d : Float} {p : Array Float} (hD : Dims ns) (h2 : 2 ≤ ns.size)
    (hl : lo.size = dim ns 0) (hh : hi.size = dim ns 0)
    (hf : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ val lo j ≤ val hi j)
    (hP : P.size < 2 ^ 64) (hp : p.size = dim ns (depth ns))
    (hpf : ∀ i < dim ns (depth ns), Finite p[i]!.toBits) (fd : Finite d.toBits) :
    BackInv W b ns lo hi P K d p (depth ns)
      (LeanExe.loop (ns.size.toUInt64 - 1) (⟨0, d, p⟩ : Back)
        (backStep W b ns lo hi P K (ns.size.toUInt64 - 1))) := by
  have hL : (ns.size.toUInt64 - 1).toNat = depth ns := by
    have hs : ns.size < 2 ^ 64 := by have := hD.1; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_toUInt64 hs]; simp; omega),
      toNat_toUInt64 hs]
    simp [depth]
  have key := LeanExe.Dialect.loop_induction (n := ns.size.toUInt64 - 1)
    (init := (⟨0, d, p⟩ : Back)) (f := backStep W b ns lo hi P K (ns.size.toUInt64 - 1))
    (fun r S => BackInv W b ns lo hi P K d p r S)
    ⟨Or.inl rfl, fun h => by simp at h, fun _ => ⟨by simpa using hp, fd,
      fun i hi => hpf i (by simpa using hi), fun k h1 h2 => absurd h2 (by omega),
      fun v _ => by simp [functional]⟩⟩
    (fun r S hr ih => backStep_inv hD hl hh hf hP hL (by rw [hL] at hr; exact hr) ih)
  rw [hL] at key
  exact key

/-- **The upper bound**: the backward substitution and the concretization over the input box. -/
theorem upper_sound {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float}
    {K : UInt64} {d : Float} {p : Array Float} (hD : Dims ns) (h2 : 2 ≤ ns.size)
    (hl : lo.size = dim ns 0) (hh : hi.size = dim ns 0)
    (hf : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ val lo j ≤ val hi j)
    (hP : P.size < 2 ^ 64) (hp : p.size = dim ns (depth ns))
    (hpf : ∀ i < dim ns (depth ns), Finite p[i]!.toBits) (fd : Finite d.toBits) :
    let U := upper W b ns lo hi P K d p
    (U.status = 0 ∨ U.status = 1 ∨ U.status = 2) ∧ (U.status = 2 → P.size ≠ 0) ∧
      (U.status = 0 → Finite U.value.toBits ∧
        (∀ k, k + 1 < depth ns → relaxStatus (relaxAt W b ns lo hi P K (UInt64.ofNat k))
          ns[(UInt64.ofNat k + 1).toNat]! = 0) ∧
        ∀ v, InBox lo hi (dim ns 0) v → functional W b ns d p v ≤ value U.value.toBits) := by
  intro U
  obtain ⟨s012, s2, s0⟩ := backward_sound (W := W) (b := b) (K := K) hD h2 hl hh hf hP hp hpf fd
  set S := LeanExe.loop (ns.size.toUInt64 - 1) (⟨0, d, p⟩ : Back)
    (backStep W b ns lo hi P K (ns.size.toUInt64 - 1)) with hS
  have hU : U = if S.status == 0 then
      (if (intervalDot S.p lo hi).status == 0 && (outAdd true S.d (intervalDot S.p lo hi).hi).status == 0
        then ⟨0, (outAdd true S.d (intervalDot S.p lo hi).hi).value⟩ else ⟨1, 0.0⟩)
      else ⟨S.status, 0.0⟩ := rfl
  by_cases hs0 : S.status = 0
  · rw [ite_eq_left (by simpa using hs0)] at hU
    obtain ⟨psz, fd', fp, rels, bnd⟩ := s0 hs0
    rw [Nat.sub_self] at psz fp bnd rels
    by_cases hc : ((intervalDot S.p lo hi).status == 0 &&
        (outAdd true S.d (intervalDot S.p lo hi).hi).status == 0) = true
    · rw [ite_eq_left hc] at hU
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hU]
      refine ⟨Or.inl rfl, fun h => by simp at h, fun _ => ?_⟩
      obtain ⟨-, -, ft, st, -⟩ := Cells.add_step hc.2
      simp only [ite_true] at st
      refine ⟨ft, fun k hk => rels k (Nat.zero_le _) hk, fun v hv => ?_⟩
      obtain ⟨-, hCc⟩ := intervalDot_sound (by rw [psz]; have := hD.lt 0; omega)
        (by rw [hl]; have := hD.lt 0; omega) (by rw [hh]; have := hD.lt 0; omega) hc.1
      have hz : (fun j : Fin S.p.size => v j.val) ∈ Set.Icc (vec S.p.size lo) (vec S.p.size hi) :=
        ⟨fun j => (hv j (by rw [← psz]; exact j.isLt)).1,
          fun j => (hv j (by rw [← psz]; exact j.isLt)).2⟩
      obtain ⟨-, -, -, -, cu⟩ := hCc _ hz
      have edot : vec S.p.size S.p ⬝ᵥ (fun j : Fin S.p.size => v j.val) =
          ∑ j ∈ Finset.range (dim ns 0), val S.p j * v j := by
        simp only [dotProduct, vec]
        rw [Fin.sum_univ_eq_sum_range (fun j => value S.p[j]!.toBits * v j), psz]
        rfl
      rw [edot] at cu
      have b0 := bnd v hv
      simp only [act] at b0
      show functional W b ns d p v ≤ value (outAdd true S.d (intervalDot S.p lo hi).hi).value.toBits
      linarith
    · rw [ite_eq_right hc] at hU
      rw [hU]
      exact ⟨Or.inr (Or.inl rfl), fun h => by simp at h, fun h => by simp at h⟩
  · rw [ite_eq_right (by simpa using hs0)] at hU
    rw [hU]
    exact ⟨s012, s2, fun h => absurd h hs0⟩

end Library.Numerics.Interval.Crown
