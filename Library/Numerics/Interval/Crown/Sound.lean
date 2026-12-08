module

public import Library.Numerics.Interval.Crown.Proof

@[expose] public section

/-!
`crownBound` against the clauses of `CrownSpec` other than acceptance.  `validCrown_iff` matches the
program's validity test with `ValidCrown`; the lower bound is the negated upper bound of
`-d₀ - p₀ᵀ y⁽ᴸ⁾` (`functional_negs`); and an accepted result's passes report every hidden layer's
relaxations accepted, so that with proposals `relaxAt_facts` places each proposed line pair around
`tanh` on the preactivation box, which holds the preactivation (`preBox_box`).
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset

theorem smallDims_iff {ns : Array UInt64} (hs : ns.size < 2 ^ 64) :
    smallDims ns = true ↔ ∀ k < ns.size, dim ns k < 2 ^ 16 := by
  unfold smallDims
  rw [LeanExe.Dialect.loop_and_iff, toNat_toUInt64 hs]
  refine forall₂_congr fun k hk => ?_
  rw [ofNat_toNat (hk.trans hs), decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  rfl

theorem depth_ofNat {ns : Array UInt64} (hs : ns.size < 2 ^ 64) (h2 : 1 ≤ ns.size) :
    ns.size.toUInt64 - 1 = UInt64.ofNat (depth ns) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_toUInt64 hs]; simp; omega),
    toNat_toUInt64 hs, ofNat_toNat (by unfold depth; omega)]
  simp [depth]

theorem size_beq {a : ℕ} {x : UInt64} (ha : a < 2 ^ 64) : (a.toUInt64 == x) = true ↔ a = x.toNat := by
  rw [beq_iff_eq]
  constructor
  · intro h; rw [← h, toNat_toUInt64 ha]
  · intro h; apply UInt64.toNat_inj.mp; rw [toNat_toUInt64 ha, h]

/-- The program's validity test is `ValidCrown`. -/
theorem validCrown_iff {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} {d0 : Float}
    {p0 P : Array Float} {K : UInt64} (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hn : ns.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hp : p0.size < 2 ^ 64) (hP : P.size < 2 ^ 64) :
    validCrown W b ns lo hi d0 p0 P K = true ↔ ValidCrown W b ns lo hi d0 p0 P K := by
  unfold validCrown ValidCrown
  dsimp only
  by_cases hc : (2 ≤ ns.size.toUInt64 && ns.size.toUInt64 ≤ 1024 && smallDims ns) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      toNat_toUInt64 hn] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    rw [smallDims_iff hn] at c3
    have hD : Dims ns := ⟨by simpa using c2, c3⟩
    have c1' : 2 ≤ ns.size := by simpa using c1
    have c2' : ns.size ≤ 1024 := by simpa using c2
    rw [depth_ofNat hn (by omega)]
    have dl : depth ns ≤ 1024 := by unfold depth; omega
    have bo := bOff_le hD (depth ns - 1)
    have hdm : (UInt64.ofNat (depth ns) - 1) = UInt64.ofNat (depth ns - 1) := by
      have h1 : (1 : UInt64) ≤ UInt64.ofNat (depth ns) := by
        rw [UInt64.le_iff_toNat_le, ofNat_toNat (by omega)]
        simp only [show (1 : UInt64).toNat = 1 from rfl]
        unfold depth; omega
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ h1, ofNat_toNat (by omega), ofNat_toNat (by omega)]
      rfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, size_beq hW, size_beq hb, size_beq hp,
      size_beq hP, wOffAt_toNat hD dl, bOffAt_toNat hD dl, allFinite_iff hW, allFinite_iff hb,
      allFinite_iff hp, validBox_iff hl hh, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      hdm, ofNat_toNat (by omega : depth ns < 2 ^ 64)]
    have e4 : (4 * bOffAt ns (UInt64.ofNat (depth ns - 1))).toNat = 4 * bOff ns (depth ns - 1) := by
      rw [UInt64.toNat_mul, bOffAt_toNat hD (by omega), show (4 : UInt64).toNat = 4 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e4]
    have e0 : (0 : UInt64).toNat = 0 := rfl
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have e65 : (65536 : UInt64).toNat = 2 ^ 16 := rfl
    simp only [e0, e1, e65]
    have hfd : Finite d0.toBits ↔ absBits d0.toBits < 9218868437227405312 := by
      rw [← finite_iff]; simp [finite]
    rw [hfd]
    simp only [dim, val] at c3 ⊢
    constructor
    · intro h; tauto
    · intro h; tauto
  · rw [ite_eq_right hc]
    simp only [Bool.not_eq_true] at hc
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨c1, c2, c3, -⟩
    have : (2 ≤ ns.size.toUInt64 && ns.size.toUInt64 ≤ 1024 && smallDims ns) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, toNat_toUInt64 hn]
      exact ⟨⟨by simpa using c1, by simpa using c2⟩, (smallDims_iff hn).mpr c3⟩
    rw [hc] at this
    exact absurd this (by decide)

theorem negs_facts {p : Array Float} (hp : p.size < 2 ^ 64) :
    (negs p).size = p.size ∧ ∀ i < p.size, Finite p[i]!.toBits →
      Finite (negs p)[i]!.toBits ∧ val (negs p) i = -val p i := by
  have hs : (negs p).size = p.size := by rw [negs, LeanExe.Dialect.build_size, toNat_toUInt64 hp]
  refine ⟨hs, fun i hi fi => ?_⟩
  have e : (negs p)[i]! = -p[i]! := by
    rw [negs, LeanExe.Dialect.build_get (by rw [toNat_toUInt64 hp]; exact hi),
      ofNat_toNat (hi.trans hp)]
  obtain ⟨fn, vn⟩ := neg_value fi
  refine ⟨by rw [e]; exact fn, ?_⟩
  unfold val
  rw [e]
  exact vn

/-- The functional of `-d₀` and `-p₀` is the negated functional. -/
theorem functional_negs {W b : Array Float} {ns : Array UInt64} {d0 : Float} {p0 : Array Float}
    (hp : p0.size = dim ns (depth ns)) (hps : p0.size < 2 ^ 64)
    (hpf : ∀ i < p0.size, Finite p0[i]!.toBits) (fd : Finite d0.toBits) (v : ℕ → ℝ) :
    functional W b ns (-d0) (negs p0) v = -functional W b ns d0 p0 v := by
  unfold functional
  rw [(neg_value fd).2, ← hp]
  have : ∑ i ∈ range p0.size, val (negs p0) i * act W b ns v (depth ns) i =
      -∑ i ∈ range p0.size, val p0 i * act W b ns v (depth ns) i := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [((negs_facts hps).2 i (mem_range.mp hi) (hpf i (mem_range.mp hi))).2]
    ring
  rw [this]
  ring

/-- **`crownBound`** against every clause of `CrownSpec` but acceptance. -/
theorem crownBound_sound {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {d0 : Float} {p0 P : Array Float} {K : UInt64} (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hn : ns.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hp : p0.size < 2 ^ 64) (hP : P.size < 2 ^ 64) :
    let r := crownBound W b ns lo hi d0 p0 P K
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
      (r.status = 3 ↔ ¬ValidCrown W b ns lo hi d0 p0 P K) ∧
      (r.status = 2 → P.size ≠ 0) ∧
      (r.status = 0 → ValidCrown W b ns lo hi d0 p0 P K ∧ Finite r.lo.toBits ∧
        Finite r.hi.toBits ∧
        (∀ v, InBox lo hi (dim ns 0) v →
          value r.lo.toBits ≤ functional W b ns d0 p0 v ∧
            functional W b ns d0 p0 v ≤ value r.hi.toBits) ∧
        (P.size ≠ 0 → ∀ k, k + 1 < depth ns → ∀ i < dim ns (k + 1), ∀ v,
          InBox lo hi (dim ns 0) v →
          val P (4 * (bOff ns k + i)) * preact W b ns v k i + val P (4 * (bOff ns k + i) + 1) ≤
              Real.tanh (preact W b ns v k i) ∧
            Real.tanh (preact W b ns v k i) ≤
              val P (4 * (bOff ns k + i) + 2) * preact W b ns v k i +
                val P (4 * (bOff ns k + i) + 3))) := by
  intro r
  unfold r crownBound
  by_cases hv : validCrown W b ns lo hi d0 p0 P K = true
  · rw [ite_eq_left hv]
    have hV := (validCrown_iff hW hb hn hl hh hp hP).mp hv
    obtain ⟨c1, c2, c3, -, -, hps, hls, hhs, -, -, hpf, fd, hbox, -⟩ := id hV
    have hD : Dims ns := ⟨c2, c3⟩
    have hf2 : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ val lo j ≤ val hi j :=
      hbox
    have hpf' : ∀ i < dim ns (depth ns), Finite p0[i]!.toBits := fun i hi => hpf i (by omega)
    obtain ⟨nsz, nf⟩ := negs_facts hp
    obtain ⟨u012, u2, u0⟩ := upper_sound (W := W) (b := b) (P := P) (K := K) hD c1 hls hhs hf2 hP
      hps hpf' fd
    obtain ⟨v012, v2, v0⟩ := upper_sound (W := W) (b := b) (P := P) (K := K) (d := -d0)
      (p := negs p0) hD c1 hls hhs hf2 hP (by rw [nsz, hps])
      (fun i hi => (nf i (by omega) (hpf i (by omega))).1) (neg_value fd).1
    dsimp only
    set U := upper W b ns lo hi P K d0 p0 with hU
    set V := upper W b ns lo hi P K (-d0) (negs p0) with hVd
    by_cases h00 : (U.status == 0 && V.status == 0) = true
    · rw [ite_eq_left h00]
      simp only [Bool.and_eq_true, beq_iff_eq] at h00
      obtain ⟨fu, relsU, bu⟩ := u0 h00.1
      obtain ⟨fv, -, bv⟩ := v0 h00.2
      obtain ⟨fnv, vnv⟩ := neg_value fv
      refine ⟨Or.inl rfl, ⟨fun h => absurd h (by simp), fun h => absurd hV h⟩,
        fun h => absurd h (by simp), fun _ => ⟨hV, fnv, fu, fun v hvb => ?_, fun hPn k hk i hik v hvb => ?_⟩⟩
      · have h1 := bu v hvb
        have h2 := bv v hvb
        rw [functional_negs hps hp hpf fd] at h2
        show value (-V.value).toBits ≤ _ ∧ _
        rw [vnv]
        exact ⟨by linarith, h1⟩
      · have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
        obtain ⟨hY, facts⟩ := relaxAt_facts (W := W) (b := b) (lo := lo) (hi := hi) (K := K) hD hk1 hP
          (relsU k hk)
        obtain ⟨hr, hcoef⟩ := facts i hik
        obtain ⟨e1, e2, e3, e4⟩ := hcoef hPn
        have bx := preBox_box hD (by omega) hls hhs (fun j hj => ⟨(hf2 j hj).1, (hf2 j hj).2.1⟩)
          (hY (by omega)) v hvb
        obtain ⟨-, -, y1, y2⟩ := bx.2.2 i hik
        have := hr (preact W b ns v k i) y1 y2
        rw [e1, e2, e3, e4] at this
        exact this
    · rw [ite_eq_right h00]
      simp only [Bool.and_eq_true, beq_iff_eq, not_and_or] at h00
      by_cases h2 : (U.status == 2 || V.status == 2) = true
      · rw [ite_eq_left h2]
        simp only [Bool.or_eq_true, beq_iff_eq] at h2
        refine ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨fun h => absurd h (by simp), fun h => absurd hV h⟩,
          fun _ => h2.elim u2 v2, fun h => absurd h (by simp)⟩
      · rw [ite_eq_right h2]
        exact ⟨Or.inr (Or.inl rfl), ⟨fun h => absurd h (by simp), fun h => absurd hV h⟩,
          fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
  · rw [ite_eq_right hv]
    have hnV : ¬ValidCrown W b ns lo hi d0 p0 P K := fun h =>
      hv ((validCrown_iff hW hb hn hl hh hp hP).mpr h)
    exact ⟨Or.inr (Or.inr (Or.inr rfl)), ⟨fun _ => hnV, fun _ => rfl⟩, fun h => absurd h (by simp),
      fun h => absurd h (by simp)⟩

end Library.Numerics.Interval.Crown
