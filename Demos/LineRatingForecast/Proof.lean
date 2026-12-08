module

public import Demos.LineRatingForecast.Spec
public import Demos.LineRatingForecast.Program
public import Library.Numerics.Trajectory.Proof

@[expose] public section

/-!
The forecast gate meets `GateClaim`.  `certify_certified` gives the trajectory checker's claim;
with status 0, the last segment's claim bounds every solution at the horizon's end by the
segment's polynomial at `h` plus the segment's bound, `Polynomial.hornerI_encloses` encloses the
polynomial's value at `h`, and the interval `make (-e) e` encloses the difference, so the gate's
interval encloses the end value and its upper end bounds it.
-/

namespace Demos.LineRatingForecast

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  Library.Numerics.Trajectory LeanExe.Dialect

set_option exponentiation.threshold 4096

/-- A word of at most `2 ^ 53` converts to a finite float of its value. -/
theorem toFloat_value {th : UInt64} (hth : th.toNat ≤ 2 ^ 53) :
    Finite th.toFloat.toBits ∧ value th.toFloat.toBits = th.toNat := by
  have hf := Library.Numerics.Reductions.Binary64.toFloat_exact th hth
  refine ⟨hf.1, ?_⟩
  have := abs_sub_le_iff.mp hf.2
  linarith [this.1, this.2]

/-- **The gate meets its claim** for arrays that fit in memory. -/
theorem gate_claim (f c : Array Float) (n : UInt64) (h lo hi rad : Float) (th : UInt64)
    (hfs : f.size < 2 ^ 29) (hcs : c.size < 2 ^ 29) :
    GateClaim f c n h lo hi rad th (gate f c n h lo hi rad th) := by
  unfold gate
  by_cases hth : th > 9007199254740992
  · rw [ite_eq_left hth]
    have hthn : 2 ^ 53 < th.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp hth
      simpa using this
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ hv => by omega, fun _ => rfl⟩,
      fun h => by rcases h with h | h <;> simp at h,
      fun h0 => by simp at h0, fun h3 => by simp at h3⟩
  rw [ite_eq_right hth]
  have hthn : th.toNat ≤ 2 ^ 53 := by
    have := (UInt64.lt_iff_toNat_lt (a := 9007199254740992) (b := th)).not.mp hth
    simp only [not_lt] at this
    simpa using this
  have hC := certify_certified f c n h lo hi rad hfs hcs
  dsimp only
  generalize hr : certify f c n h lo hi rad = r at hC ⊢
  obtain ⟨hs, h1iff, -, h0E, -, -, hcl⟩ := hC
  by_cases hr0 : r.1 = 0
  · have hb : (r.1 == 0) = true := by simp [hr0]
    rw [ite_eq_left hb]
    have hV : Valid f c n h lo hi rad := by
      by_contra hn
      have := h1iff.mpr hn
      rw [hr0] at this
      exact absurd this (by decide)
    have hVt : Valid f c n h lo hi rad ∧ th.toNat ≤ 2 ^ 53 := ⟨hV, hthn⟩
    obtain ⟨hn, hc0, hdiv, -, -, -, hhpos, -, -, -, -, -⟩ := hV
    set S := c.size / n.toNat with hSdef
    have hnc : n.toNat ≤ c.size := Nat.le_of_dvd hc0 (Nat.dvd_of_mod_eq_zero hdiv)
    have hS1 : 1 ≤ S := Nat.div_pos hnc hn
    have hSn : S * n.toNat ≤ c.size := Nat.div_mul_le_self _ _
    have hdivw : (c.size.toUInt64 / n).toNat = S := by
      rw [UInt64.toNat_div, size_toNat (by omega)]
    have hk : (c.size.toUInt64 / n - 1).toNat = S - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hdivw]; simpa using hS1),
        hdivw]
      simp
    rw [hk]
    obtain ⟨hefin, -, -, hexist, hbound⟩ := hcl (S - 1) (by have := h0E hr0; omega)
    set e := r.2[S - 1]! with hedef
    set k := c.size.toUInt64 / n - 1 with hkdef
    set U := add (hornerI (segment c n k) (point h)) (make (-e) e) with hUdef
    have hSR : ((S - 1 : ℕ) : ℝ) + 1 = S := by
      rw [Nat.cast_sub hS1]
      simp
    have hhor : horizon c n h = (((S - 1 : ℕ) : ℝ) + 1) * value h.toBits := by
      rw [hSR]
      rfl
    have hh0 : 0 ≤ value h.toBits := hhpos.le
    have hsegs : (segment c n k).size = n.toNat := segment_size c n k
    have hseg : poly (segment c n k) = piece c n.toNat (S - 1) := by
      rw [poly_segment c n k (by rw [hk, Nat.sub_add_cancel hS1]; omega), hk]
    -- Every solution over the horizon from `[lo, hi]` ends in `U`.
    have hend : ∀ u : ℝ → ℝ, Solves (poly f) u (horizon c n h) →
        u 0 ∈ Icc (value lo.toBits) (value hi.toBits) →
        Encloses U (u (horizon c n h)) := by
      intro u hu hu0
      rw [hhor] at hu ⊢
      have hb := hbound u hu hu0 (value h.toBits) ⟨hh0, le_rfl⟩
      have ht : ((S - 1 : ℕ) : ℝ) * value h.toBits + value h.toBits =
          (((S - 1 : ℕ) : ℝ) + 1) * value h.toBits := by ring
      rw [ht] at hb
      have hp : Encloses (hornerI (segment c n k) (point h))
          ((piece c n.toNat (S - 1)).eval (value h.toBits)) := by
        rw [← hseg]
        exact hornerI_encloses _ _ (by omega) (encloses_point h)
      have hm : Encloses (make (-e) e) (u ((((S - 1 : ℕ) : ℝ) + 1) * value h.toBits) -
          (piece c n.toNat (S - 1)).eval (value h.toBits)) := fun hs => by
        obtain ⟨-, -, -, hc⟩ := make_sound hs
        have hneg := (neg_value hefin).2
        exact hc _ (by rw [hneg]; linarith [(abs_le.mp hb).1]) (abs_le.mp hb).2
      have := encloses_add hp hm
      rwa [add_sub_cancel] at this
    have hexist' : ∀ x0 ∈ Icc (value lo.toBits) (value hi.toBits),
        ∃ u : ℝ → ℝ, u 0 = x0 ∧ Solves (poly f) u (horizon c n h) := by
      intro x0 hx0
      rw [hhor]
      exact hexist x0 hx0
    obtain ⟨hthf, hthv⟩ := toFloat_value hthn
    by_cases hU : U.status = 0
    · have hU' : (U.status == 0) = true := by simp [hU]
      rw [ite_eq_left hU']
      have hUfin : Finite U.hi.toBits := add_hi_finite hU
      have hpart : Finite U.hi.toBits ∧
          (∀ x0 ∈ Icc (value lo.toBits) (value hi.toBits),
            ∃ u : ℝ → ℝ, u 0 = x0 ∧ Solves (poly f) u (horizon c n h)) ∧
          ∀ u : ℝ → ℝ, Solves (poly f) u (horizon c n h) →
            u 0 ∈ Icc (value lo.toBits) (value hi.toBits) →
            u (horizon c n h) ≤ value U.hi.toBits :=
        ⟨hUfin, hexist', fun u hu hu0 => ((hend u hu hu0) hU).2.2.2.2⟩
      by_cases hle : U.hi ≤ th.toFloat
      · rw [ite_eq_left hle]
        refine ⟨Or.inl rfl, ⟨fun h1 => by simp at h1, fun hn' => absurd hVt hn'⟩,
          fun _ => hpart, fun _ => ?_, fun h3 => by simp at h3⟩
        rw [← hthv]
        exact (le_iff_value hUfin hthf).mp hle
      · rw [ite_eq_right hle]
        refine ⟨Or.inr (Or.inr (Or.inr rfl)),
          ⟨fun h1 => by simp at h1, fun hn' => absurd hVt hn'⟩,
          fun _ => hpart, fun h0 => by simp at h0, fun _ => ?_⟩
        rw [← hthv]
        exact lt_of_not_ge fun h' => hle ((le_iff_value hUfin hthf).mpr h')
    · have hU' : (U.status == 0) = false := by simpa using hU
      rw [ite_eq_right (by rw [hU']; decide)]
      exact ⟨Or.inr (Or.inr (Or.inl rfl)),
        ⟨fun h1 => by simp at h1, fun hn' => absurd hVt hn'⟩,
        fun h => by rcases h with h | h <;> simp at h,
        fun h0 => by simp at h0, fun h3 => by simp at h3⟩
  · have hb : (r.1 == 0) = false := by simpa using hr0
    rw [ite_eq_right (by rw [hb]; decide)]
    have h12 : r.1 = 1 ∨ r.1 = 2 := by
      rcases hs with h | h
      · exact absurd h hr0
      · exact h
    have hn3 : r.1 ≠ 3 := by rcases h12 with h | h <;> rw [h] <;> decide
    refine ⟨Or.inr (h12.elim Or.inl fun h => Or.inr (Or.inl h)),
      ⟨fun h1 hv => h1iff.mp h1 hv.1, fun hn' => h1iff.mpr fun hv => hn' ⟨hv, hthn⟩⟩,
      fun h => h.elim (fun h => absurd h hr0) (fun h => absurd h hn3),
      fun h => absurd h hr0, fun h => absurd h hn3⟩

end Demos.LineRatingForecast
