module

public import Demos.Gate.Checks
public import Demos.Gate.Mahalanobis

@[expose] public section

/-!
Soundness of the gate.  `gate_sound` states that an accepted result of `gate` belongs to a
positive definite covariance, that its interval contains the squared Mahalanobis distance of the
real values, and that its verdict compares that distance with the threshold.  The proof follows the elimination: after
step `k`, each accepted entry of the interval matrix contains the entry of `Model.elimA`, each
entry of the right-hand side the entry of `Model.elimR`, and the sum `Model.quad`, and every pivot
so far is positive.
-/

namespace Demos.Gate

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

theorem eliminate_inv {s nu : Array Float} {d : UInt64} (hd : d.toNat ≤ 64) :
    ElimInv (matOf s d.toNat) (vecOf nu) d.toNat d.toNat (eliminate s nu d) := by
  have hdd : (d * d).toNat = d.toNat * d.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by nlinarith)]
  unfold eliminate
  refine LeanExe.Dialect.loop_induction
    (P := fun k e => ElimInv (matOf s d.toNat) (vecOf nu) d.toNat k e) ?_
    fun k e hk he => elimStep_inv hd hk he
  intro _
  refine ⟨by rw [LeanExe.Dialect.build_size, hdd], by rw [LeanExe.Dialect.build_size], ?_, ?_, ?_,
    fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  · intro t ht
    have hdpos : 0 < d.toNat := by
      rcases Nat.eq_zero_or_pos d.toNat with h0 | h0
      · rw [h0] at ht; omega
      · exact h0
    rw [LeanExe.Dialect.build_get (by rw [hdd]; exact ht)]
    have htn : (UInt64.ofNat t).toNat = t := ofNat_toNat (by nlinarith)
    obtain ⟨hq, hm, hqm⟩ := div_mod_index hdpos ht
    simp only [Model.elimA, matOf, ite_eq_left (And.intro hq hm), hqm, htn]
    exact fun h => (point_sound h).2
  · intro i hi
    rw [LeanExe.Dialect.build_get hi]
    have hin : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
    simp only [Model.elimR, vecOf, hin]
    exact fun h => (point_sound h).2
  · simp only [Model.quad]
    rw [← zero_lit_value.2]
    exact fun h => (point_sound h).2

/-! ### The gate -/

/-- The real covariance of `s` as a `d × d` matrix. -/
noncomputable def covariance (s : Array Float) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Model.toMatrix d (matOf s d)

/-- The real innovation of `nu`. -/
noncomputable def innovation (nu : Array Float) : Fin nu.size → ℝ := fun i => vecOf nu i

/-- An accepted result of `gate` belongs to `d = nu.size` from 1 to 64, `d·d` values of `s`, and
a finite threshold `γ ≥ 0`.  The real covariance is positive definite, `[lo, hi]` contains the
squared Mahalanobis distance of the real innovation, and verdict 1 implies that the distance is at
most `γ` and verdict 2 that it exceeds `γ`. -/
theorem gate_sound {nu s : Array Float} {g : Float} (hsz : nu.size < 2 ^ 64 ∧ s.size < 2 ^ 64)
    (h : (gate nu s g).status = 0) :
    1 ≤ nu.size ∧ nu.size ≤ 64 ∧ s.size = nu.size * nu.size ∧ Finite g.toBits ∧
      0 ≤ value g.toBits ∧ (covariance s nu.size).PosDef ∧
      Finite (gate nu s g).lo.toBits ∧ Finite (gate nu s g).hi.toBits ∧
      value (gate nu s g).lo.toBits ≤ Model.mahalanobis (covariance s nu.size) (innovation nu) ∧
      Model.mahalanobis (covariance s nu.size) (innovation nu) ≤ value (gate nu s g).hi.toBits ∧
      ((gate nu s g).verdict = 1 →
        Model.mahalanobis (covariance s nu.size) (innovation nu) ≤ value g.toBits) ∧
      ((gate nu s g).verdict = 2 →
        value g.toBits < Model.mahalanobis (covariance s nu.size) (innovation nu)) := by
  unfold gate at h ⊢
  simp only at h ⊢
  have hdn : nu.size.toUInt64.toNat = nu.size := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hsz.1]
  by_cases g1 : 1 ≤ nu.size.toUInt64 ∧ nu.size.toUInt64 ≤ 64 ∧
      s.size.toUInt64 = nu.size.toUInt64 * nu.size.toUInt64
  · rw [ite_eq_left g1] at h ⊢
    obtain ⟨g1a, g1b, g1c⟩ := g1
    set d := nu.size.toUInt64 with hd_def
    have hd1 : 1 ≤ nu.size := by have := UInt64.le_iff_toNat_le.mp g1a; simpa [hdn] using this
    have hd2 : nu.size ≤ 64 := by have := UInt64.le_iff_toNat_le.mp g1b; simpa [hdn] using this
    have hd64 : d.toNat ≤ 64 := by rw [hdn]; exact hd2
    have hss : s.size = nu.size * nu.size := by
      have := congrArg UInt64.toNat g1c
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hsz.2, UInt64.toNat_mul, hdn,
        Nat.mod_eq_of_lt (by nlinarith)] at this
      exact this
    by_cases g2 : (finite g && 0.0 ≤ g && allFinite nu d && allFinite s (d * d) &&
        symmetric s d) = true
    · rw [ite_eq_left g2] at h ⊢
      simp only [Bool.and_eq_true] at g2
      obtain ⟨⟨⟨⟨gf, gnn⟩, -⟩, gs⟩, gsym⟩ := g2
      have fg := (finite_iff g).mp gf
      have hg0 : 0 ≤ value g.toBits := by
        have := (le_iff_value zero_lit_value.1 fg).mp (of_decide_eq_true gnn)
        rwa [zero_lit_value.2] at this
      have hdd : (d * d).toNat = d.toNat * d.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by nlinarith)]
      have hfin := allFinite_sound gs
      rw [hdd] at hfin
      have hsym := symmetric_sound hd64 hfin gsym
      rw [hdn] at hsym
      by_cases g3 : ((eliminate s nu d).status == 0 && (eliminate s nu d).acc.status == 0) = true
      · rw [ite_eq_left g3] at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at g3
        obtain ⟨-, -, -, -, hacc, hpiv⟩ := eliminate_inv (s := s) (nu := nu) hd64 g3.1
        rw [hdn] at hacc hpiv
        have hpd := Model.posDef_of_pivots hsym hpiv
        have hM0 : 0 ≤ Model.quad (matOf s nu.size) (vecOf nu) nu.size := quad_nonneg hpiv
        have hc := hacc g3.2
        have hmeq : Model.mahalanobis (covariance s nu.size) (innovation nu) =
            Model.quad (matOf s nu.size) (vecOf nu) nu.size :=
          Model.mahalanobis_eq hsym hpiv (vecOf nu)
        rw [hmeq]
        by_cases g4 : ((clamp (eliminate s nu d).acc 0.0 (eliminate s nu d).acc.hi).status == 0) = true
        · rw [ite_eq_left g4] at h ⊢
          have hq := (clamp_sound (beq_iff_eq.mp g4)).2 _ hc (by rw [zero_lit_value.2]; exact hM0)
            hc.2.2.2.2
          simp only
          refine ⟨hd1, hd2, hss, fg, hg0, hpd, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, ?_, ?_⟩
          · intro hv
            by_cases g5 : (clamp (eliminate s nu d).acc 0.0 (eliminate s nu d).acc.hi).hi ≤ g
            · exact hq.2.2.2.2.trans ((le_iff_value hq.2.2.1 fg).mp g5)
            · rw [ite_eq_right g5] at hv
              by_cases g6 : g < (clamp (eliminate s nu d).acc 0.0 (eliminate s nu d).acc.hi).lo
              · rw [ite_eq_left g6] at hv; exact absurd hv (by decide)
              · rw [ite_eq_right g6] at hv; exact absurd hv (by decide)
          · intro hv
            by_cases g5 : (clamp (eliminate s nu d).acc 0.0 (eliminate s nu d).acc.hi).hi ≤ g
            · rw [ite_eq_left g5] at hv; exact absurd hv (by decide)
            · rw [ite_eq_right g5] at hv
              by_cases g6 : g < (clamp (eliminate s nu d).acc 0.0 (eliminate s nu d).acc.hi).lo
              · exact lt_of_lt_of_le ((lt_iff_value fg hq.2.1).mp g6) hq.2.2.2.1
              · rw [ite_eq_right g6] at hv; exact absurd hv (by decide)
        · rw [ite_eq_right g4] at h
          exact absurd h (by decide)
      · rw [ite_eq_right g3] at h
        exact absurd h (by decide)
    · rw [ite_eq_right g2] at h
      exact absurd h (by decide)
  · rw [ite_eq_right g1] at h
    exact absurd h (by decide)

#print axioms gate_sound

end Demos.Gate
