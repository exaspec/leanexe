module

public import Demos.Navigation.Padding
public import Demos.Navigation.Block

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

open Model (Bracket corrected distance shiftBlock)
open CodeLib.IEEE64 (Finite value)

/-- A symmetric real state enclosed by the two saved matrices. -/
def Tracks (s : Track) (W : Mat 7 7) : Prop :=
  (stored s.lower)ᵀ = stored s.lower ∧ Wᵀ = W ∧ (stored s.upper)ᵀ = stored s.upper ∧
    Bracket (stored s.lower) W (stored s.upper)

theorem finish_tracks {L W U : Mat 7 7} {l u : Array Interval}
    (old : Track) (v : UInt64) (d : Interval) (lo : Covers l L) (hi : Covers u U)
    (sl : Lᵀ = L) (sw : Wᵀ = W) (su : Uᵀ = U) (br : Bracket L W U) :
    (finish old l u v d).status = 0 → Tracks (finish old l u v d) W := by
  intro h
  obtain ⟨a,b,c⟩ := finish_sound old v d lo hi sl su br h
  exact ⟨a,sw,b,c⟩

def gateInterval (s : Track) (x y : Array Interval) : Interval :=
  let d := sub (make s.lower[48]! s.upper[48]!)
    (make (at7 x 6 6).lo (at7 y 6 6).hi)
  clamp d 0.0 d.hi

/-- Bound the difference of successive accumulators before comparing to
the threshold. The prediction preserves the old last diagonal. -/
theorem gate_interval_sound {s : Track} {A P L U : Mat 7 7} {x y : Array Interval}
    (r z : Array Float) (old : Tracks s A) (coast : P 6 6 = A 6 6)
    (br : Bracket L (corrected P r z) U) (lo : Covers x L) (hi : Covers y U)
    (ax : accepted x = true) (ay : accepted y = true) (nn : 0 ≤ distance P r z) :
    Encloses (gateInterval s x y) (distance P r z) := by
  have prev : Encloses (make s.lower[48]! s.upper[48]!) (A 6 6) := by
    intro ok
    have dg := Model.diag_bounds old.2.2.2 6
    exact (make_sound ok).2.2.2 _ dg.1 dg.2
  have next : Encloses (make (at7 x 6 6).lo (at7 y 6 6).hi) (corrected P r z 6 6) := by
    intro ok
    have dg := Model.diag_bounds br 6
    exact (make_sound ok).2.2.2 _ ((lo 6 6 (accepted_at ax 6 6)).2.2.2.1.trans dg.1)
      (dg.2.trans (hi 6 6 (accepted_at ay 6 6)).2.2.2.2)
  have d := encloses_sub prev next
  have eq : A 6 6 - corrected P r z 6 6 = distance P r z := by
    simp [corrected, coast]
  rw [eq] at d
  exact binary64_laws.clip d nn

noncomputable def choose (P : Mat 7 7) (r z : Array Float) (g : Float) :=
  if distance P r z ≤ realOf g then corrected P r z else P

theorem finish_report (s : Track) (l u : Array Interval) (v : UInt64) (d : Interval)
    (h : (finish s l u v d).status = 0) :
    (finish s l u v d).verdict = v ∧ (finish s l u v d).distance = d := by
  unfold finish at *
  dsimp only at h ⊢
  split at h <;> simp_all

/-- On a successful fix the innovation covariance is positive definite.
Both scalar recurrences agree with the usual inverse formulas. -/
def Formulas (P : Mat 7 7) (r z : Array Float) : Prop :=
  let S := Model.innovationBlock P r z
  S.PosDef ∧ distance P r z = Gate.Model.mahalanobis S (fun i => Model.rhs P z i.val) ∧
    corrected P r z = schur P (Model.crossBlock P r z) S

def Report (s : Track) (P : Mat 7 7) (r z : Array Float) (g : Float) : Prop :=
  Formulas P r z ∧ Contains s.distance (distance P r z) ∧
    s.verdict = if distance P r z ≤ realOf g then 1 else 2

/-- A successful observation commits the same branch as the exact real
filter. Its output pair encloses the corresponding exact matrix. -/
theorem observe_sound {s : Track} {A L P U : Mat 7 7} {l u : Array Interval}
    (r z : Array Float) (g : Float)
    (old : Tracks s A) (coast : P 6 6 = A 6 6) (br : Bracket L P U)
    (sl : Lᵀ = L) (sp : Pᵀ = P) (su : Uᵀ = U) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (fg : Finite g.toBits) (lo : Covers l L) (hi : Covers u U) :
    (observe s l u r z g).status = 0 →
      Tracks (observe s l u r z g) (choose P r z g) ∧ Report (observe s l u r z g) P r z g := by
  unfold observe
  dsimp only
  split
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    have hp := (correction_inv lo r z ok.1).2.2.2.2.2
    have hq := Model.pivot_positive L r z br.1 sl sp sr hp
    have formulas : Formulas P r z := by
      refine ⟨?_, Model.distance_eq P r z sp sr hq, Model.corrected_schur P r z sp sr hq⟩
      rw [Model.innovation_eq]
      exact Gate.Model.posDef_of_pivots (Model.joint_sym P r z sp sr) hq
    have ordered : Bracket (corrected L r z) (corrected P r z) (corrected U r z) :=
      ⟨Model.corrected_mono L r z br.1 sl sp sr hp, Model.corrected_mono P r z br.2 sp su sr hq⟩
    have lower := posterior_covers lo r z ok.1
    have upper := posterior_covers hi r z ok.2
    split
    · rename_i a
      simp only [Bool.and_eq_true, beq_iff_eq] at a
      have dist := gate_interval_sound r z old coast ordered lower upper a.1.1.1 a.1.1.2
        (Gate.quad_nonneg hq) a.1.2
      split
      · rename_i yes
        have d : distance P r z ≤ realOf g :=
          dist.2.2.2.2.trans ((le_iff_value dist.2.2.1 fg).mp yes)
        rw [choose, ite_eq_left d]
        intro h
        refine ⟨finish_tracks s 1 _ lower upper (Model.corrected_sym _ _ _ sl sr)
          (Model.corrected_sym _ _ _ sp sr) (Model.corrected_sym _ _ _ su sr) ordered h, ?_⟩
        obtain ⟨hv,hd⟩ := finish_report _ _ _ _ _ h
        rw [Report, hd, hv, ite_eq_left d]
        exact ⟨formulas,dist,rfl⟩
      · split
        · rename_i no
          have d : realOf g < distance P r z :=
            lt_of_lt_of_le ((lt_iff_value fg dist.2.1).mp no) dist.2.2.2.1
          rw [choose, ite_eq_right (not_le.mpr d)]
          intro h
          refine ⟨finish_tracks s 2 _ lo hi sl sp su br h, ?_⟩
          obtain ⟨hv,hd⟩ := finish_report _ _ _ _ _ h
          rw [Report, hd, hv, ite_eq_right (not_le.mpr d)]
          exact ⟨formulas,dist,rfl⟩
        · simp
    · simp
  · simp

#print axioms observe_sound
end Demos.Navigation
