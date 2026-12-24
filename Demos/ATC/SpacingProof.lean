module

public import Demos.ATC.Spacing

@[expose] public section

namespace Demos.ATC.Spacing

def ValidSame (lead following airborne beyond turned landmarks rotor visual clear : UInt64) : Prop :=
  lead ≤ 3 ∧ 1 ≤ following ∧ following ≤ 3 ∧ airborne ≤ 1 ∧ beyond ≤ 1 ∧ turned ≤ 1 ∧
    landmarks ≤ 1 ∧ rotor ≤ 1 ∧ visual ≤ 1 ∧ clear ≤ 1

theorem same_exact (lead following feet airborne beyond turned landmarks rotor visual clear : UInt64) :
    Reply (ValidSame lead following airborne beyond turned landmarks rotor visual clear)
      (sameView lead following feet airborne beyond turned landmarks rotor visual clear).Separated
      (same lead following feet airborne beyond turned landmarks rotor visual clear) := by
  unfold ValidSame same
  split
  next hv =>
    simp only [Reply, Same.Separated, sameView]
    by_cases h : lead = 0
    · by_cases hc : clear = 1 <;> simp [hv, h, hc]
    have lo : 1 ≤ lead := by
      rw [UInt64.le_iff_toNat_le]
      rw [← UInt64.toNat_inj] at h
      simp at h ⊢
      omega
    rw [distance_iff ⟨lo, hv.1, hv.2.1, hv.2.2.1⟩]
    rw [ite_eq_right h]
    split <;> simp_all
  next hv => simp [Reply, hv]

def ValidPaths (method arrival departed past turning clear roll hold exit turningOff lahso
    willHold crossed : UInt64) : Prop :=
  1 ≤ method ∧ method ≤ 2 ∧ arrival ≤ 1 ∧ departed ≤ 1 ∧ past ≤ 1 ∧ turning ≤ 1 ∧
    clear ≤ 1 ∧ roll ≤ 1 ∧ hold ≤ 1 ∧ exit ≤ 1 ∧ turningOff ≤ 1 ∧ lahso ≤ 1 ∧
    willHold ≤ 1 ∧ crossed ≤ 1

def Applies (method : UInt64) (p : Paths) : Prop :=
  (method = 1 ∧ p.Intersecting) ∨ (method = 2 ∧ p.Converging)

theorem paths_exact (method arrival departed past turning clear roll hold exit turningOff lahso
    willHold crossed : UInt64) :
    Reply (ValidPaths method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed)
      (Applies method (pathView arrival departed past turning clear roll hold exit turningOff lahso willHold crossed))
      (paths method arrival departed past turning clear roll hold exit turningOff lahso willHold crossed) := by
  unfold ValidPaths paths
  split
  next hv =>
    have h : method = 1 ∨ method = 2 := by
      have h₁ := hv.1
      have h₂ := hv.2.1
      rw [UInt64.le_iff_toNat_le] at h₁ h₂
      simp only [← UInt64.toNat_inj]
      simp at h₁ h₂ ⊢
      omega
    simp only [Reply, hv, not_true_eq_false, true_and, Applies, Paths.Intersecting,
      Paths.Converging, pathView]
    rcases h with rfl | rfl <;> by_cases h : arrival = 1 <;> simp [h]
    all_goals split <;> simp <;> grind
  next hv => simp [Reply, hv]

theorem converge_exact (first second aids : UInt64) :
    Reply (aids ≤ 1) (Near first.toNat second.toNat (aids = 1))
      (converge first second aids) := by
  unfold converge
  split
  next hv =>
    have ha : aids = 0 ∨ aids = 1 := by
      rw [UInt64.le_iff_toNat_le] at hv
      simp only [← UInt64.toNat_inj]
      simp at hv ⊢
      omega
    rcases ha with rfl | rfl
    · simp [Reply, Near, UInt64.le_iff_toNat_le]
      split <;> simp_all <;> omega
    · simp [Reply, Near]
  next hv => simp [Reply, hv]

end Demos.ATC.Spacing
