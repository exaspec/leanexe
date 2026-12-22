module

public import Demos.ATC.Safeguards

@[expose] public section

namespace Demos.ATC.Safeguards

theorem obstruction_exact (jurisdiction identified study authorized removed marked lighted : UInt64) :
    Assessment.Reply (jurisdiction ≤ 1 ∧ identified ≤ 1 ∧ study ≤ 1 ∧ authorized ≤ 1 ∧ removed ≤ 1 ∧
        marked ≤ 1 ∧ lighted ≤ 1)
      (Obstruction (jurisdiction = 1) (identified = 1) (study = 1) (authorized = 1) (removed = 1) (marked
        = 1) (lighted = 1))
      (obstruction jurisdiction identified study authorized removed marked lighted) := by
  unfold obstruction Obstruction
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem aidConstruction_exact (adverse authorized prevented : UInt64) :
    Assessment.Reply (adverse ≤ 1 ∧ authorized ≤ 1 ∧ prevented ≤ 1)
      (AidConstruction (adverse = 1) (authorized = 1) (prevented = 1))
      (aidConstruction adverse authorized prevented) := by
  unfold aidConstruction AidConstruction
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem aidSecurity_exact (owned authorized protects assists : UInt64) :
    Assessment.Reply (owned ≤ 1 ∧ authorized ≤ 1 ∧ protects ≤ 1 ∧ assists ≤ 1)
      (AidSecurity (owned = 1) (authorized = 1) (protects = 1) (assists = 1))
      (aidSecurity owned authorized protects assists) := by
  unfold aidSecurity AidSecurity
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem signals_exact (authorized visual electronic : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ visual ≤ 1 ∧ electronic ≤ 1)
      (Signals (authorized = 1) (visual = 1) (electronic = 1))
      (signals authorized visual electronic) := by
  unfold signals Signals
  apply Assessment.evaluate
  intro hv
  rfl

theorem publicEntry_exact (authorized people vehicles area compliantFence : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ people ≤ 1 ∧ vehicles ≤ 1 ∧ area ≤ 1 ∧ compliantFence ≤ 1)
      (PublicEntry (authorized = 1) (people = 1) (vehicles = 1) (area = 1) (compliantFence = 1))
      (publicEntry authorized people vehicles area compliantFence) := by
  unfold publicEntry PublicEntry
  apply Assessment.evaluate
  intro hv
  rfl

theorem blast_exact (authorized people property : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ people ≤ 1 ∧ property ≤ 1)
      (Blast (authorized = 1) (people = 1) (property = 1))
      (blast authorized people property) := by
  unfold blast Blast
  apply Assessment.evaluate
  intro hv
  rfl

theorem workArea_exact (construction unusable movement carrier : UInt64) :
    Assessment.Reply (construction ≤ 1 ∧ unusable ≤ 1 ∧ movement ≤ 1 ∧ carrier ≤ 1)
      (WorkArea (construction = 1) (unusable = 1) (movement = 1) (carrier = 1))
      (workArea construction unusable movement carrier) := by
  unfold workArea WorkArea
  apply Assessment.evaluate
  intro hv
  rfl

theorem workAccess_exact (equipment road affects : UInt64) :
    Assessment.Reply (equipment ≤ 1 ∧ road ≤ 1 ∧ affects ≤ 1)
      (WorkAccess (equipment = 1) (road = 1) (affects = 1))
      (workAccess equipment road affects) := by
  unfold workAccess WorkAccess
  apply Assessment.evaluate
  intro hv
  rfl

theorem aidArea_exact (adjacent degraded failure : UInt64) :
    Assessment.Reply (adjacent ≤ 1 ∧ degraded ≤ 1 ∧ failure ≤ 1)
      (AidArea (adjacent = 1) (degraded = 1) (failure = 1))
      (aidArea adjacent degraded failure) := by
  unfold aidArea AidArea
  apply Assessment.evaluate
  intro hv
  rfl

theorem marking_exact (applies authorized marked : UInt64) :
    Assessment.Reply (applies ≤ 1 ∧ authorized ≤ 1 ∧ marked ≤ 1)
      (Marking (applies = 1) (authorized = 1) (marked = 1))
      (marking applies authorized marked) := by
  unfold marking Marking
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem lighting_exact (applies appropriate authorized lighted : UInt64) :
    Assessment.Reply (applies ≤ 1 ∧ appropriate ≤ 1 ∧ authorized ≤ 1 ∧ lighted ≤ 1)
      (Lighting (applies = 1) (appropriate = 1) (authorized = 1) (lighted = 1))
      (lighting applies appropriate authorized lighted) := by
  unfold lighting Lighting
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem utilities_exact (authorized procedures : UInt64) :
    Assessment.Reply (authorized ≤ 1 ∧ procedures ≤ 1)
      (Utilities (authorized = 1) (procedures = 1))
      (utilities authorized procedures) := by
  unfold utilities Utilities
  apply Assessment.evaluate
  intro hv
  rfl

theorem restriction_exact (uncorrected affected authorized usePlanned : UInt64) :
    Assessment.Reply (uncorrected ≤ 1 ∧ affected ≤ 1 ∧ authorized ≤ 1 ∧ usePlanned ≤ 1)
      (Restriction (uncorrected = 1) (affected = 1) (authorized = 1) (usePlanned = 1))
      (restriction uncorrected affected authorized usePlanned) := by
  unfold restriction Restriction
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Safeguards
