module

public import Demos.ATC.Wind

@[expose] public section

namespace Demos.ATC.Wind

theorem bulletin_exact (last now atis onAir toAll : UInt64) :
    Assessment.Reply (atis ≤ 1 ∧ onAir ≤ 1 ∧ toAll ≤ 1)
      (Bulletin last.toNat now.toNat (atis = 1) (onAir = 1) (toAll = 1))
      (bulletin last now atis onAir toAll) := by
  unfold bulletin Bulletin
  apply Assessment.evaluate
  intro hv
  by_cases h : last ≤ now
  · simp only [h, true_and, UInt64.le_iff_toNat_le (a := 1200),
      UInt64.toNat_sub_of_le _ _ h]
    simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at h hv ⊢
    simp at hv ⊢ <;> omega
  · simp only [h, false_and, ← UInt64.le_iff_toNat_le]

theorem direct_exact (sent broadcast received : UInt64) :
    Assessment.Reply (sent ≤ 1 ∧ broadcast ≤ 1 ∧ received ≤ 1)
      (Direct (sent = 1) (broadcast = 1) (received = 1))
      (direct sent broadcast received) := by
  unfold direct Direct
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem boundary_exact (multiple quadrants airport displayed ordered : UInt64) :
    Assessment.Reply (multiple ≤ 1 ∧ quadrants ≤ 1 ∧ airport ≤ 1 ∧ displayed ≤ 1 ∧ ordered ≤ 1)
      (Boundary (multiple = 1) (quadrants = 1) (airport = 1) (displayed = 1) (ordered = 1))
      (boundary multiple quadrants airport displayed ordered) := by
  unfold boundary Boundary
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem specific_exact (requested supplied : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ supplied ≤ 1)
      (Specific (requested = 1) (supplied = 1))
      (specific requested supplied) := by
  unfold specific Specific
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem ribbon_exact (multiple advisory follows appropriate exact edge outsideMsg : UInt64) :
    Assessment.Reply (multiple ≤ 1 ∧ advisory ≤ 1 ∧ follows ≤ 1 ∧ appropriate ≤ 1 ∧ exact ≤ 1 ∧ edge ≤ 1
        ∧ outsideMsg ≤ 1)
      (Ribbon (multiple = 1) (advisory = 1) (follows = 1) (appropriate = 1) (exact = 1) (edge = 1)
        (outsideMsg = 1))
      (ribbon multiple advisory follows appropriate exact edge outsideMsg) := by
  unfold ribbon Ribbon
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem oriented_exact (requested judged issued : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ judged ≤ 1 ∧ issued ≤ 1)
      (Oriented (requested = 1) (judged = 1) (issued = 1))
      (oriented requested judged issued) := by
  unfold oriented Oriented
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem line_exact (faults withdrawn : UInt64) :
    Assessment.Reply (faults ≤ 3 ∧ withdrawn ≤ 1)
      (Line faults.toNat (withdrawn = 1))
      (line faults withdrawn) := by
  unfold line Line
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem outage_exact (faults inop likely stated : UInt64) :
    Assessment.Reply (faults ≤ 3 ∧ inop ≤ 1 ∧ likely ≤ 1 ∧ stated ≤ 1)
      (Outage faults.toNat (inop = 1) (likely = 1) (stated = 1))
      (outage faults inop likely stated) := by
  unfold outage Outage
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem instruction_exact (contrary : UInt64) :
    Assessment.Reply (contrary ≤ 1)
      (Instruction (contrary = 1))
      (instruction contrary) := by
  unfold instruction Instruction
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem other_exact (assumed control alert traffic : UInt64) :
    Assessment.Reply (assumed ≤ 1 ∧ control ≤ 1 ∧ alert ≤ 1 ∧ traffic ≤ 1)
      (Other (assumed = 1) (control = 1) (alert = 1) (traffic = 1))
      (other assumed control alert traffic) := by
  unfold other Other
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem resume_exact (departure complete observed resumed alternate asked : UInt64) :
    Assessment.Reply (departure ≤ 1 ∧ complete ≤ 1 ∧ observed ≤ 1 ∧ resumed ≤ 1 ∧ alternate ≤ 1 ∧ asked ≤
        1)
      (Resume (departure = 1) (complete = 1) (observed = 1) (resumed = 1) (alternate = 1) (asked = 1))
      (resume departure complete observed resumed alternate asked) := by
  unfold resume Resume
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Wind
