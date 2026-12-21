module

public import Demos.ATC.Field

@[expose] public section

namespace Demos.ATC.Field

theorem codes_exact (first middle last sentFirst sentMiddle sentLast reversed opposite notice atis :
        UInt64) :
    Assessment.Reply (1 ≤ first ∧ first ≤ 6 ∧ 1 ≤ middle ∧ middle ≤ 6 ∧ 1 ≤ last ∧ last ≤ 6 ∧ 1 ≤
        sentFirst ∧ sentFirst ≤ 6 ∧ 1 ≤ sentMiddle ∧ sentMiddle ≤ 6 ∧ 1 ≤ sentLast ∧ sentLast ≤ 6 ∧
        reversed ≤ 1 ∧ opposite ≤ 1 ∧ notice ≤ 1 ∧ atis ≤ 1)
      (Codes first.toNat middle.toNat last.toNat sentFirst.toNat sentMiddle.toNat sentLast.toNat
        (reversed = 1) (opposite = 1) (notice = 1) (atis = 1))
      (codes first middle last sentFirst sentMiddle sentLast reversed opposite notice atis) := by
  unfold codes Codes
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem broadcast_exact (onAir runway reportTime : UInt64) :
    Assessment.Reply (onAir ≤ 1 ∧ runway ≤ 1 ∧ reportTime ≤ 1)
      (Broadcast (onAir = 1) (runway = 1) (reportTime = 1))
      (broadcast onAir runway reportTime) := by
  unfold broadcast Broadcast
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem update_exact (currentAtis verbal : UInt64) :
    Assessment.Reply (currentAtis ≤ 1 ∧ verbal ≤ 1)
      (Update (currentAtis = 1) (verbal = 1))
      (update currentAtis verbal) := by
  unfold update Update
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem ficon_exact (requested workload issued : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ workload ≤ 1 ∧ issued ≤ 1)
      (Ficon (requested = 1) (workload = 1) (issued = 1))
      (ficon requested workload issued) := by
  unfold ficon Ficon
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem accumulation_exact (operatorSource pilotSource factual depthReport : UInt64) :
    Assessment.Reply (operatorSource ≤ 1 ∧ pilotSource ≤ 1 ∧ factual ≤ 1 ∧ depthReport ≤ 1)
      (Accumulation (operatorSource = 1) (pilotSource = 1) (factual = 1) (depthReport = 1))
      (accumulation operatorSource pilotSource factual depthReport) := by
  unfold accumulation Accumulation
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem closedIls_exact (used stepAllowed loss : UInt64) :
    Assessment.Reply (used ≤ 1 ∧ stepAllowed ≤ 1 ∧ loss ≤ 1)
      (ClosedIls (used = 1) (stepAllowed = 1) (loss = 1))
      (closedIls used stepAllowed loss) := by
  unfold closedIls ClosedIls
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem classify_exact (quality asked : UInt64) :
    Assessment.Reply (quality ≤ 6 ∧ asked ≤ 1)
      (Classify quality.toNat (asked = 1))
      (classify quality asked) := by
  unfold classify Classify
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem braking_exact (quality issued aircraftType portion described : UInt64) :
    Assessment.Reply (1 ≤ quality ∧ quality ≤ 6 ∧ issued ≤ 6 ∧ aircraftType ≤ 1 ∧ portion ≤ 1 ∧ described
        ≤ 1)
      (Braking quality.toNat issued.toNat (aircraftType = 1) (portion = 1) (described = 1))
      (braking quality issued aircraftType portion described) := by
  unfold braking Braking
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem reading_exact (service requested sent : UInt64) :
    Assessment.Reply (service ≤ 1 ∧ requested ≤ 1 ∧ sent ≤ 1)
      (Reading (service = 1) (requested = 1) (sent = 1))
      (reading service requested sent) := by
  unfold reading Reading
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem brakeAtis_exact (quality compound weather announced : UInt64) :
    Assessment.Reply (quality ≤ 6 ∧ compound ≤ 1 ∧ weather ≤ 1 ∧ announced ≤ 1)
      (BrakeAtis quality.toNat (compound = 1) (weather = 1) (announced = 1))
      (brakeAtis quality compound weather announced) := by
  unfold brakeAtis BrakeAtis
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem latest_exact (report latestSent timely absenceSent : UInt64) :
    Assessment.Reply (report ≤ 1 ∧ latestSent ≤ 1 ∧ timely ≤ 1 ∧ absenceSent ≤ 1)
      (Latest (report = 1) (latestSent = 1) (timely = 1) (absenceSent = 1))
      (latest report latestSent timely absenceSent) := by
  unfold latest Latest
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem weight_exact (superHeavy possible included : UInt64) :
    Assessment.Reply (superHeavy ≤ 1 ∧ possible ≤ 1 ∧ included ≤ 1)
      (Weight (superHeavy = 1) (possible = 1) (included = 1))
      (weight superHeavy possible included) := by
  unfold weight Weight
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem operatorNotice_exact (quality notified : UInt64) :
    Assessment.Reply (quality ≤ 6 ∧ notified ≤ 1)
      (OperatorNotice quality.toNat (notified = 1))
      (operatorNotice quality notified) := by
  unfold operatorNotice OperatorNotice
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Field
