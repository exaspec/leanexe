module

public import Demos.ATC.Instruction

@[expose] public section

namespace Demos.ATC.Instruction

theorem authority_exact (approved matchedPoint crossing verbal startsCross matchedRunway : UInt64) :
    Assessment.Reply (approved ≤ 1 ∧ matchedPoint ≤ 1 ∧ crossing ≤ 1 ∧ verbal ≤ 1 ∧ startsCross ≤ 1 ∧
        matchedRunway ≤ 1)
      (Authority (approved = 1) (matchedPoint = 1) (crossing = 1) (verbal = 1) (startsCross = 1)
        (matchedRunway = 1))
      (authority approved matchedPoint crossing verbal startsCross matchedRunway) := by
  unfold authority Authority
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem completion_exact (verbal visual directive : UInt64) :
    Assessment.Reply (verbal ≤ 1 ∧ visual ≤ 1 ∧ directive ≤ 1)
      (Completion (verbal = 1) (visual = 1) (directive = 1))
      (completion verbal visual directive) := by
  unfold completion Completion
  apply Assessment.evaluate
  intro hv
  rfl

theorem frequency_exact (directLocal ground coordinated directed : UInt64) :
    Assessment.Reply (directLocal ≤ 1 ∧ ground ≤ 1 ∧ coordinated ≤ 1 ∧ directed ≤ 1)
      (Frequency (directLocal = 1) (ground = 1) (coordinated = 1) (directed = 1))
      (frequency directLocal ground coordinated directed) := by
  unfold frequency Frequency
  apply Assessment.evaluate
  intro hv
  rfl

theorem activation_exact (alreadyActive coordinated : UInt64) :
    Assessment.Reply (alreadyActive ≤ 1 ∧ coordinated ≤ 1)
      (Activation (alreadyActive = 1) (coordinated = 1))
      (activation alreadyActive coordinated) := by
  unfold activation Activation
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem exchange_exact (identified locations intersection method : UInt64) :
    Assessment.Reply (identified ≤ 1 ∧ locations ≤ 1 ∧ intersection ≤ 1 ∧ 1 ≤ method ∧ method ≤ 4)
      (Exchange (identified = 1) (locations = 1) (intersection = 1) method.toNat)
      (exchange identified locations intersection method) := by
  unfold exchange Exchange
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem method_exact (agreement specific radio light : UInt64) :
    Assessment.Reply (agreement ≤ 1 ∧ specific ≤ 1 ∧ radio ≤ 1 ∧ light ≤ 1)
      (Method (agreement = 1) (specific = 1) (radio = 1) (light = 1))
      (method agreement specific radio light) := by
  unfold method Method
  apply Assessment.evaluate
  intro hv
  rfl

theorem follow_exact (observed complying unambiguous crossing clearance held : UInt64) :
    Assessment.Reply (observed ≤ 1 ∧ complying ≤ 1 ∧ unambiguous ≤ 1 ∧ crossing ≤ 1 ∧ clearance ≤ 1 ∧
        held ≤ 1)
      (Follow (observed = 1) (complying = 1) (unambiguous = 1) (crossing = 1) (clearance = 1) (held = 1))
      (follow observed complying unambiguous crossing clearance held) := by
  unfold follow Follow
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem condition_exact (arrivalMovement departureRoll : UInt64) :
    Assessment.Reply (arrivalMovement ≤ 1 ∧ departureRoll ≤ 1)
      (Condition (arrivalMovement = 1) (departureRoll = 1))
      (condition arrivalMovement departureRoll) := by
  unfold condition Condition
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem checks_exact (specific unrestricted holdRequired holdGiven : UInt64) :
    Assessment.Reply (specific ≤ 1 ∧ unrestricted ≤ 1 ∧ holdRequired ≤ 1 ∧ holdGiven ≤ 1)
      (Checks (specific = 1) (unrestricted = 1) (holdRequired = 1) (holdGiven = 1))
      (checks specific unrestricted holdRequired holdGiven) := by
  unfold checks Checks
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem prefixType_exact (aircraft runway wordCode appropriate : UInt64) :
    Assessment.Reply (aircraft ≤ 1 ∧ runway ≤ 1 ∧ 1 ≤ wordCode ∧ wordCode ≤ 5 ∧ appropriate ≤ 1)
      (PrefixType (aircraft = 1) (runway = 1) wordCode.toNat (appropriate = 1))
      (prefixType aircraft runway wordCode appropriate) := by
  unfold prefixType PrefixType
  apply Assessment.evaluate
  intro hv
  simp only [ne_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem lengthDue_exact (requested military applicableDirective givenLength : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ military ≤ 1 ∧ applicableDirective ≤ 1 ∧ givenLength ≤ 1)
      (LengthDue (requested = 1) (military = 1) (applicableDirective = 1) (givenLength = 1))
      (lengthDue requested military applicableDirective givenLength) := by
  unfold lengthDue LengthDue
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem distance_exact (measured announced actualMeasurement : UInt64) :
    Assessment.Reply (actualMeasurement ≤ 1)
      (Distance measured.toNat announced.toNat (actualMeasurement = 1))
      (distance measured announced actualMeasurement) := by
  unfold distance Distance
  apply Assessment.evaluate
  intro hv
  have h : measured % 50 ≤ measured := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  simp only [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ h, UInt64.toNat_mod, UInt64.reduceToNat]
  omega

theorem fullLength_exact (temporary permanent published : UInt64) :
    Assessment.Reply (temporary ≤ 1 ∧ permanent ≤ 1 ∧ published ≤ 1)
      (FullLength (temporary = 1) (permanent = 1) (published = 1))
      (fullLength temporary permanent published) := by
  unfold fullLength FullLength
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem route_exact (aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies :
        UInt64) :
    Assessment.Reply (aircraftToRunway ≤ 1 ∧ runwayFirst ≤ 1 ∧ assignmentConfirmed ≤ 1 ∧ specific ≤ 1 ∧
        omitted ≤ 1 ∧ exceptionApplies ≤ 1)
      (Route (aircraftToRunway = 1) (runwayFirst = 1) (assignmentConfirmed = 1) (specific = 1) (omitted =
        1) (exceptionApplies = 1))
      (route aircraftToRunway runwayFirst assignmentConfirmed specific omitted exceptionApplies) := by
  unfold route Route
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem limit_exact (runway toPoint fullRoute thenHold instructed : UInt64) :
    Assessment.Reply (runway ≤ 1 ∧ toPoint ≤ 1 ∧ fullRoute ≤ 1 ∧ thenHold ≤ 1 ∧ instructed ≤ 1)
      (Limit (runway = 1) (toPoint = 1) (fullRoute = 1) (thenHold = 1) (instructed = 1))
      (limit runway toPoint fullRoute thenHold instructed) := by
  unfold limit Limit
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem afterCrossing_exact (specificPoint previouslyIssued issuedAfter : UInt64) :
    Assessment.Reply (specificPoint ≤ 1 ∧ previouslyIssued ≤ 1 ∧ issuedAfter ≤ 1)
      (AfterCrossing (specificPoint = 1) (previouslyIssued = 1) (issuedAfter = 1))
      (afterCrossing specificPoint previouslyIssued issuedAfter) := by
  unfold afterCrossing AfterCrossing
  apply Assessment.evaluate
  intro hv
  rfl

theorem progressive_exact (requested conditions reducedVisibility provided : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ conditions ≤ 1 ∧ reducedVisibility ≤ 1 ∧ provided ≤ 1)
      (Progressive (requested = 1) (conditions = 1) (reducedVisibility = 1) (provided = 1))
      (progressive requested conditions reducedVisibility provided) := by
  unfold progressive Progressive
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem urgency_exact (withoutDelay trafficNeeded trafficGiven : UInt64) :
    Assessment.Reply (withoutDelay ≤ 1 ∧ trafficNeeded ≤ 1 ∧ trafficGiven ≤ 1)
      (Urgency (withoutDelay = 1) (trafficNeeded = 1) (trafficGiven = 1))
      (urgency withoutDelay trafficNeeded trafficGiven) := by
  unfold urgency Urgency
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem approachHold_exact (hold namedRunway namedArea : UInt64) :
    Assessment.Reply (hold ≤ 1 ∧ namedRunway ≤ 1 ∧ namedArea ≤ 1)
      (ApproachHold (hold = 1) (namedRunway = 1) (namedArea = 1))
      (approachHold hold namedRunway namedArea) := by
  unfold approachHold ApproachHold
  apply Assessment.evaluate
  intro hv
  rfl

theorem power_exact (heavy excess : UInt64) :
    Assessment.Reply (heavy ≤ 1 ∧ excess ≤ 1)
      (Power (heavy = 1) (excess = 1))
      (power heavy excess) := by
  unfold power Power
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem wash_exact (susceptible close taxiing : UInt64) :
    Assessment.Reply (susceptible ≤ 1 ∧ close ≤ 1 ∧ taxiing ≤ 1)
      (Wash (susceptible = 1) (close = 1) (taxiing = 1))
      (wash susceptible close taxiing) := by
  unfold wash Wash
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem proximity_exact (holdRunway holdPoint trafficNeeded trafficGiven : UInt64) :
    Assessment.Reply (holdRunway ≤ 1 ∧ holdPoint ≤ 1 ∧ trafficNeeded ≤ 1 ∧ trafficGiven ≤ 1)
      (Proximity (holdRunway = 1) (holdPoint = 1) (trafficNeeded = 1) (trafficGiven = 1))
      (proximity holdRunway holdPoint trafficNeeded trafficGiven) := by
  unfold proximity Proximity
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Instruction
