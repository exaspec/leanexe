module

public import Demos.ATC.Radio

@[expose] public section

namespace Demos.ATC.Radio

theorem destination_exact (same guidance named functionGiven : UInt64) :
    Assessment.Reply (same ≤ 1 ∧ guidance ≤ 1 ∧ named ≤ 1 ∧ functionGiven ≤ 1)
      (Destination (same = 1) (guidance = 1) (named = 1) (functionGiven = 1))
      (destination same guidance named functionGiven) := by
  unfold destination Destination
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem frequency_exact (form ground121 fss departureKnown localKnown : UInt64) :
    Assessment.Reply (1 ≤ form ∧ form ≤ 3 ∧ ground121 ≤ 1 ∧ fss ≤ 1 ∧ departureKnown ≤ 1 ∧ localKnown ≤
        1)
      (Frequency form.toNat (ground121 = 1) (fss = 1) (departureKnown = 1) (localKnown = 1))
      (frequency form ground121 fss departureKnown localKnown) := by
  unfold frequency Frequency
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem timing_exact (immediate trigger : UInt64) :
    Assessment.Reply (immediate ≤ 1 ∧ trigger ≤ 1)
      (Timing (immediate = 1) (trigger = 1))
      (timing immediate trigger) := by
  unfold timing Timing
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem voice_exact (eram audio indicationCurrent : UInt64) :
    Assessment.Reply (eram ≤ 1 ∧ audio ≤ 1 ∧ indicationCurrent ≤ 1)
      (Voice (eram = 1) (audio = 1) (indicationCurrent = 1))
      (voice eram audio indicationCurrent) := by
  unfold voice Voice
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem monitor_exact (onGround advantage coordinated : UInt64) :
    Assessment.Reply (onGround ≤ 1 ∧ advantage ≤ 1 ∧ coordinated ≤ 1)
      (Monitor (onGround = 1) (advantage = 1) (coordinated = 1))
      (monitor onGround advantage coordinated) := by
  unfold monitor Monitor
  apply Assessment.evaluate
  intro hv
  rfl

theorem retained_exact (multiple stays identified myFrequency fullFrequency : UInt64) :
    Assessment.Reply (multiple ≤ 1 ∧ stays ≤ 1 ∧ identified ≤ 1 ∧ myFrequency ≤ 1 ∧ fullFrequency ≤ 1)
      (Retained (multiple = 1) (stays = 1) (identified = 1) (myFrequency = 1) (fullFrequency = 1))
      (retained multiple stays identified myFrequency fullFrequency) := by
  unfold retained Retained
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem relay_exact (single phase change needed possible relayed : UInt64) :
    Assessment.Reply (single ≤ 1 ∧ phase ≤ 1 ∧ change ≤ 1 ∧ needed ≤ 1 ∧ possible ≤ 1 ∧ relayed ≤ 1)
      (Relay (single = 1) (phase = 1) (change = 1) (needed = 1) (possible = 1) (relayed = 1))
      (relay single phase change needed possible relayed) := by
  unfold relay Relay
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem remain_exact (retain expects remainWords : UInt64) :
    Assessment.Reply (retain ≤ 1 ∧ expects ≤ 1 ∧ remainWords ≤ 1)
      (Remain (retain = 1) (expects = 1) (remainWords = 1))
      (remain retain expects remainWords) := by
  unfold remain Remain
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem response_exact (acknowledged hold readsBack correct identified : UInt64) :
    Assessment.Reply (acknowledged ≤ 1 ∧ hold ≤ 1 ∧ readsBack ≤ 1 ∧ correct ≤ 1 ∧ identified ≤ 1)
      (Response (acknowledged = 1) (hold = 1) (readsBack = 1) (correct = 1) (identified = 1))
      (response acknowledged hold readsBack correct identified) := by
  unfold response Response
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem message_exact (initial aircraft unit inOrder overDue replyObvious overSent : UInt64) :
    Assessment.Reply (initial ≤ 1 ∧ aircraft ≤ 1 ∧ unit ≤ 1 ∧ inOrder ≤ 1 ∧ overDue ≤ 1 ∧ replyObvious ≤
        1 ∧ overSent ≤ 1)
      (Message (initial = 1) (aircraft = 1) (unit = 1) (inOrder = 1) (overDue = 1) (replyObvious = 1)
        (overSent = 1))
      (message initial aircraft unit inOrder overDue replyObvious overSent) := by
  unfold message Message
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem immediateMessage_exact (short assured : UInt64) :
    Assessment.Reply (short ≤ 1 ∧ assured ≤ 1)
      (ImmediateMessage (short = 1) (assured = 1))
      (immediateMessage short assured) := by
  unfold immediateMessage ImmediateMessage
  apply Assessment.evaluate
  intro hv
  rfl

theorem abbreviation_exact (usCivilRegistration established similar prefixAndLastThree : UInt64) :
    Assessment.Reply (usCivilRegistration ≤ 1 ∧ established ≤ 1 ∧ similar ≤ 1 ∧ prefixAndLastThree ≤ 1)
      (Abbreviation (usCivilRegistration = 1) (established = 1) (similar = 1) (prefixAndLastThree = 1))
      (abbreviation usCivilRegistration established similar prefixAndLastThree) := by
  unfold abbreviation Abbreviation
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem weight_exact (category exceptionApplies spoken : UInt64) :
    Assessment.Reply (1 ≤ category ∧ category ≤ 3 ∧ exceptionApplies ≤ 1 ∧ 1 ≤ spoken ∧ spoken ≤ 3)
      (Weight category.toNat (exceptionApplies = 1) spoken.toNat)
      (weight category exceptionApplies spoken) := by
  unfold weight Weight
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem distinguish_exact (full emphasis callSigns repeated pilotsAdvised : UInt64) :
    Assessment.Reply (full ≤ 1 ∧ emphasis ≤ 1 ∧ callSigns ≤ 1 ∧ repeated ≤ 1 ∧ pilotsAdvised ≤ 1)
      (Distinguish (full = 1) (emphasis = 1) (callSigns = 1) (repeated = 1) (pilotsAdvised = 1))
      (distinguish full emphasis callSigns repeated pilotsAdvised) := by
  unfold distinguish Distinguish
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem supervisor_exact (duplicate similar simultaneous notified : UInt64) :
    Assessment.Reply (duplicate ≤ 1 ∧ similar ≤ 1 ∧ simultaneous ≤ 1 ∧ notified ≤ 1)
      (Supervisor (duplicate = 1) (similar = 1) (simultaneous = 1) (notified = 1))
      (supervisor duplicate similar simultaneous notified) := by
  unfold supervisor Supervisor
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem identity_exact (established similar matchesInitial correct : UInt64) :
    Assessment.Reply (established ≤ 1 ∧ similar ≤ 1 ∧ matchesInitial ≤ 1 ∧ correct ≤ 1)
      (Identity (established = 1) (similar = 1) (matchesInitial = 1) (correct = 1))
      (identity established similar matchesInitial correct) := by
  unfold identity Identity
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem registration_exact (prefixCode usedByPilot phonetic : UInt64) :
    Assessment.Reply (1 ≤ prefixCode ∧ prefixCode ≤ 3 ∧ usedByPilot ≤ 1 ∧ phonetic ≤ 1)
      (Registration prefixCode.toNat (usedByPilot = 1) (phonetic = 1))
      (registration prefixCode usedByPilot phonetic) := by
  unfold registration Registration
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem carrier_exact (foreignFlight telephony correctNumber form clarity pilotDigits : UInt64) :
    Assessment.Reply (foreignFlight ≤ 1 ∧ telephony ≤ 1 ∧ correctNumber ≤ 1 ∧ 1 ≤ form ∧ form ≤ 3 ∧
        clarity ≤ 1 ∧ pilotDigits ≤ 1)
      (Carrier (foreignFlight = 1) (telephony = 1) (correctNumber = 1) form.toNat (clarity = 1)
        (pilotDigits = 1))
      (carrier foreignFlight telephony correctNumber form clarity pilotDigits) := by
  unfold carrier Carrier
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem foreignRegistry_exact (full placeholder mistakenPrefix : UInt64) :
    Assessment.Reply (full ≤ 1 ∧ placeholder ≤ 1 ∧ mistakenPrefix ≤ 1)
      (ForeignRegistry (full = 1) (placeholder = 1) (mistakenPrefix = 1))
      (foreignRegistry full placeholder mistakenPrefix) := by
  unfold foreignRegistry ForeignRegistry
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem foreignService_exact (listed telephony flightDigits countryService separate : UInt64) :
    Assessment.Reply (listed ≤ 1 ∧ telephony ≤ 1 ∧ flightDigits ≤ 1 ∧ countryService ≤ 1 ∧ separate ≤ 1)
      (ForeignService (listed = 1) (telephony = 1) (flightDigits = 1) (countryService = 1) (separate =
        1))
      (foreignService listed telephony flightDigits countryService separate) := by
  unfold foreignService ForeignService
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem taxiId_exact (initial usedByPilot tango number : UInt64) :
    Assessment.Reply (initial ≤ 1 ∧ usedByPilot ≤ 1 ∧ tango ≤ 1 ∧ number ≤ 1)
      (TaxiId (initial = 1) (usedByPilot = 1) (tango = 1) (number = 1))
      (taxiId initial usedByPilot tango number) := by
  unfold taxiId TaxiId
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem ambulance_exact (carrierFlight usedByPilot medevac groupNumber registrationSpoken : UInt64) :
    Assessment.Reply (carrierFlight ≤ 1 ∧ usedByPilot ≤ 1 ∧ medevac ≤ 1 ∧ groupNumber ≤ 1 ∧
        registrationSpoken ≤ 1)
      (Ambulance (carrierFlight = 1) (usedByPilot = 1) (medevac = 1) (groupNumber = 1)
        (registrationSpoken = 1))
      (ambulance carrierFlight usedByPilot medevac groupNumber registrationSpoken) := by
  unfold ambulance Ambulance
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem pilotName_exact (special emergency : UInt64) :
    Assessment.Reply (special ≤ 1 ∧ emergency ≤ 1)
      (PilotName (special = 1) (emergency = 1))
      (pilotName special emergency) := by
  unfold pilotName PilotName
  apply Assessment.evaluate
  intro hv
  rfl

theorem assignment_exact (coordinator towerSeparation towerFlows coordinatorFlows : UInt64) :
    Assessment.Reply (coordinator ≤ 1 ∧ towerSeparation ≤ 1 ∧ towerFlows ≤ 1 ∧ coordinatorFlows ≤ 1)
      (Assignment (coordinator = 1) (towerSeparation = 1) (towerFlows = 1) (coordinatorFlows = 1))
      (assignment coordinator towerSeparation towerFlows coordinatorFlows) := by
  unfold assignment Assignment
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem associate_exact (acted immediate : UInt64) :
    Assessment.Reply (acted ≤ 1 ∧ immediate ≤ 1)
      (Associate (acted = 1) (immediate = 1))
      (associate acted immediate) := by
  unfold associate Associate
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem markings_exact (computerDue computerDone stripDue stripDone : UInt64) :
    Assessment.Reply (computerDue ≤ 1 ∧ computerDone ≤ 1 ∧ stripDue ≤ 1 ∧ stripDone ≤ 1)
      (Markings (computerDue = 1) (computerDone = 1) (stripDue = 1) (stripDone = 1))
      (markings computerDue computerDone stripDue stripDone) := by
  unfold markings Markings
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Radio
