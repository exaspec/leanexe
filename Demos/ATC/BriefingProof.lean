module

public import Demos.ATC.Briefing

@[expose] public section

namespace Demos.ATC.Briefing

theorem source_exact (instrument station millibars askedNearest : UInt64) :
    Assessment.Reply (instrument ≤ 1 ∧ station ≤ 1 ∧ millibars ≤ 1 ∧ askedNearest ≤ 1)
      (Source (instrument = 1) (station = 1) (millibars = 1) (askedNearest = 1))
      (source instrument station millibars askedNearest) := by
  unfold source Source
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem altimeter_exact (military estimated labeled otherAirport identified : UInt64) :
    Assessment.Reply (military ≤ 1 ∧ estimated ≤ 1 ∧ labeled ≤ 1 ∧ otherAirport ≤ 1 ∧ identified ≤ 1)
      (Altimeter (military = 1) (estimated = 1) (labeled = 1) (otherAirport = 1) (identified = 1))
      (altimeter military estimated labeled otherAirport identified) := by
  unfold altimeter Altimeter
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem outbound_exact (specificRequest written scheduled givenSetting : UInt64) :
    Assessment.Reply (specificRequest ≤ 1 ∧ written ≤ 1 ∧ scheduled ≤ 1 ∧ givenSetting ≤ 1)
      (Outbound (specificRequest = 1) (written = 1) (scheduled = 1) (givenSetting = 1))
      (outbound specificRequest written scheduled givenSetting) := by
  unfold outbound Outbound
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem inbound_exact (tower sequenced vectors timely : UInt64) :
    Assessment.Reply (tower ≤ 1 ∧ sequenced ≤ 1 ∧ vectors ≤ 1 ∧ timely ≤ 1)
      (Inbound (tower = 1) (sequenced = 1) (vectors = 1) (timely = 1))
      (inbound tower sequenced vectors timely) := by
  unfold inbound Inbound
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem falling_exact (nonprecision rapid changes practical : UInt64) :
    Assessment.Reply (nonprecision ≤ 1 ∧ rapid ≤ 1 ∧ changes ≤ 1 ∧ practical ≤ 1)
      (Falling (nonprecision = 1) (rapid = 1) (changes = 1) (practical = 1))
      (falling nonprecision rapid changes practical) := by
  unfold falling Falling
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem obtain_exact (otherSource instructed : UInt64) :
    Assessment.Reply (otherSource ≤ 1 ∧ instructed ≤ 1)
      (Obtain (otherSource = 1) (instructed = 1))
      (obtain otherSource instructed) := by
  unfold obtain Obtain
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem windSource_exact (dial shear automated : UInt64) :
    Assessment.Reply (dial ≤ 1 ∧ shear ≤ 1 ∧ automated ≤ 1)
      (WindSource (dial = 1) (shear = 1) (automated = 1))
      (windSource dial shear automated) := by
  unfold windSource WindSource
  apply Assessment.evaluate
  intro hv
  rfl

theorem timeRequest_exact (requested provided : UInt64) :
    Assessment.Reply (requested ≤ 1 ∧ provided ≤ 1)
      (TimeRequest (requested = 1) (provided = 1))
      (timeRequest requested provided) := by
  unfold timeRequest TimeRequest
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem outWeather_exact (official ifr belowVfr belowTakeoff ceiling visibility : UInt64) :
    Assessment.Reply (official ≤ 1 ∧ ifr ≤ 1 ∧ belowVfr ≤ 1 ∧ belowTakeoff ≤ 1 ∧ ceiling ≤ 1 ∧ visibility
        ≤ 1)
      (OutWeather (official = 1) (ifr = 1) (belowVfr = 1) (belowTakeoff = 1) (ceiling = 1) (visibility =
        1))
      (outWeather official ifr belowVfr belowTakeoff ceiling visibility) := by
  unfold outWeather OutWeather
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem density_exact (usaf applicable advised : UInt64) :
    Assessment.Reply (usaf ≤ 1 ∧ applicable ≤ 1 ∧ advised ≤ 1)
      (Density (usaf = 1) (applicable = 1) (advised = 1))
      (density usaf applicable advised) := by
  unfold density Density
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem taxiRoute_exact (specific concise understandable : UInt64) :
    Assessment.Reply (specific ≤ 1 ∧ concise ≤ 1 ∧ understandable ≤ 1)
      (TaxiRoute (specific = 1) (concise = 1) (understandable = 1))
      (taxiRoute specific concise understandable) := by
  unfold taxiRoute TaxiRoute
  apply Assessment.evaluate
  intro hv
  rfl

theorem shortNotice_exact (arrival temporary permanent available reported numberAndWord : UInt64) :
    Assessment.Reply (arrival ≤ 1 ∧ temporary ≤ 1 ∧ permanent ≤ 1 ∧ available ≤ 1 ∧ reported ≤ 1 ∧
        numberAndWord ≤ 1)
      (ShortNotice (arrival = 1) (temporary = 1) (permanent = 1) (available = 1) (reported = 1)
        (numberAndWord = 1))
      (shortNotice arrival temporary permanent available reported numberAndWord) := by
  unfold shortNotice ShortNotice
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem gateTime_exact (applicable expected : UInt64) :
    Assessment.Reply (applicable ≤ 1 ∧ expected ≤ 1)
      (GateTime (applicable = 1) (expected = 1))
      (gateTime applicable expected) := by
  unfold gateTime GateTime
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem startup_exact (applicable engines ready : UInt64) :
    Assessment.Reply (applicable ≤ 1 ∧ engines ≤ 1 ∧ ready ≤ 1)
      (Startup (applicable = 1) (engines = 1) (ready = 1))
      (startup applicable engines ready) := by
  unfold startup Startup
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem delayArea_exact (applicable request room traffic approved : UInt64) :
    Assessment.Reply (applicable ≤ 1 ∧ request ≤ 1 ∧ room ≤ 1 ∧ traffic ≤ 1 ∧ approved ≤ 1)
      (DelayArea (applicable = 1) (request = 1) (room = 1) (traffic = 1) (approved = 1))
      (delayArea applicable request room traffic approved) := by
  unfold delayArea DelayArea
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem ended_exact (applicable allNotified : UInt64) :
    Assessment.Reply (applicable ≤ 1 ∧ allNotified ≤ 1)
      (Ended (applicable = 1) (allNotified = 1))
      (ended applicable allNotified) := by
  unfold ended Ended
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem frequency_exact (sid published issued beacon : UInt64) :
    Assessment.Reply (sid ≤ 1 ∧ published ≤ 1 ∧ issued ≤ 1 ∧ beacon ≤ 1)
      (Frequency (sid = 1) (published = 1) (issued = 1) (beacon = 1))
      (frequency sid published issued beacon) := by
  unfold frequency Frequency
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem milChange_exact (ifr militaryTurbine transportCargo change : UInt64) :
    Assessment.Reply (ifr ≤ 1 ∧ militaryTurbine ≤ 1 ∧ transportCargo ≤ 1 ∧ change ≤ 1)
      (MilChange (ifr = 1) (militaryTurbine = 1) (transportCargo = 1) (change = 1))
      (milChange ifr militaryTurbine transportCargo change) := by
  unfold milChange MilChange
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem urgent_exact (canOverride departure emergency : UInt64) :
    Assessment.Reply (canOverride ≤ 1 ∧ departure ≤ 1 ∧ emergency ≤ 1)
      (Urgent (canOverride = 1) (departure = 1) (emergency = 1))
      (urgent canOverride departure emergency) := by
  unfold urgent Urgent
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem formation_exact (usafTower ifr military transportCargo inFormation : UInt64) :
    Assessment.Reply (usafTower ≤ 1 ∧ ifr ≤ 1 ∧ military ≤ 1 ∧ transportCargo ≤ 1 ∧ inFormation ≤ 1)
      (Formation (usafTower = 1) (ifr = 1) (military = 1) (transportCargo = 1) (inFormation = 1))
      (formation usafTower ifr military transportCargo inFormation) := by
  unfold formation Formation
  apply Assessment.evaluate
  intro hv
  rfl

theorem contact_exact (civil militaryTransportCargo aboutHalf further directed : UInt64) :
    Assessment.Reply (civil ≤ 1 ∧ militaryTransportCargo ≤ 1 ∧ aboutHalf ≤ 1 ∧ further ≤ 1 ∧ directed ≤
        1)
      (Contact (civil = 1) (militaryTransportCargo = 1) (aboutHalf = 1) (further = 1) (directed = 1))
      (contact civil militaryTransportCargo aboutHalf further directed) := by
  unfold contact Contact
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem radio_exact (transportCargo height radioChange beaconChange : UInt64) :
    Assessment.Reply (transportCargo ≤ 1 ∧ radioChange ≤ 1 ∧ beaconChange ≤ 1)
      (Radio (transportCargo = 1) height.toNat (radioChange = 1) (beaconChange = 1))
      (radio transportCargo height radioChange beaconChange) := by
  unfold radio Radio
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem clearance_exact (runwayFirst cleared military wind : UInt64) :
    Assessment.Reply (runwayFirst ≤ 1 ∧ cleared ≤ 1 ∧ military ≤ 1 ∧ wind ≤ 1)
      (Clearance (runwayFirst = 1) (cleared = 1) (military = 1) (wind = 1))
      (clearance runwayFirst cleared military wind) := by
  unfold clearance Clearance
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem finalTraffic_exact (inRange differentFrequency departureAdvised arrivalAdvised : UInt64) :
    Assessment.Reply (inRange ≤ 1 ∧ differentFrequency ≤ 1 ∧ departureAdvised ≤ 1 ∧ arrivalAdvised ≤ 1)
      (FinalTraffic (inRange = 1) (differentFrequency = 1) (departureAdvised = 1) (arrivalAdvised = 1))
      (finalTraffic inRange differentFrequency departureAdvised arrivalAdvised) := by
  unfold finalTraffic FinalTraffic
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem pattern_exact (leftCircle specific : UInt64) :
    Assessment.Reply (leftCircle ≤ 1 ∧ specific ≤ 1)
      (Pattern (leftCircle = 1) (specific = 1))
      (pattern leftCircle specific) := by
  unfold pattern Pattern
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem extraInfo_exact (due supplied : UInt64) :
    Assessment.Reply (due ≤ 1 ∧ supplied ≤ 1)
      (ExtraInfo (due = 1) (supplied = 1))
      (extraInfo due supplied) := by
  unfold extraInfo ExtraInfo
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem fix_exact (leg prominent recognizable : UInt64) :
    Assessment.Reply (leg ≤ 1 ∧ prominent ≤ 1 ∧ recognizable ≤ 1)
      (Fix (leg = 1) (prominent = 1) (recognizable = 1))
      (fix leg prominent recognizable) := by
  unfold fix Fix
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem inWeather_exact (ceilingLow visibilityLow ceiling visibility : UInt64) :
    Assessment.Reply (ceilingLow ≤ 1 ∧ visibilityLow ≤ 1 ∧ ceiling ≤ 1 ∧ visibility ≤ 1)
      (InWeather (ceilingLow = 1) (visibilityLow = 1) (ceiling = 1) (visibility = 1))
      (inWeather ceilingLow visibilityLow ceiling visibility) := by
  unfold inWeather InWeather
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem forwardInfo_exact (applicable agreement directive sent : UInt64) :
    Assessment.Reply (applicable ≤ 1 ∧ agreement ≤ 1 ∧ directive ≤ 1 ∧ sent ≤ 1)
      (ForwardInfo (applicable = 1) (agreement = 1) (directive = 1) (sent = 1))
      (forwardInfo applicable agreement directive sent) := by
  unfold forwardInfo ForwardInfo
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem changed_exact (ceiling visibility belowCircling differsAtis differsForwarded currentIssued :
        UInt64) :
    Assessment.Reply (belowCircling ≤ 1 ∧ differsAtis ≤ 1 ∧ differsForwarded ≤ 1 ∧ currentIssued ≤ 1)
      (Changed ceiling.toNat visibility.toNat (belowCircling = 1) (differsAtis = 1) (differsForwarded =
        1) (currentIssued = 1))
      (changed ceiling visibility belowCircling differsAtis differsForwarded currentIssued) := by
  unfold changed Changed
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

end Demos.ATC.Briefing
