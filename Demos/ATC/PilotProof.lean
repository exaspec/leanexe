module

public import Demos.ATC.Pilot

@[expose] public section

namespace Demos.ATC.Pilot

theorem identifies_exact (tail kind place visit toTail forKind atPlace onVisit valid : UInt64) :
    Assessment.Reply (valid ≤ 1)
      (Identifies tail.toNat kind.toNat place.toNat visit.toNat toTail.toNat forKind.toNat atPlace.toNat
        onVisit.toNat (valid = 1))
      (identifies tail kind place visit toTail forKind atPlace onVisit valid) := by
  unfold identifies Identifies
  apply Assessment.evaluate
  intro hv
  simp only [← UInt64.toNat_inj]

theorem clearance_exact (tower applicable received appropriate : UInt64) :
    Assessment.Reply (tower ≤ 1 ∧ applicable ≤ 1 ∧ received ≤ 1 ∧ appropriate ≤ 1)
      (Clearance (tower = 1) (applicable = 1) (received = 1) (appropriate = 1))
      (clearance tower applicable received appropriate) := by
  unfold clearance Clearance
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem deviation_exact (obtained differs amended emergency advisory : UInt64) :
    Assessment.Reply (obtained ≤ 1 ∧ differs ≤ 1 ∧ amended ≤ 1 ∧ emergency ≤ 1 ∧ advisory ≤ 1)
      (Deviation (obtained = 1) (differs = 1) (amended = 1) (emergency = 1) (advisory = 1))
      (deviation obtained differs amended emergency advisory) := by
  unfold deviation Deviation
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem clarify_exact (uncertain requested immediate : UInt64) :
    Assessment.Reply (uncertain ≤ 1 ∧ requested ≤ 1 ∧ immediate ≤ 1)
      (Clarify (uncertain = 1) (requested = 1) (immediate = 1))
      (clarify uncertain requested immediate) := by
  unfold clarify Clarify
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem instruction_exact (controlled contrary emergency : UInt64) :
    Assessment.Reply (controlled ≤ 1 ∧ contrary ≤ 1 ∧ emergency ≤ 1)
      (Instruction (controlled = 1) (contrary = 1) (emergency = 1))
      (instruction controlled contrary emergency) := by
  unfold instruction Instruction
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem notify_exact (deviated emergency advisory notified asap : UInt64) :
    Assessment.Reply (deviated ≤ 1 ∧ emergency ≤ 1 ∧ advisory ≤ 1 ∧ notified ≤ 1 ∧ asap ≤ 1)
      (Notify (deviated = 1) (emergency = 1) (advisory = 1) (notified = 1) (asap = 1))
      (notify deviated emergency advisory notified asap) := by
  unfold notify Notify
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem priority_exact (priorityGiven requested detailed manager elapsed : UInt64) :
    Assessment.Reply (priorityGiven ≤ 1 ∧ requested ≤ 1 ∧ detailed ≤ 1 ∧ manager ≤ 1)
      (Priority (priorityGiven = 1) (requested = 1) (detailed = 1) (manager = 1) elapsed.toNat)
      (priority priorityGiven requested detailed manager elapsed) := by
  unfold priority Priority
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem radar_exact (other uses radarPurpose authorized : UInt64) :
    Assessment.Reply (other ≤ 1 ∧ uses ≤ 1 ∧ radarPurpose ≤ 1 ∧ authorized ≤ 1)
      (Radar (other = 1) (uses = 1) (radarPurpose = 1) (authorized = 1))
      (radar other uses radarPurpose authorized) := by
  unfold radar Radar
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem cancelPlan_exact (classA vfrWeather : UInt64) :
    Assessment.Reply (classA ≤ 1 ∧ vfrWeather ≤ 1)
      (CancelPlan (classA = 1) (vfrWeather = 1))
      (cancelPlan classA vfrWeather) := by
  unfold cancelPlan CancelPlan
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem immediate_exact (inFlight emergency urgent necessary : UInt64) :
    Assessment.Reply (inFlight ≤ 1 ∧ emergency ≤ 1 ∧ urgent ≤ 1 ∧ necessary ≤ 1)
      (Immediate (inFlight = 1) (emergency = 1) (urgent = 1) (necessary = 1))
      (immediate inFlight emergency urgent necessary) := by
  unfold immediate Immediate
  apply Assessment.evaluate
  intro hv
  rfl

theorem written_exact (deviated requested writtenReport sentAdministrator : UInt64) :
    Assessment.Reply (deviated ≤ 1 ∧ requested ≤ 1 ∧ writtenReport ≤ 1 ∧ sentAdministrator ≤ 1)
      (Written (deviated = 1) (requested = 1) (writtenReport = 1) (sentAdministrator = 1))
      (written deviated requested writtenReport sentAdministrator) := by
  unfold written Written
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem care_exact (navigation commercialSurface careless reckless endangers : UInt64) :
    Assessment.Reply (navigation ≤ 1 ∧ commercialSurface ≤ 1 ∧ careless ≤ 1 ∧ reckless ≤ 1 ∧ endangers ≤
        1)
      (Care (navigation = 1) (commercialSurface = 1) (careless = 1) (reckless = 1) (endangers = 1))
      (care navigation commercialSurface careless reckless endangers) := by
  unfold care Care
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem preflight_exact (ifr beyond allInformation weather fuel alternatives delays lengths : UInt64) :
    Assessment.Reply (ifr ≤ 1 ∧ beyond ≤ 1 ∧ allInformation ≤ 1 ∧ weather ≤ 1 ∧ fuel ≤ 1 ∧ alternatives ≤
        1 ∧ delays ≤ 1 ∧ lengths ≤ 1)
      (Preflight (ifr = 1) (beyond = 1) (allInformation = 1) (weather = 1) (fuel = 1) (alternatives = 1)
        (delays = 1) (lengths = 1))
      (preflight ifr beyond allInformation weather fuel alternatives delays lengths) := by
  unfold preflight Preflight
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem distance_exact (manualRequired usedManual reliable elevation slope weight wind temperature :
        UInt64) :
    Assessment.Reply (manualRequired ≤ 1 ∧ usedManual ≤ 1 ∧ reliable ≤ 1 ∧ elevation ≤ 1 ∧ slope ≤ 1 ∧
        weight ≤ 1 ∧ wind ≤ 1 ∧ temperature ≤ 1)
      (Distance (manualRequired = 1) (usedManual = 1) (reliable = 1) (elevation = 1) (slope = 1) (weight
        = 1) (wind = 1) (temperature = 1))
      (distance manualRequired usedManual reliable elevation slope weight wind temperature) := by
  unfold distance Distance
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem duties_exact (taxi takeoff landing requiredByCarrier performed essential : UInt64) :
    Assessment.Reply (taxi ≤ 1 ∧ takeoff ≤ 1 ∧ landing ≤ 1 ∧ requiredByCarrier ≤ 1 ∧ performed ≤ 1 ∧
        essential ≤ 1)
      (Duties (taxi = 1) (takeoff = 1) (landing = 1) (requiredByCarrier = 1) (performed = 1) (essential =
        1))
      (duties taxi takeoff landing requiredByCarrier performed essential) := by
  unfold duties Duties
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem distraction_exact (taxi takeoff landing distracting interferes engaged permitted : UInt64) :
    Assessment.Reply (taxi ≤ 1 ∧ takeoff ≤ 1 ∧ landing ≤ 1 ∧ distracting ≤ 1 ∧ interferes ≤ 1 ∧ engaged ≤
        1 ∧ permitted ≤ 1)
      (Distraction (taxi = 1) (takeoff = 1) (landing = 1) (distracting = 1) (interferes = 1) (engaged =
        1) (permitted = 1))
      (distraction taxi takeoff landing distracting interferes engaged permitted) := by
  unfold distraction Distraction
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

theorem devices_exact (flightTime atStation used allowed operations emergency safety employment approved
        : UInt64) :
    Assessment.Reply (flightTime ≤ 1 ∧ atStation ≤ 1 ∧ used ≤ 1 ∧ allowed ≤ 1 ∧ operations ≤ 1 ∧
        emergency ≤ 1 ∧ safety ≤ 1 ∧ employment ≤ 1 ∧ approved ≤ 1)
      (Devices (flightTime = 1) (atStation = 1) (used = 1) (allowed = 1) (operations = 1) (emergency = 1)
        (safety = 1) (employment = 1) (approved = 1))
      (devices flightTime atStation used allowed operations emergency safety employment approved) := by
  unfold devices Devices
  apply Assessment.evaluate
  intro hv
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj] at hv ⊢
  simp at hv ⊢ <;> omega

def confirmed (r : Request) (xs : List Request) : Bool :=
  xs.any fun x => identifies r.aircraft r.operation r.location r.sequence
    x.aircraft x.operation x.location x.sequence 1 == 1

theorem confirmed_iff (r : Request) (xs : List Request) :
    confirmed r xs = true ↔ Received r xs := by
  simp [confirmed, Received, identifies]

theorem received_iff_member (r : Request) (xs : List Request) :
    Received r xs ↔ r ∈ xs := by
  constructor
  · rintro ⟨x, hx, h⟩
    have eq : r = x := by cases r; cases x; simp_all
    exact eq.symm ▸ hx
  · exact fun h => ⟨r, h, rfl, rfl, rfl, rfl⟩

end Demos.ATC.Pilot
