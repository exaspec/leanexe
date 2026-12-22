module

public import Demos.ATC.TerminalMeaning

@[expose] public section

/-! Scenarios of the separation amendments, decided in the kernel on the typed rows of
`Demos/ATC/TerminalSpec.lean` and on the words of `Demos/ATC/Terminal.lean`: the boundaries at
FL180, 500 feet, 1000 feet, 2500 feet, and 1.5 NM, both methods of visual separation, a
helicopter crossing the flight path of an arrival against one following it, a prohibited
overtake, an advisory omitted to one addressee, and the exchange paths against ordered and
disordered histories.  Each scenario's reading in the terms of the request follows from the
theorems of `Demos/ATC/TerminalMeaning.lean`. -/

namespace Demos.ATC.Terminal.Cases

/-- Two aircraft at FL170 and FL175 in Class C airspace with every common condition of
§7-2-1a established; aircraft A is a helicopter that does not cross an arrival's flight path. -/
def visualOk : Visual :=
  ⟨170, 175, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .no, .classC, .yes, .no, .no,
    .no⟩

/-- A tower that sees both aircraft and meets every condition of §7-2-1a1, without successive
departures or adjacent tower operations. -/
def towerOk : Tower := ⟨.yes, .yes, .yes, .yes, .yes, .no, .missing, .no, .no, .missing⟩

/-- The controller-initiated exchange, with an approval, which is no step of that path, between
its steps. -/
def controllerHistory : List Event :=
  [.traffic true true true true, .sight, .approve, .instruct, .ack true true]

/-- A pilot method with the controller-initiated exchange, no converging courses, no transfer,
and no merge expected or observed. -/
def pilotOk : Pilot :=
  ⟨.yes, .yes, Paths.of controllerHistory, .no, .missing, .no, .missing, .no, 0, .missing, .no,
    0⟩

/-! FL180, under both methods. -/

theorem fl180 :
    verdictOf { visualOk with flightA := 179 }.findings = .met ∧
    verdictOf { visualOk with flightA := 180 }.findings = .failed ∧
    verdictOf { visualOk with flightA := 181 }.findings = .failed ∧
    verdictOf { visualOk with flightB := 180 }.findings = .failed ∧
    (Joint.ofTower { visualOk with flightA := 179 } towerOk).verdict = .met ∧
    (Joint.ofTower { visualOk with flightA := 180 } towerOk).verdict = .failed ∧
    (Joint.ofPilot { visualOk with flightA := 179 } pilotOk).verdict = .met ∧
    (Joint.ofPilot { visualOk with flightA := 180 } pilotOk).verdict = .failed := by
  decide +kernel

theorem fl180_words :
    visual 179 175 1 1 1 1 1 1 1 1 1 2 2 1 2 2 2 = (1, 9817068105, 0) ∧
    visual 180 175 1 1 1 1 1 1 1 1 1 2 2 1 2 2 2 = (2, 9817068106, 0) ∧
    visual 181 175 1 1 1 1 1 1 1 1 1 2 2 1 2 2 2 = (2, 9817068106, 0) ∧
    tower 1 1 1 1 1 2 0 2 2 0 = (1, 266825, 0) ∧
    joint 9817068105 266825 1 = (1, 9, 0) ∧ joint 9817068106 266825 1 = (2, 10, 0) := by
  decide +kernel

/-- The common conditions hold at FL179 and fail at FL180, in the request's terms. -/
theorem fl180_meaning :
    ({ visualOk with flightA := 179 } : Visual).Holds ∧
    ({ visualOk with flightA := 180 } : Visual).Fails := by
  exact ⟨(visual_met _).mp (by decide +kernel), (visual_failed _).mp (by decide +kernel)⟩

/-- `joint` refuses words that are the findings words of no row: a method word of no findings,
which a malformed call returns, a common word of no findings, an incomplete first visual finding,
which a comparison of flight levels never gives, and a tower word with an outside finding. -/
theorem joint_refusals :
    joint 9817068105 0 1 = (7, 0, 2) ∧ joint 0 266825 1 = (7, 0, 1) ∧
    joint 9817068105 0 2 = (7, 0, 2) ∧ joint 9817068107 266825 1 = (7, 0, 1) ∧
    joint 9817068105 397897 1 = (7, 0, 2) := by
  decide +kernel

/-! N JO 7110.801: crossing against following. -/

/-- A helicopter crossing the flight path of an arrival in Class C airspace excludes visual
separation; the same helicopter following in the same direction, or crossing in Class D, does
not. -/
theorem rotorcraft :
    verdictOf { visualOk with crossingA := .yes }.findings = .failed ∧
    verdictOf visualOk.findings = .met ∧
    verdictOf { visualOk with crossingA := .yes, airspace := .other }.findings = .met ∧
    verdictOf { visualOk with rotorB := .yes, crossingB := .yes }.findings = .failed ∧
    verdictOf { visualOk with crossingA := .missing }.findings = .incomplete ∧
    verdictOf { visualOk with rotorA := .no, crossingA := .yes }.findings = .met := by
  decide +kernel

/-! The two methods. -/

theorem methods :
    (Joint.ofTower visualOk towerOk).verdict = .met ∧
    (Joint.ofPilot visualOk pilotOk).verdict = .met ∧
    (Joint.ofTower visualOk { towerOk with wakeRequired := .yes }).verdict = .failed ∧
    (Joint.ofTower visualOk { towerOk with successive := .yes }).verdict = .incomplete ∧
    (Joint.ofTower visualOk { towerOk with successive := .yes, feasible := .no }).verdict =
      .failed ∧
    (Joint.ofPilot visualOk { pilotOk with exchange := ⟨false, false⟩ }).verdict = .failed ∧
    (Joint.ofPilot visualOk { pilotOk with converging := .yes }).verdict = .incomplete := by
  decide +kernel

/-! N JO 7110.804: 500 feet, for the pilot method. -/

/-- Instructions issued for an expected merge below 500 feet, and the targets merged at 400
feet. -/
def mergedBelow : Pilot :=
  { pilotOk with
    mergeExpected := .yes, projected := 499, instructions := .yes, merged := .yes,
    observed := 400 }

/-- An expected merge below 500 feet calls for control instructions; at 500 feet or more it does
not.  A merge that occurred below 500 feet fails the method apart from the action. -/
theorem merge500 :
    verdictOf { pilotOk with mergeExpected := .yes, projected := 499, instructions := .no
      }.findings = .failed ∧
    verdictOf { pilotOk with mergeExpected := .yes, projected := 499, instructions := .yes
      }.findings = .met ∧
    verdictOf { pilotOk with mergeExpected := .yes, projected := 500 }.findings = .met ∧
    verdictOf { pilotOk with mergeExpected := .yes, projected := 501 }.findings = .met ∧
    verdictOf { pilotOk with merged := .yes, observed := 499 }.findings = .failed ∧
    verdictOf { pilotOk with merged := .yes, observed := 500 }.findings = .met ∧
    verdictOf { pilotOk with merged := .yes, observed := 501 }.findings = .met ∧
    verdictOf mergedBelow.findings = .failed := by
  decide +kernel

/-- The tower method has no 500-foot test: the same pair is met under it. -/
theorem tower_no_merge_minimum : (Joint.ofTower visualOk towerOk).verdict = .met := by
  decide +kernel

/-! N JO 7110.802: 1000 feet, and an advisory omitted to one addressee. -/

/-- Class D, both aircraft approaching their centerlines and both about to turn opposing bases,
with advisories issued to both. -/
def advisoryOk : Advisory :=
  ⟨.yes, 1000, .yes, .yes, .willTurnBase, .willTurnBase, .yes, .no, .no, .yes, .yes, .no, .no,
    .yes, .yes, .no⟩

theorem advisory1000 :
    { advisoryOk with separation := 999 }.findings = [.met, .met, .na, .na] ∧
    advisoryOk.findings = [.met, .met, .na, .na] ∧
    { advisoryOk with separation := 1001 }.findings = [.na, .na, .na, .na] ∧
    { advisoryOk with issuedB := .no }.findings = [.met, .failed, .na, .na] ∧
    verdictOf { advisoryOk with issuedB := .no }.findings = .failed ∧
    { advisoryOk with issuedB := .no, omitB := .yes }.findings = [.met, .na, .na, .na] ∧
    { advisoryOk with maneuverA := .straightIn, maneuverB := .turningBase }.findings =
      [.met, .na, .na, .na] ∧
    { advisoryOk with maneuverA := .missing }.findings = [.incomplete, .incomplete, .na, .na] ∧
    { advisoryOk with judgmentB := .yes, issuedB := .no }.findings =
      [.met, .failed, .na, .failed] := by
  decide +kernel

theorem advisory_words :
    advisory 1 1000 1 1 3 3 1 2 2 1 1 2 2 1 1 2 = (1, 9, 0) ∧
    advisory 1 1001 1 1 3 3 1 2 2 1 1 2 2 1 1 2 = (0, 0, 0) ∧
    advisory 1 1000 1 1 3 3 1 2 2 1 2 2 2 1 1 2 = (2, 17, 0) := by
  decide +kernel

/-! N JO 7110.805 and §7-4-4c1: 2500 feet, and a prohibited overtake. -/

/-- Parallel runways 2400 feet apart, every test of the clearance and the approaches met. -/
def multipleOk : Multiple :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes, .no, .missing, .yes, 2400, .yes, .yes, .yes, .yes⟩

theorem multiple2500 :
    verdictOf { multipleOk with separation := 2499 }.findings = .met ∧
    verdictOf { multipleOk with separation := 2500 }.findings = .outside ∧
    verdictOf { multipleOk with separation := 2501 }.findings = .outside ∧
    { multipleOk with separation := 2500 }.findings =
      [.met, .met, .met, .na, .na, .na, .na, .na, .outside] ∧
    verdictOf { multipleOk with separation := 2499, sightReported := .no }.findings = .failed ∧
    verdictOf { multipleOk with separation := 2500, sightReported := .no }.findings =
      .outside ∧
    verdictOf { multipleOk with establishedB := .no }.findings = .failed := by
  decide +kernel

/-- An overtake on adjacent courses 2400 feet apart, under tower-applied visual separation inside
tower-delegated airspace, with no wake separation requirement. -/
def overtakeOk : Overtake := ⟨.yes, 2400, .yes, .yes, .yes, .yes, .no, .no⟩

theorem overtakes :
    verdictOf overtakeOk.findings = .met ∧
    verdictOf { overtakeOk with towerVisual := .no }.findings = .failed ∧
    verdictOf { overtakeOk with wakeRequired := .yes }.findings = .failed ∧
    verdictOf { overtakeOk with inside := .no, past := .yes }.findings = .met ∧
    verdictOf { overtakeOk with inside := .no, past := .no }.findings = .failed ∧
    verdictOf { overtakeOk with separation := 2499, towerVisual := .no }.findings = .failed ∧
    verdictOf { overtakeOk with separation := 2500, towerVisual := .no }.findings = .outside ∧
    verdictOf { overtakeOk with separation := 2501, wakeRequired := .yes }.findings = .outside := by
  decide +kernel

/-- The overtake under pilot-applied visual separation is prohibited, in the request's terms. -/
theorem prohibited : ({ overtakeOk with towerVisual := .no } : Overtake).Prohibited :=
  (overtake_prohibited _).mp (by decide +kernel)

/-! N JO 7110.803: 500 feet and 1.5 NM. -/

/-- Target resolution under §7-6-2 between identified targets that will pass 1.499 NM apart, with
aircraft A in the local VFR traffic pattern and aircraft B on an assigned heading. -/
def radarOk : Radar :=
  ⟨.basic, .target, .na, 0, .no, .yes, .yes, 1499, .no, .yes, .yes, .no, .no, .no, .yes, .yes,
    .no, .missing⟩

theorem radar1500 :
    verdictOf radarOk.findings = .met ∧
    verdictOf { radarOk with patternA := .no }.findings = .failed ∧
    verdictOf { radarOk with lateral := 1500, patternA := .no }.findings = .met ∧
    verdictOf { radarOk with lateral := 1501, patternA := .no }.findings = .met ∧
    { radarOk with lateral := 1499, courseB := .no }.findings =
      [.na, .na, .met, .met, .met, .failed, .met, .na] ∧
    verdictOf { radarOk with isr := .yes }.findings = .failed := by
  decide +kernel

theorem radar500 :
    verdictOf { radarOk with method := .vertical, vertical := 499 }.findings = .failed ∧
    verdictOf { radarOk with method := .vertical, vertical := 500 }.findings = .met ∧
    verdictOf { radarOk with method := .vertical, vertical := 501 }.findings = .met ∧
    verdictOf { radarOk with service := .classC, method := .vertical, vertical := 499 }.findings =
      .outside ∧
    verdictOf { radarOk with method := .visual, visual := .met }.findings = .met ∧
    verdictOf { radarOk with method := .visual, visual := .failed }.findings = .failed := by
  decide +kernel

/-- The §7-6-3 exception removes the separation only: the traffic advisory still applies. -/
def rotorPair : Radar :=
  { radarOk with
    vfrRotor := .yes, otherRotor := .yes, patternA := .no, advisoryIssued := .no }

theorem radar_exception :
    rotorPair.findings = [.na, .na, .na, .na, .na, .na, .failed, .na] := by
  decide +kernel

/-! The exchange of §7-2-1a2. -/

theorem exchanges :
    Paths.of controllerHistory = ⟨true, false⟩ ∧
    Paths.of [.traffic true true true true, .sight, .ack true true, .instruct] = ⟨false, false⟩ ∧
    Paths.of [.traffic true true true true, .sight, .instruct, .ack false true] =
      ⟨false, false⟩ ∧
    Paths.of [.traffic true true true true, .sight, .instruct, .ack true false] =
      ⟨false, false⟩ ∧
    Paths.of [.traffic true true false true, .sight, .instruct, .ack true true] =
      ⟨false, false⟩ ∧
    Paths.of [.statement true true, .approve] = ⟨false, true⟩ ∧
    Paths.of [.approve, .statement true true] = ⟨false, false⟩ ∧
    Paths.of [.statement true false, .approve] = ⟨false, false⟩ ∧
    (Exchange.initial.run controllerHistory).paths = ⟨true, false⟩ ∧
    (Exchange.initial.run [.traffic true true true true, .sight, .ack true true, .instruct]).paths =
      ⟨false, false⟩ := by
  decide +kernel

/-- The words of the controller-initiated history through `exchange`, from state 0. -/
theorem exchange_words :
    exchange 0 241 = (1, 0, 0) ∧ exchange 1 2 = (2, 0, 0) ∧ exchange 2 6 = (2, 0, 0) ∧
    exchange 2 3 = (3, 0, 0) ∧ exchange 3 52 = (4, 1, 0) ∧ exchange 3 36 = (3, 0, 0) ∧
    exchange 0 53 = (8, 0, 0) ∧ exchange 8 6 = (16, 2, 0) ∧ exchange 5 2 = (0, 7, 1) ∧
    exchange 0 7 = (0, 7, 2) := by
  decide +kernel

end Demos.ATC.Terminal.Cases
