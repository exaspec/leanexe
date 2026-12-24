module

@[expose] public section

/-! Selected separation amendments for a civil tower, in the reviewed reading of FAA JO 7110.65BB
Change 3 with the notices N JO 7110.801 to 805 in effect on December 22, 2026.  The model is a
research checker of the specified criteria from evidence that the caller supplies, in small calls
that the console combines.

The calls and their rules:

* `Visual`: the conditions of §7-2-1a common to both methods: both aircraft below FL180,
  approved separation before and after, the assessment of performance, wake, closure rate, routes,
  weather, and position, weather that allows continued sight until approved separation exists, a
  leader that is not a super, and the exclusion of N JO 7110.801: a helicopter or powered-lift
  aircraft crossing the flight path of an arriving or departing aircraft in Class B, Class C, or
  TRSA airspace, for either aircraft of the pair, on the caller's evidence of the crossing.
* `Tower`: §7-2-1a1 at a civil tower: communication with at least one aircraft, both seen,
  timely advisories, the tower providing visual separation, necessary control instructions,
  successive departures feasible given performance and routes when they occur, no wake separation
  requirement, and authorization when adjacent tower operations occur.
* `Pilot`: §7-2-1a2: communication with one aircraft and the ability to communicate with the
  other, a qualifying exchange of either path (`Exchange`), the other aircraft informed of the
  traffic and the arrangement on converging courses, coordination specified in a letter of
  agreement or directive for a transfer to an adjacent position, and N JO 7110.804: when the
  controller is aware that the targets will merge with less than 500 feet vertical separation,
  control instructions that establish approved separation, and apart from that action the outcome
  of whether the targets merged with less than 500 feet.
* `Exchange`: the two paths of §7-2-1a2 as ordered patterns of the pair's chronological events.
  The controller-initiated path is traffic information with position, direction, type, and any
  intentions that are not obvious, then the pilot's sight report, then the instruction to maintain
  visual separation, then an acknowledgment addressed to that instruction with the call sign.  The
  pilot-initiated path is the pilot's statement of sight and of the undertaking, then the
  controller's approval.
* `Joint`: the joint visual condition from the findings of `Visual` and of one method, which is
  also the condition of the helicopter or powered-lift alternative to runway distance under §§3-9-6
  and 3-10-3.
* `Wake`: an independent wake separation requirement, which no call of visual separation
  discharges.
* `Advisory`: §2-1-21(d) under N JO 7110.802 in Class D with parallel centerlines 1000 feet or
  less apart and both aircraft on or approaching their centerlines, for each addressee: to the
  straight-in aircraft when the other turns base, to the aircraft that will turn base while the
  other is straight in, and to aircraft that will turn opposing bases; and the general advisory
  of §2-1-21: the controller's judgment, the aircraft on frequency, outside Class A.  A pilot's
  request to omit advisories excuses advisories to that pilot only.
* `Multiple`: N JO 7110.805 for visual approaches to multiple runways: every aircraft informed,
  targets that touch only with visual separation applied and both aircraft established on their
  centerlines or offset courses, approved separation until visual separation where the paths
  intersect, and for parallel runways less than 2500 feet apart (§7-4-4c1) the tests at the
  clearance of the succeeding aircraft.  Parallel runways 2500 feet or more apart are outside c1,
  and the model reports the tests of c2 and later as outside its check.
* `Overtake`: within c1, the rule against overtaking on adjacent extended centerlines or offsets
  except under tower-applied visual separation inside tower-delegated airspace or past the transfer
  of control point, and never when wake separation is required.  It is evaluated at its own time.
* `Radar`: N JO 7110.803: under §7-6-2 basic radar service, separation of VFR from IFR aircraft by
  the visual provisions, at least 500 feet vertical, or target resolution, with the exception of
  §7-6-3 for a VFR helicopter or powered-lift aircraft and an IFR or VFR helicopter or powered-lift
  aircraft, which removes that separation only; and the target resolution method of §§7-6-2,
  7-7-3, 7-8-3, and 7-9-4(c): no ISR displayed, resolution, and when two identified targets will
  come within 1.5 NM laterally, each aircraft on an assigned course or heading that ensures
  resolution unless it is established in the local VFR airport traffic pattern.  Traffic
  advisories and safety alerts apply as appropriate in every case.

The caller supplies every fact as evidence: yes, no, or missing.  Missing evidence makes a
criterion incomplete, and evidence against it makes it failed.  The caller judges each fact,
including the crossing of N JO 7110.801, which the presence of a rotorcraft or the runway geometry
does not assert, the maneuvers of §2-1-21(d), which the model does not infer from distances, the
applicable radar service, and whether wake separation is required.  Distances and flight levels
are unsigned words on their stated scales: flight levels in hundreds of feet, vertical and runway
distances in feet, and lateral distances in thousandths of a nautical mile.  The model compares
them and does no arithmetic on them.

The following choices are assumptions that the request leaves open.

* Evidence that a criterion applies is itself evidence: missing evidence that a criterion applies
  makes it incomplete, whatever its other evidence.
* Successive departures and adjacent tower operations are criteria of the tower method only when
  the caller's evidence says that they occur.
* The pilot method's merge outcome counts against the method, beside the action, when the targets
  merged with less than 500 feet vertical separation.
* A qualifying exchange is one of the two paths anywhere in the pair's chronological events;
  events between the steps of a path do not break it.
* For a service other than §7-6-2, the visual and vertical methods are outside the model.
* The caller states the one separation method in use, and the radar call checks that method; it
  does not report a pair separated when another of the three methods would hold.
* Flight levels and distances have no missing value: the caller supplies a number for each, so
  the tests at FL180, 500 feet, 1000 feet, 2500 feet, and 1.5 NM are met or failed, never
  incomplete, once their other evidence is known.
* The exchange finding reads the paths of the recorded history; a history that the caller knows
  to be incomplete gives no path and fails the finding.
* A malformed `exchange` call returns state word 0, the initial state, and marks the malformation
  in its paths word (7).
* Each aircraft has one maneuver of §2-1-21(d), and opposing base turns call for advisories only
  when both aircraft will turn base.
* The 1.5 NM test of target resolution applies to identified targets only.
* The events of an exchange are those between the controller and the pilot who maintains visual
  separation; the caller binds them to that pilot, and only the acknowledgment carries a flag for
  its addressee.
* The verdict of a call ranks failed over incomplete over outside over met over not applicable. -/

namespace Demos.ATC.Terminal

/-- The caller's evidence of one fact. -/
inductive Ev where
  | missing
  | yes
  | no
  deriving DecidableEq, Repr

/-- The finding of one criterion: not applicable, met, failed, incomplete (missing evidence), or
outside the model (a test that the model does not check). -/
inductive Finding where
  | na
  | met
  | failed
  | incomplete
  | outside
  deriving DecidableEq, Repr

def Ev.ofBool (b : Bool) : Ev := if b then .yes else .no

/-- Conjunction of evidence: no when either is no, then missing. -/
def Ev.and : Ev → Ev → Ev
  | .no, _ => .no
  | _, .no => .no
  | .missing, _ => .missing
  | _, .missing => .missing
  | .yes, .yes => .yes

/-- Disjunction of evidence: yes when either is yes, then missing. -/
def Ev.or : Ev → Ev → Ev
  | .yes, _ => .yes
  | _, .yes => .yes
  | .missing, _ => .missing
  | _, .missing => .missing
  | .no, .no => .no

def Ev.not : Ev → Ev
  | .yes => .no
  | .no => .yes
  | .missing => .missing

/-- A criterion that holds when its evidence is yes. -/
def Ev.need : Ev → Finding
  | .yes => .met
  | .no => .failed
  | .missing => .incomplete

/-- A criterion `f` that applies when the evidence `a` is yes. -/
def Ev.gate (a : Ev) (f : Finding) : Finding :=
  match a with
  | .yes => f
  | .no => .na
  | .missing => .incomplete

/-- The rank of a finding in a verdict. -/
def Finding.rank : Finding → Nat
  | .na => 0
  | .met => 1
  | .outside => 2
  | .incomplete => 3
  | .failed => 4

/-- The finding of higher rank. -/
def Finding.join (a b : Finding) : Finding := if b.rank ≤ a.rank then a else b

/-- The verdict of a list of findings: failed if any failed, else incomplete, else outside, else
met, else not applicable. -/
def verdictOf (fs : List Finding) : Finding := fs.foldr Finding.join .na

/-! §7-2-1a, common conditions, and N JO 7110.801. -/

/-- The airspace of the pair. -/
inductive Airspace where
  | missing
  | classB
  | classC
  | trsa
  | other
  deriving DecidableEq, Repr

/-- The airspace is Class B, Class C, or TRSA airspace. -/
def Airspace.busy : Airspace → Ev
  | .missing => .missing
  | .classB => .yes
  | .classC => .yes
  | .trsa => .yes
  | .other => .no

structure Visual where
  /-- Flight levels of the two aircraft, in hundreds of feet. -/
  flightA : UInt64
  flightB : UInt64
  /-- Approved separation assured before and after visual separation. -/
  before : Ev
  after : Ev
  /-- The controller considered performance, wake turbulence, closure rate, routes of flight,
  known weather, and aircraft position. -/
  performance : Ev
  wake : Ev
  closure : Ev
  routes : Ev
  weather : Ev
  position : Ev
  /-- Weather allows the aircraft to remain within sight until approved separation exists. -/
  sight : Ev
  /-- The lead aircraft is a super. -/
  leaderSuper : Ev
  airspace : Airspace
  /-- Each aircraft is a helicopter or powered-lift aircraft, and crosses the flight path of an
  arriving or departing aircraft, the other aircraft of the pair or any other, as the caller's
  evidence. -/
  rotorA : Ev
  crossingA : Ev
  rotorB : Ev
  crossingB : Ev
  deriving DecidableEq, Repr

/-- N JO 7110.801: a helicopter or powered-lift aircraft of the pair crosses the flight path of an
arriving or departing aircraft in Class B, Class C, or TRSA airspace. -/
def Visual.excluded (v : Visual) : Ev :=
  v.airspace.busy.and ((v.rotorA.and v.crossingA).or (v.rotorB.and v.crossingB))

def Visual.findings (v : Visual) : List Finding :=
  [(Ev.ofBool (v.flightA < 180 && v.flightB < 180)).need, v.before.need, v.after.need,
    v.performance.need, v.wake.need, v.closure.need, v.routes.need, v.weather.need,
    v.position.need, v.sight.need, v.leaderSuper.not.need, v.excluded.not.need]

/-- Every common condition holds. -/
def Visual.Holds (v : Visual) : Prop :=
  v.flightA < 180 ∧ v.flightB < 180 ∧ v.before = .yes ∧ v.after = .yes ∧
    v.performance = .yes ∧ v.wake = .yes ∧ v.closure = .yes ∧ v.routes = .yes ∧
    v.weather = .yes ∧ v.position = .yes ∧ v.sight = .yes ∧ v.leaderSuper = .no ∧
    (v.airspace = .other ∨
      ((v.rotorA = .no ∨ v.crossingA = .no) ∧ (v.rotorB = .no ∨ v.crossingB = .no)))

/-- Some common condition is violated on the evidence. -/
def Visual.Fails (v : Visual) : Prop :=
  180 ≤ v.flightA ∨ 180 ≤ v.flightB ∨ v.before = .no ∨ v.after = .no ∨
    v.performance = .no ∨ v.wake = .no ∨ v.closure = .no ∨ v.routes = .no ∨
    v.weather = .no ∨ v.position = .no ∨ v.sight = .no ∨ v.leaderSuper = .yes ∨
    ((v.airspace = .classB ∨ v.airspace = .classC ∨ v.airspace = .trsa) ∧
      ((v.rotorA = .yes ∧ v.crossingA = .yes) ∨ (v.rotorB = .yes ∧ v.crossingB = .yes)))

/-! §7-2-1a1, the tower method. -/

structure Tower where
  /-- In communication with at least one of the aircraft. -/
  communication : Ev
  /-- The tower sees both aircraft. -/
  seesBoth : Ev
  /-- Timely traffic advisories issued. -/
  advisories : Ev
  /-- The tower provides the visual separation. -/
  applies : Ev
  /-- Necessary control instructions issued. -/
  instructions : Ev
  /-- The aircraft are successive departures, and they are feasible given performance and
  routes. -/
  successive : Ev
  feasible : Ev
  /-- Wake turbulence separation is required. -/
  wakeRequired : Ev
  /-- Adjacent tower operations occur, and they are authorized. -/
  adjacent : Ev
  authorized : Ev
  deriving DecidableEq, Repr

def Tower.findings (t : Tower) : List Finding :=
  [t.communication.need, t.seesBoth.need, t.advisories.need, t.applies.need,
    t.instructions.need, t.successive.gate t.feasible.need, t.wakeRequired.not.need,
    t.adjacent.gate t.authorized.need]

def Tower.Holds (t : Tower) : Prop :=
  t.communication = .yes ∧ t.seesBoth = .yes ∧ t.advisories = .yes ∧ t.applies = .yes ∧
    t.instructions = .yes ∧ (t.successive = .yes ∧ t.feasible = .yes ∨ t.successive = .no) ∧
    t.wakeRequired = .no ∧ (t.adjacent = .yes ∧ t.authorized = .yes ∨ t.adjacent = .no)

def Tower.Fails (t : Tower) : Prop :=
  t.communication = .no ∨ t.seesBoth = .no ∨ t.advisories = .no ∨ t.applies = .no ∨
    t.instructions = .no ∨ (t.successive = .yes ∧ t.feasible = .no) ∨ t.wakeRequired = .yes ∨
    (t.adjacent = .yes ∧ t.authorized = .no)

/-! The exchange of §7-2-1a2. -/

/-- One event of the exchange for one pair. -/
inductive Event where
  /-- Traffic information with position, direction, type, and any intentions that are not
  obvious. -/
  | traffic (position direction type intentions : Bool)
  /-- The pilot reports the traffic in sight. -/
  | sight
  /-- The controller instructs the pilot to maintain visual separation. -/
  | instruct
  /-- An acknowledgment, addressed to the instruction's aircraft, with its call sign. -/
  | ack (addressed callSign : Bool)
  /-- The pilot states that the traffic is in sight and that the pilot will maintain visual
  separation. -/
  | statement (sight undertaking : Bool)
  /-- The controller approves. -/
  | approve
  deriving DecidableEq, Repr

/-- The controller-initiated path. -/
def controllerPath : List Event :=
  [.traffic true true true true, .sight, .instruct, .ack true true]

/-- The pilot-initiated path. -/
def pilotPath : List Event := [.statement true true, .approve]

/-- The paths that a chronological history of the pair's events contains. -/
structure Paths where
  controller : Bool
  pilot : Bool
  deriving DecidableEq, Repr

/-- The paths of a history, the oldest event first: each path as an ordered pattern. -/
def Paths.of (hs : List Event) : Paths :=
  ⟨decide (List.Sublist controllerPath hs), decide (List.Sublist pilotPath hs)⟩

/-- The state of the exchange reducer: the steps of each path seen so far. -/
structure Exchange where
  controller : Nat
  pilot : Nat
  deriving DecidableEq, Repr

def Exchange.initial : Exchange := ⟨0, 0⟩

/-- One step of a path at stage `n`. -/
def advance (path : List Event) (n : Nat) (e : Event) : Nat :=
  if h : n < path.length then (if e = path[n] then n + 1 else n) else n

def Exchange.step (x : Exchange) (e : Event) : Exchange :=
  ⟨advance controllerPath x.controller e, advance pilotPath x.pilot e⟩

def Exchange.run (x : Exchange) (hs : List Event) : Exchange := hs.foldl Exchange.step x

/-- The paths that a state of the reducer has completed. -/
def Exchange.paths (x : Exchange) : Paths := ⟨x.controller == 4, x.pilot == 2⟩

/-- A state that the reducer reaches. -/
def Exchange.Canonical (x : Exchange) : Prop := x.controller ≤ 4 ∧ x.pilot ≤ 2

/-! §7-2-1a2, the pilot method, and N JO 7110.804. -/

structure Pilot where
  /-- In communication with one aircraft and able to communicate with the other. -/
  communication : Ev
  reachable : Ev
  /-- The paths of the pair's exchange. -/
  exchange : Paths
  /-- The courses converge, and the other aircraft was informed of the traffic and the visual
  arrangement. -/
  converging : Ev
  informed : Ev
  /-- Transfer to an adjacent position, and its coordination in a letter of agreement or a
  directive. -/
  transfer : Ev
  coordinated : Ev
  /-- The controller is aware that the targets will merge, with the projected vertical separation
  in feet, and control instructions establishing approved separation were issued. -/
  mergeExpected : Ev
  projected : UInt64
  instructions : Ev
  /-- The targets merged, with the observed vertical separation in feet. -/
  merged : Ev
  observed : UInt64
  deriving DecidableEq, Repr

def Pilot.findings (p : Pilot) : List Finding :=
  [p.communication.need, p.reachable.need,
    (Ev.ofBool (p.exchange.controller || p.exchange.pilot)).need,
    p.converging.gate p.informed.need, p.transfer.gate p.coordinated.need,
    (p.mergeExpected.and (Ev.ofBool (p.projected < 500))).gate p.instructions.need,
    p.merged.gate (Ev.ofBool (500 ≤ p.observed)).need]

def Pilot.Holds (p : Pilot) : Prop :=
  p.communication = .yes ∧ p.reachable = .yes ∧ (p.exchange.controller ∨ p.exchange.pilot) ∧
    (p.converging = .yes ∧ p.informed = .yes ∨ p.converging = .no) ∧
    (p.transfer = .yes ∧ p.coordinated = .yes ∨ p.transfer = .no) ∧
    (p.mergeExpected = .yes ∧ p.projected < 500 ∧ p.instructions = .yes ∨
      p.mergeExpected = .no ∨ 500 ≤ p.projected) ∧
    (p.merged = .yes ∧ 500 ≤ p.observed ∨ p.merged = .no)

def Pilot.Fails (p : Pilot) : Prop :=
  p.communication = .no ∨ p.reachable = .no ∨
    (p.exchange.controller = false ∧ p.exchange.pilot = false) ∨
    (p.converging = .yes ∧ p.informed = .no) ∨ (p.transfer = .yes ∧ p.coordinated = .no) ∨
    (p.mergeExpected = .yes ∧ p.projected < 500 ∧ p.instructions = .no) ∨
    (p.merged = .yes ∧ p.observed < 500)

/-! The joint visual condition and the independent wake requirement. -/

/-- The method of visual separation. -/
inductive Method where
  | tower
  | pilot
  deriving DecidableEq, Repr

/-- The findings of `Visual` and of the method's call. -/
structure Joint where
  common : List Finding
  method : Method
  findings : List Finding
  deriving DecidableEq, Repr

/-- The number of findings of each method's call. -/
def Method.size : Method → Nat
  | .tower => 8
  | .pilot => 7

/-- The findings of a `Visual` row and of a row of the method's call. -/
def Joint.Canonical (j : Joint) : Prop :=
  (∃ v : Visual, j.common = v.findings) ∧
    (j.method = .tower ∧ (∃ t : Tower, j.findings = t.findings) ∨
      j.method = .pilot ∧ (∃ p : Pilot, j.findings = p.findings))

/-- The joint condition: the common findings and the method's findings. -/
def Joint.verdict (j : Joint) : Finding := verdictOf (j.common ++ j.findings)

/-- The joint condition of a pair under the tower method. -/
def Joint.ofTower (v : Visual) (t : Tower) : Joint := ⟨v.findings, .tower, t.findings⟩

/-- The joint condition of a pair under the pilot method. -/
def Joint.ofPilot (v : Visual) (p : Pilot) : Joint := ⟨v.findings, .pilot, p.findings⟩

structure Wake where
  required : Ev
  provided : Ev
  deriving DecidableEq, Repr

def Wake.findings (w : Wake) : List Finding := [w.required.gate w.provided.need]

/-! §2-1-21 and N JO 7110.802. -/

/-- The maneuver of an aircraft on or approaching a parallel centerline. -/
inductive Maneuver where
  | missing
  | straightIn
  | turningBase
  | willTurnBase
  | other
  deriving DecidableEq, Repr

/-- The evidence that the maneuver is `k`. -/
def Maneuver.is (m k : Maneuver) : Ev := if m = .missing then .missing else Ev.ofBool (m = k)

structure Advisory where
  classD : Ev
  /-- The distance between the parallel centerlines, in feet. -/
  separation : UInt64
  /-- Each aircraft is on or approaching its centerline. -/
  onA : Ev
  onB : Ev
  maneuverA : Maneuver
  maneuverB : Maneuver
  /-- The two base turns are opposing. -/
  opposing : Ev
  /-- Each pilot requested that traffic advisories be omitted. -/
  omitA : Ev
  omitB : Ev
  /-- A traffic advisory was issued to each aircraft. -/
  issuedA : Ev
  issuedB : Ev
  /-- §2-1-21: in the controller's judgment the traffic warrants an advisory to each aircraft,
  each aircraft is on frequency, and the airspace is Class A. -/
  judgmentA : Ev
  judgmentB : Ev
  frequencyA : Ev
  frequencyB : Ev
  classA : Ev
  deriving DecidableEq, Repr

/-- Class D with parallel centerlines 1000 feet or less apart and both aircraft on or approaching
their centerlines. -/
def Advisory.parallel (r : Advisory) : Ev :=
  r.classD.and ((Ev.ofBool (r.separation ≤ 1000)).and (r.onA.and r.onB))

/-- The maneuvers that call for an advisory to the aircraft with maneuver `x`. -/
def pairing (x y : Maneuver) (opposing : Ev) : Ev :=
  ((x.is .straightIn).and (y.is .turningBase)).or
    (((x.is .willTurnBase).and (y.is .straightIn)).or
      ((x.is .willTurnBase).and ((y.is .willTurnBase).and opposing)))

def Advisory.findings (r : Advisory) : List Finding :=
  [(r.parallel.and ((pairing r.maneuverA r.maneuverB r.opposing).and r.omitA.not)).gate
      r.issuedA.need,
    (r.parallel.and ((pairing r.maneuverB r.maneuverA r.opposing).and r.omitB.not)).gate
      r.issuedB.need,
    ((r.judgmentA.and r.frequencyA).and (r.classA.not.and r.omitA.not)).gate r.issuedA.need,
    ((r.judgmentB.and r.frequencyB).and (r.classA.not.and r.omitB.not)).gate r.issuedB.need]

/-- The maneuvers of §2-1-21(d) that call for an advisory to the aircraft with maneuver `x`. -/
def Pairing (x y : Maneuver) (opposing : Ev) : Prop :=
  (x = .straightIn ∧ y = .turningBase) ∨ (x = .willTurnBase ∧ y = .straightIn) ∨
    (x = .willTurnBase ∧ y = .willTurnBase ∧ opposing = .yes)

/-- §2-1-21(d) calls for an advisory to aircraft A. -/
def Advisory.DueA (r : Advisory) : Prop :=
  r.classD = .yes ∧ r.separation ≤ 1000 ∧ r.onA = .yes ∧ r.onB = .yes ∧
    Pairing r.maneuverA r.maneuverB r.opposing ∧ r.omitA = .no

def Advisory.DueB (r : Advisory) : Prop :=
  r.classD = .yes ∧ r.separation ≤ 1000 ∧ r.onA = .yes ∧ r.onB = .yes ∧
    Pairing r.maneuverB r.maneuverA r.opposing ∧ r.omitB = .no

/-- The general advisory of §2-1-21 is due to aircraft A. -/
def Advisory.GeneralA (r : Advisory) : Prop :=
  r.judgmentA = .yes ∧ r.frequencyA = .yes ∧ r.classA = .no ∧ r.omitA = .no

def Advisory.GeneralB (r : Advisory) : Prop :=
  r.judgmentB = .yes ∧ r.frequencyB = .yes ∧ r.classA = .no ∧ r.omitB = .no

/-- A maneuver that agrees with the evidence `m`: equal to it, or any maneuver when it is
missing. -/
def Maneuver.Agrees (m k : Maneuver) : Prop := m = .missing ∨ m = k

/-- Evidence that agrees with the evidence `e`: equal to it, or any when it is missing. -/
def Ev.Agrees (e k : Ev) : Prop := e = .missing ∨ e = k

/-- The evidence excludes the maneuvers of §2-1-21(d) for an advisory to the aircraft with
maneuver `x`: no maneuvers and opposing evidence that agree with the evidence satisfy
`Pairing`. -/
def PairingExcluded (x y : Maneuver) (opposing : Ev) : Prop :=
  ∀ x' y' o', x.Agrees x' → y.Agrees y' → opposing.Agrees o' → ¬ Pairing x' y' o'

/-- The evidence shows that §2-1-21(d) calls for no advisory to aircraft A. -/
def Advisory.NotDueA (r : Advisory) : Prop :=
  r.classD = .no ∨ 1000 < r.separation ∨ r.onA = .no ∨ r.onB = .no ∨
    PairingExcluded r.maneuverA r.maneuverB r.opposing ∨ r.omitA = .yes

def Advisory.NotDueB (r : Advisory) : Prop :=
  r.classD = .no ∨ 1000 < r.separation ∨ r.onA = .no ∨ r.onB = .no ∨
    PairingExcluded r.maneuverB r.maneuverA r.opposing ∨ r.omitB = .yes

/-- The evidence shows that the general advisory of §2-1-21 is not due to aircraft A. -/
def Advisory.NotGeneralA (r : Advisory) : Prop :=
  r.judgmentA = .no ∨ r.frequencyA = .no ∨ r.classA = .yes ∨ r.omitA = .yes

def Advisory.NotGeneralB (r : Advisory) : Prop :=
  r.judgmentB = .no ∨ r.frequencyB = .no ∨ r.classA = .yes ∨ r.omitB = .yes

/-! N JO 7110.805 and §7-4-4. -/

structure Multiple where
  /-- Each aircraft was informed of the multiple approaches, by ATIS or directly. -/
  informedA : Ev
  informedB : Ev
  /-- The primary targets or fusion symbols touched, with visual separation applied and each
  aircraft established on its centerline or offset course. -/
  touched : Ev
  visualApplied : Ev
  establishedA : Ev
  establishedB : Ev
  /-- The paths intersect, and approved separation was maintained until visual separation. -/
  intersect : Ev
  separatedUntilVisual : Ev
  /-- The runways are parallel, separated by `separation` feet. -/
  parallel : Ev
  separation : UInt64
  /-- At the clearance of the succeeding aircraft: the order identified, approved separation
  until the preceding aircraft is established on the aligned or offset course, the preceding
  aircraft reported in sight, and the instruction to maintain visual separation under
  §7-2-1a2. -/
  orderIdentified : Ev
  separatedUntilEstablished : Ev
  sightReported : Ev
  instructed : Ev
  deriving DecidableEq, Repr

/-- §7-4-4c1 applies: parallel runways less than 2500 feet apart. -/
def Multiple.close (m : Multiple) : Ev := m.parallel.and (Ev.ofBool (m.separation < 2500))

/-- Parallel runways 2500 feet or more apart, whose tests the model does not check. -/
def Multiple.wide (m : Multiple) : Ev := m.parallel.and (Ev.ofBool (2500 ≤ m.separation))

def Multiple.findings (m : Multiple) : List Finding :=
  [m.informedA.need, m.informedB.need,
    m.touched.gate (m.visualApplied.and (m.establishedA.and m.establishedB)).need,
    m.intersect.gate m.separatedUntilVisual.need, m.close.gate m.orderIdentified.need,
    m.close.gate m.separatedUntilEstablished.need, m.close.gate m.sightReported.need,
    m.close.gate m.instructed.need, m.wide.gate .outside]

/-- §7-4-4c1 applies on the evidence. -/
def Multiple.Close (m : Multiple) : Prop := m.parallel = .yes ∧ m.separation < 2500

/-- The evidence shows that §7-4-4c1 does not apply. -/
def Multiple.NotClose (m : Multiple) : Prop := m.parallel = .no ∨ 2500 ≤ m.separation

/-- Parallel runways 2500 feet or more apart on the evidence. -/
def Multiple.Wide (m : Multiple) : Prop := m.parallel = .yes ∧ 2500 ≤ m.separation

def Multiple.NotWide (m : Multiple) : Prop := m.parallel = .no ∨ m.separation < 2500

structure Overtake where
  parallel : Ev
  separation : UInt64
  /-- The aircraft are on adjacent extended centerlines or offset courses, and one overtakes the
  other. -/
  adjacent : Ev
  overtaking : Ev
  /-- Tower-applied visual separation, inside tower-delegated airspace, past the transfer of
  control point. -/
  towerVisual : Ev
  inside : Ev
  past : Ev
  wakeRequired : Ev
  deriving DecidableEq, Repr

/-- The overtaking rule of §7-4-4c1 applies. -/
def Overtake.applies (o : Overtake) : Ev :=
  (o.parallel.and (Ev.ofBool (o.separation < 2500))).and (o.adjacent.and o.overtaking)

def Overtake.findings (o : Overtake) : List Finding :=
  [o.applies.gate (o.towerVisual.and (o.inside.or o.past)).need,
    o.applies.gate o.wakeRequired.not.need,
    (o.parallel.and (Ev.ofBool (2500 ≤ o.separation))).gate .outside]

/-- The overtaking rule of §7-4-4c1 applies on the evidence. -/
def Overtake.Applies (o : Overtake) : Prop :=
  o.parallel = .yes ∧ o.separation < 2500 ∧ o.adjacent = .yes ∧ o.overtaking = .yes

def Overtake.NotApplies (o : Overtake) : Prop :=
  o.parallel = .no ∨ 2500 ≤ o.separation ∨ o.adjacent = .no ∨ o.overtaking = .no

/-- The exception: tower-applied visual separation, inside tower-delegated airspace or past the
transfer of control point. -/
def Overtake.Excepted (o : Overtake) : Prop :=
  o.towerVisual = .yes ∧ (o.inside = .yes ∨ o.past = .yes)

def Overtake.NotExcepted (o : Overtake) : Prop :=
  o.towerVisual = .no ∨ (o.inside = .no ∧ o.past = .no)

/-- The overtaking is prohibited: the rule applies, and the exception does not hold or wake
separation is required. -/
def Overtake.Prohibited (o : Overtake) : Prop :=
  o.Applies ∧ (o.NotExcepted ∨ o.wakeRequired = .yes)

/-! N JO 7110.803. -/

/-- The radar service that applies, as the caller states it. -/
inductive Service where
  | missing
  | basic
  | trsa
  | classC
  | classB
  | none
  deriving DecidableEq, Repr

/-- The separation method in use. -/
inductive Separation where
  | missing
  | visual
  | vertical
  | target
  deriving DecidableEq, Repr

structure Radar where
  service : Service
  method : Separation
  /-- The verdict of the joint visual condition, for the visual method. -/
  visual : Finding
  /-- The vertical separation in feet, for the vertical method. -/
  vertical : UInt64
  /-- ISR displayed, the targets resolved, and both targets identified. -/
  isr : Ev
  resolved : Ev
  identified : Ev
  /-- The projected lateral distance in thousandths of a nautical mile. -/
  lateral : UInt64
  /-- Each aircraft on an assigned course or heading that ensures resolution, and each aircraft
  established in the local VFR airport traffic pattern. -/
  courseA : Ev
  patternA : Ev
  courseB : Ev
  patternB : Ev
  /-- The VFR aircraft is a helicopter or powered-lift aircraft, and so is the other aircraft. -/
  vfrRotor : Ev
  otherRotor : Ev
  /-- A traffic advisory is appropriate and issued; a safety alert is appropriate and issued. -/
  advisoryDue : Ev
  advisoryIssued : Ev
  alertDue : Ev
  alertIssued : Ev
  deriving DecidableEq, Repr

/-- The separation of the service applies: a service of §7-6-2, §7-7-3, §7-8-3, or §7-9-4(c),
except the §7-6-3 exception under §7-6-2. -/
def Radar.applies (r : Radar) : Ev :=
  match r.service with
  | .missing => .missing
  | .none => .no
  | .basic => (r.vfrRotor.and r.otherRotor).not
  | .trsa => .yes
  | .classC => .yes
  | .classB => .yes

def Radar.uses (r : Radar) (k : Separation) : Ev :=
  if r.method = .missing then .missing else Ev.ofBool (r.method = k)

/-- The finding of the visual method from the joint verdict. -/
def Finding.asMethod : Finding → Finding
  | .met => .met
  | .failed => .failed
  | .outside => .outside
  | _ => .incomplete

/-- The two identified targets will come within 1.5 NM laterally. -/
def Radar.close (r : Radar) : Ev := r.identified.and (Ev.ofBool (r.lateral < 1500))

def Radar.findings (r : Radar) : List Finding :=
  [(r.applies.and (r.uses .visual)).gate
      (if r.service = .basic then r.visual.asMethod else .outside),
    (r.applies.and (r.uses .vertical)).gate
      (if r.service = .basic then (Ev.ofBool (500 ≤ r.vertical)).need else .outside),
    (r.applies.and (r.uses .target)).gate r.isr.not.need,
    (r.applies.and (r.uses .target)).gate r.resolved.need,
    ((r.applies.and (r.uses .target)).and r.close).gate (r.courseA.or r.patternA).need,
    ((r.applies.and (r.uses .target)).and r.close).gate (r.courseB.or r.patternB).need,
    r.advisoryDue.gate r.advisoryIssued.need, r.alertDue.gate r.alertIssued.need]

/-- The separation of the service applies on the evidence. -/
def Radar.Applies (r : Radar) : Prop :=
  r.service = .trsa ∨ r.service = .classC ∨ r.service = .classB ∨
    (r.service = .basic ∧ (r.vfrRotor = .no ∨ r.otherRotor = .no))

/-- The evidence shows that the separation of the service does not apply: no service, or the
§7-6-3 exception. -/
def Radar.Exempt (r : Radar) : Prop :=
  r.service = .none ∨ (r.service = .basic ∧ r.vfrRotor = .yes ∧ r.otherRotor = .yes)

/-- The separation applies and the method `k` is in use. -/
def Radar.Uses (r : Radar) (k : Separation) : Prop := r.Applies ∧ r.method = k

/-- The evidence shows that the method `k` is not the method of a separation that applies. -/
def Radar.Excludes (r : Radar) (k : Separation) : Prop :=
  r.Exempt ∨ (r.method ≠ .missing ∧ r.method ≠ k)

/-- The two identified targets will come within 1.5 NM laterally. -/
def Radar.Close (r : Radar) : Prop := r.identified = .yes ∧ r.lateral < 1500

def Radar.NotClose (r : Radar) : Prop := r.identified = .no ∨ 1500 ≤ r.lateral

end Demos.ATC.Terminal
