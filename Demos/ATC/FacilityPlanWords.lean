module

public import Demos.ATC.FacilityPlanSpec

@[expose] public section

/-! The exports of the facility findings on words.  Every export takes the host's identity word
first and returns it first, then one code per finding: 1 when the finding holds and 2 when it does
not, and 0 for every finding when any word of the call is malformed.  For a requirement, 2 is a
failed finding.  The findings of `suggestion` and `deiceAdvice` are recommendations, for which 2
records a recommendation not followed.  A Boolean word is 0 for false and 1 for true.  The words of
each export after the identity word, in host order, and the predicate of
`Demos.ATC.FacilityPlanSpec` that each finding states:

* `nonvisibility` (10-1-5): covered (a covered area of nonvisibility), coordinated (the manager
  coordinated with airport management before issuing the letter to airmen that describes the
  condition, or, for a letter not yet issued, by the time of review), issued (the manager issued
  that letter to airmen).  The findings, in reply order: `NonvisibilityCoordination`,
  `NonvisibilityLetter`.  The suggested wording of the letter is guidance and is not checked.
* `selection` (10-1-6), at the selection of the active runway: selector (1 the tower supervisor or
  controller-in-charge, 2 a position to which the selection was delegated, 3 another person),
  delegation (the supervisor or controller-in-charge delegated the selection to that position by a
  directive that defines specific coordination requirements), affected (another facility is
  affected), coordinated (the selecting position coordinated with each affected facility before the
  change took effect), competing (tailwind or crosswind considerations compete with delay, capacity,
  or noise), windFirst (the selection preferred the tailwind and crosswind considerations), and
  compliant (the facility's standard operating procedures and the applicable letters of agreement
  for runway selection comply with the paragraph).  `Selector`, `AffectedCoordination`,
  `WindPreference`, `Compliance`.
* `factor` (10-1-6), one call per item, or per other relevant factor: item (1 wind including gusts,
  2 wind shear or microburst alerts and reports, 3 airport conditions, 4 local and adjacent traffic
  flows, 5 weather, 6 restrictions and traffic initiatives, 7 another relevant factor), known (the
  factor is known and applies), considered.  `Factor`.
* `authority` (10-1-8), the issuing authority of an opening or closing: actor (0 none named, 1 the
  management of the change's airport, 2 its military operations office, 3 air traffic control, 4 an
  aircraft or pilot report, 5 another party).  `Authorized`.
* `opening` (10-1-8): party (an actor tag for the facility's airport, the other party of the
  manager's letter of agreement), authority, responsibility, procedures (the agreement defines
  each), checklist (a tailored opening and closing checklist was developed and provided), named (a
  directive names the position responsible for completing it), aids (approved runway status memory
  aids are implemented), mandatory (a directive states mandatory procedures for their use).
  `Agreement`, `Checklist`, `MemoryAids`.  The items that the agreement should address if relevant
  are recommendations, checked as `suggestion` items 9 to 11.
* `suggestion` (10-1-8), a recommendation: item, relevant, included (included in the checklist or
  addressed in the agreement).  `Suggested`.  Items 1 to 8 belong to the opening and closing
  checklist: 1 coordination, 2 memory aids, 3 safety logic, 4 status information area, 5 lighting, 6
  navigation aids, 7 ATIS, 8 daily log.  Items 9 to 11 belong to the letter of agreement: 9 use of
  barriers or visual aids, 10 usable portions of the closed runway for ground operations, 11
  information for issuing NOTAMs.  Item 12 is other locally suggested content.
* `report` (10-1-8 readiness): the target airport, runway, change number, and action (1 open, 2
  close), then the airport, runway, change number, and action that the report claims.  `Matches`.
  The actor that the report names goes to its own `authority` call.
* `waiver` (10-1-9): waived (flight progress strips were waived, which makes the finding apply),
  manager (by the facility manager), automated (at an automated terminal radar facility), backup
  (backup systems are available), directive (the procedures are documented in a facility directive),
  clear (no misunderstanding will occur), alternatives (alternative materials are provided).
  `Waiver`.
* `reversion` (10-1-9): inEffect (a waiver is in effect), lost (backup was lost), which together
  make the finding apply, reverted (the facility reverted to strips).  `Reversion`.
* `smgcs` (10-1-10): covered (the national guidelines cover the airport), participated (the facility
  participated in developing the local plan), planned (a local plan exists), briefed (every
  operational person was briefed before the plan's effective date), contained (a facility directive
  contains every included air traffic procedure).  `Participation`, `Briefing`, `Contained`.
* `pofz` (10-1-13): applies (a precision obstacle free zone applies), airports (coordinated with the
  Airports Division), standards (coordinated with Flight Standards), within (vertical surfaces of
  aircraft or vehicles fall within the zone), relocated (the ILS hold lines were relocated).
  `ZoneCoordination`, `HoldLines`.
* `deicePlan` (10-1-12(c)(1)): requested (an operator requested a plan, which brings every item of
  10-1-12(c) into scope), participates (the facility manager participates), center (the appropriate
  en route center manager participates or uses the traffic management unit), annual (the plan had
  its annual review and update), triggers (clear triggers), notices (responsibility for start and
  stop notifications is assigned), atcTrigger (air traffic control is the trigger), submitted (the
  plan was submitted to the designated service area office for approval).  `ManagerParticipation`,
  `CenterParticipation`, `Review`, `PlanContent`, `Approval`.
* `deiceContent` (10-1-12(c)(2,3,7,8)): requested, strategies (local strategies to minimize
  departure queue delay), feedback (the facility maintains coordination, communication, and feedback
  with the plan's participants).  `Strategies`, `Feedback`.
* `deiceTraining` (10-1-12(c)(9)), one call per training: requested, kind (1 the training program, 2
  the annual refresher), delivered (this season's training was delivered before this winter),
  operations, icing, queue (it covers the nature of operations, icing conditions, and minimizing
  departure queue delay).  `Training`.
* `deiceEvent` (10-1-12(c)(4,5)), at an expected start, an actual start, or an end: requested, event
  (1 expected start, 2 actual start, 3 end), coordinated (the facility coordinated its time with the
  traffic management unit of the appropriate en route center), forwarded (that unit forwarded the
  time to the command center), imbalance (flows need balancing), adjusted (the facility adjusted
  rates).  The findings, in reply order: `EventCoordination`, `EventForwarding`, `Balance`.
* `deiceRelease` (10-1-12(c)(6)): requested, edct (an expected departure clearance time applies),
  compliant (the operator complied with it), treated (the aircraft completed deicing treatment),
  stopped (a ground stop applicable to the aircraft is in effect), released (after the treatment,
  traffic management released it), believes (the facility believes that operators are not deicing
  consistently with meeting assigned times), notified (the command center was notified through the
  appropriate unit).  `DepartureTime`, `Release`, `Notification`.  The release finding is a one-way
  implication: during an applicable ground stop it is met whether or not the aircraft was released,
  so a 1 there requires and authorizes no release, and it is no takeoff clearance.
* `deiceCapacity` (10-1-12(c)(7,8) and the general statement of 10-1-12): requested, reduced
  (deicing reduces departure rates), allocated (the facility allocated departure capacity according
  to available resources), automatic (an exemption from traffic initiatives was granted because of
  deicing or of the plan alone).  `Allocation`, `NoExemption`.  The suggested alternatives of
  (c)(7,8) are not mandatory and are not checked.
* `deiceAdvice` (10-1-12), two recommendations: covered (the airport is one where a plan is
  recommended), developed (a plan was developed), requested (an operator requested a plan),
  gateInPlan (gate hold is part of the plan), gateHeld (gate hold was used at implementation).
  `PlanAdvice`, `GateHold` (10-1-12(c)(3)).  No word reads operators' holdover compliance, which air
  traffic control does not track. -/

namespace Demos.ATC.FacilityPlan

def flag (w : UInt64) : Bool := w == 1

def bit (w : UInt64) : Bool := decide (w ≤ 1)

def tag (w lo hi : UInt64) : Bool := decide (lo ≤ w) && decide (w ≤ hi)

def imp (a b : Bool) : Bool := !a || b

def codeOf (valid finding : Bool) : UInt64 := if valid then (if finding then 1 else 2) else 0

structure Reply1 where
  id : UInt64
  a : UInt64
  deriving DecidableEq, Repr

structure Reply2 where
  id : UInt64
  a : UInt64
  b : UInt64
  deriving DecidableEq, Repr

structure Reply3 where
  id : UInt64
  a : UInt64
  b : UInt64
  c : UInt64
  deriving DecidableEq, Repr

structure Reply4 where
  id : UInt64
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving DecidableEq, Repr

structure Reply5 where
  id : UInt64
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  deriving DecidableEq, Repr

def nonvisibility (id covered coordinated issued : UInt64) : Reply2 :=
  let v := bit covered && bit coordinated && bit issued
  ⟨id, codeOf v (imp (flag covered) (flag coordinated)),
    codeOf v (imp (flag covered) (flag issued))⟩

def selection (id selector delegation affected coordinated competing windFirst compliant : UInt64) :
    Reply4 :=
  let v := tag selector 1 3 && bit delegation && bit affected && bit coordinated && bit competing &&
    bit windFirst && bit compliant
  ⟨id, codeOf v (selector == 1 || (selector == 2 && flag delegation)),
    codeOf v (imp (flag affected) (flag coordinated)),
    codeOf v (imp (flag competing) (flag windFirst)),
    codeOf v (flag compliant)⟩

def factor (id item known considered : UInt64) : Reply1 :=
  let v := tag item 1 7 && bit known && bit considered
  ⟨id, codeOf v (imp (flag known) (flag considered))⟩

def authority (id actor : UInt64) : Reply1 :=
  let v := tag actor 0 5
  ⟨id, codeOf v (actor == 1 || actor == 2)⟩

def opening (id party authority responsibility procedures checklist named aids mandatory : UInt64) :
    Reply3 :=
  let v := tag party 0 5 && bit authority && bit responsibility && bit procedures &&
    bit checklist && bit named && bit aids && bit mandatory
  ⟨id, codeOf v ((party == 1 || party == 2) && flag authority && flag responsibility &&
      flag procedures),
    codeOf v (flag checklist && flag named),
    codeOf v (flag aids && flag mandatory)⟩

def suggestion (id item relevant included : UInt64) : Reply1 :=
  let v := tag item 1 12 && bit relevant && bit included
  ⟨id, codeOf v (imp (flag relevant) (flag included))⟩

def report (id airport runway number action airport' runway' number' action' : UInt64) : Reply1 :=
  let v := tag action 1 2 && tag action' 1 2
  ⟨id, codeOf v (airport' == airport && runway' == runway && number' == number &&
      action' == action)⟩

def waiver (id waived manager automated backup directive clear alternatives : UInt64) : Reply1 :=
  let v := bit waived && bit manager && bit automated && bit backup && bit directive && bit clear &&
    bit alternatives
  ⟨id, codeOf v (imp (flag waived) (flag manager && flag automated && flag backup &&
      flag directive && flag clear && flag alternatives))⟩

def reversion (id inEffect lost reverted : UInt64) : Reply1 :=
  let v := bit inEffect && bit lost && bit reverted
  ⟨id, codeOf v (imp (flag inEffect && flag lost) (flag reverted))⟩

def smgcs (id covered participated planned briefed contained : UInt64) : Reply3 :=
  let v := bit covered && bit participated && bit planned && bit briefed && bit contained
  ⟨id, codeOf v (imp (flag covered) (flag participated)),
    codeOf v (imp (flag planned) (flag briefed)),
    codeOf v (imp (flag planned) (flag contained))⟩

def pofz (id applies airports standards within relocated : UInt64) : Reply2 :=
  let v := bit applies && bit airports && bit standards && bit within && bit relocated
  ⟨id, codeOf v (imp (flag applies) (flag airports && flag standards)),
    codeOf v (imp (flag applies && flag within) (flag relocated))⟩

def deicePlan (id requested participates center annual triggers notices atcTrigger submitted :
    UInt64) : Reply5 :=
  let v := bit requested && bit participates && bit center && bit annual && bit triggers &&
    bit notices && bit atcTrigger && bit submitted
  ⟨id, codeOf v (imp (flag requested) (flag participates)),
    codeOf v (imp (flag requested) (flag center)),
    codeOf v (imp (flag requested) (flag annual)),
    codeOf v (imp (flag requested) (flag triggers && flag notices)),
    codeOf v (imp (flag requested && flag atcTrigger) (flag submitted))⟩

def deiceContent (id requested strategies feedback : UInt64) : Reply2 :=
  let v := bit requested && bit strategies && bit feedback
  ⟨id, codeOf v (imp (flag requested) (flag strategies)),
    codeOf v (imp (flag requested) (flag feedback))⟩

def deiceTraining (id requested kind delivered operations icing queue : UInt64) : Reply1 :=
  let v := bit requested && tag kind 1 2 && bit delivered && bit operations && bit icing &&
    bit queue
  ⟨id, codeOf v (imp (flag requested) (flag delivered && flag operations && flag icing &&
      flag queue))⟩

def deiceEvent (id requested event coordinated forwarded imbalance adjusted : UInt64) : Reply3 :=
  let v := bit requested && tag event 1 3 && bit coordinated && bit forwarded && bit imbalance &&
    bit adjusted
  ⟨id, codeOf v (imp (flag requested) (flag coordinated)),
    codeOf v (imp (flag requested) (flag forwarded)),
    codeOf v (imp (flag requested && flag imbalance) (flag adjusted))⟩

def deiceRelease (id requested edct compliant treated stopped released believes notified : UInt64) :
    Reply3 :=
  let v := bit requested && bit edct && bit compliant && bit treated && bit stopped &&
    bit released && bit believes && bit notified
  ⟨id, codeOf v (imp (flag requested && flag edct) (flag compliant)),
    codeOf v (imp (flag requested && flag treated && !flag stopped) (flag released)),
    codeOf v (imp (flag requested && flag believes) (flag notified))⟩

def deiceCapacity (id requested reduced allocated automatic : UInt64) : Reply2 :=
  let v := bit requested && bit reduced && bit allocated && bit automatic
  ⟨id, codeOf v (imp (flag requested && flag reduced) (flag allocated)), codeOf v (!flag automatic)⟩

def deiceAdvice (id covered developed requested gateInPlan gateHeld : UInt64) : Reply2 :=
  let v := bit covered && bit developed && bit requested && bit gateInPlan && bit gateHeld
  ⟨id, codeOf v (imp (flag covered) (flag developed)),
    codeOf v (imp (flag requested && flag gateInPlan) (flag gateHeld))⟩

end Demos.ATC.FacilityPlan
