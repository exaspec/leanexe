module

public import LeanExe.Base

@[expose] public section

/-! The evidence for one described visit of an aircraft: from a gate, by pushback or tow on the
ramp, across the boundary of the movement area, and back to parking, together with the airport's
duties toward the pedestrians and ground vehicles in the movement and safety areas.  This is a
project model for simulation.

The control tower's duties follow FAA JO 7110.65BB Change 3, §§3-1-7, 3-7-1(a,b), and the
introduction of 3-7-2: a specific instruction by radio or directional light for each movement on
the movement area, unless an applicable agreement covers it; positive control with a specific
proceed and the applicable holds for airfield checks and, where §3-7-1(b) applies, other airport
operations; no instruction conditioned on an arrival on or approaching a runway or a departure on
its takeoff roll; a following instruction only behind an aircraft observed on the movement area
and operating in accordance with its own direct instruction, and only an unambiguous one; and the
position determined before an instruction.
Operations on the nonmovement area are the responsibility of pilots, operators, or airport
management, and a ramp tower is separate from the control tower.

The airport's duties follow 14 CFR §139.329(a)-(e) at a covered airport, for pedestrians and
ground vehicles in movement and safety areas, never for aircraft: operational necessity,
procedures with consequences of noncompliance, current training, and control.  With a tower in
operation the control is two-way radio with the tower, an escort with two-way radio with the tower
that is reported to accompany the person or vehicle under a confirmed assignment, or measures that
the Administrator authorized together with evidence that such radio is operationally
impractical; without one it is two-way radio or prearranged signs or signals.  A light direction
and an agreement for movement are neither of these controls.  When a pedestrian or ground vehicle
relies on its escort, the escort's own authority and its training are findings of their own.
The project scenarios also require, for the use of a gate or the ramp by the parties that the
airport names, the local availability, the permission of whoever holds the local authority, and
readiness evidence from the holder that the airport names.  Outside the model are the retention
of training records, the truth of the reported facts, the detail of local procedures, the
mechanics of towing and servicing, and every basis of a following instruction other than an
aircraft leader under a direct instruction: a leader that is not an aircraft, an aircraft whose
latest trusted instruction is itself a following one, and an aircraft that holds an agreement
in force without an effective movement instruction.  A proposal that rests on such a basis has an
`unknown` finding.

A history lists facts newest first: observations of entries and clears, grants of authority and
evidence, host-verified withdrawals and resolutions, reports of radio, training, accompaniment,
position determination, and compliance, and losses of radio or accompaniment.  A proposal asks
whether a party may enter a place after a history; it records nothing.  A finding names evidence
that the entry needs and the history lacks, which is no evidence of a breach.  An entry that
happened is recorded whether or not its evidence was complete.  Pilots and operators are
responsible for operations on the nonmovement area; the model records their movements as reported
facts and checks only the evidence that the host supplies.  Where the sources are silent, the
airport supplies the applicability conditions: which parties' operations need positive control,
which parties' use of a gate or the ramp needs local evidence, which items last beyond an exit, and
the holders of local authority, readiness evidence, escort assignments, and evidence that radio is
impractical.

The host's obligations, which no check of the model establishes: (1) a history covers one visit, and
the host reports every fact about every party of the visit in the order in which the facts happened,
from the start of the visit, and each grant once; (2) it reports `enter p place` only for the first
observation of `p` in `place` since `p` was last observed clear of it, `clear p place` only for a
party observed in `place` and not observed clear of it since, and for a crossing the entry into the
new place before the clear of the old one; (3) it reports `revoke` only for a withdrawal that it
verified as effective, whoever withdrew, or for the end of an instruction's scope before an exit,
which it must report when it happens, such as a return to the gate under an instruction that applies
from the ramp; `dispute` for a claim against an item that it has not verified, such as a purported
withdrawal; and `resolve` only for a dispute that it verified as resolved in favor of the authority
in force; (4) it reports `loseRadio p` as soon as two-way radio with `p` ends and `loseEscort p` as
soon as the escort no longer accompanies `p`; (5) it reports `radio p` only for two-way radio with
the tower where one operates, `accompany p place` only after the escort's entry into `place` and
while the escort accompanies `p` there under an assignment that an authorized person confirmed,
including as `p` enters `place` with the escort, `locate p` only when the tower has determined the
position of `p` well enough for an instruction, and `compliance q true` only for current evidence
that `q` is operating on the movement area in accordance with its instruction, and
`compliance q false` as soon as a deviation or loss of observation invalidates that evidence; (6) a grant's terms, the scope of an
instruction among them, are those of the authorization that it reports; (7) the airport supplies its
facts for the whole visit: coverage, the tower's operation, its procedures, the holders of local
authority, of readiness evidence, of escort assignments, and of evidence that radio is impractical,
the items that last beyond an exit, the parties whose operations need positive control, the parties
whose use of a gate or the ramp needs local evidence, and the agreements and controls that grants
report; (8) the places that it reports follow the airport's boundaries; and (9) a report of the work
party's training, radio, or accompaniment holds for each of its members.  A re-observation reported
as an entry, against obligation (2), records no unresolved entry, but it ends the party's determined
position, its compliance if it is on the movement area, and, if it is the escort, every
accompaniment by the escort there. -/

namespace Demos.ATC.Apron

/-- The parties: the addressed aircraft, another aircraft that may lead it, the tug that pushes or
tows it, an escort vehicle, the inspection crew's vehicle, and a work party of pedestrians. -/
inductive Party where
  | aircraft
  | traffic
  | tug
  | escort
  | inspection
  | crew
  deriving DecidableEq, Repr, Inhabited

/-- The aircraft among the parties. -/
def Party.flies : Party → Bool
  | .aircraft | .traffic => true
  | _ => false

/-- Places: outside the areas of the model, a gate's parking position, the ramp (both nonmovement
areas), the movement area, and a safety area outside the movement area.  The airport supplies the
boundaries. -/
inductive Place where
  | outside
  | parking
  | ramp
  | movement
  | safety
  deriving DecidableEq, Repr, Inhabited

/-- The issuer of an authorization or a piece of evidence. -/
inductive Source where
  | tower
  | rampTower
  | airport
  | operator
  | administrator
  deriving DecidableEq, Repr, Inhabited

/-- How an instruction was given. -/
inductive Medium where
  | radio
  | light
  | other
  deriving DecidableEq, Repr, Inhabited

/-- What a grant gives: a movement instruction, an applicable agreement, local permission, local
availability, readiness evidence, operational necessity, an escort assignment, measures that the
Administrator authorized, evidence that two-way radio is operationally impractical, prearranged
signs or signals, or evidence of the tower's positive control. -/
inductive Item where
  | instruction
  | agreement
  | permission
  | available
  | ready
  | necessity
  | escort
  | measures
  | impractical
  | signals
  | positive
  deriving DecidableEq, Repr, Inhabited

/-- A Boolean for each item. -/
structure Items where
  instruction : Bool
  agreement : Bool
  permission : Bool
  available : Bool
  ready : Bool
  necessity : Bool
  escort : Bool
  measures : Bool
  impractical : Bool
  signals : Bool
  positive : Bool
  deriving DecidableEq, Repr, Inhabited

def Items.get (s : Items) : Item → Bool
  | .instruction => s.instruction
  | .agreement => s.agreement
  | .permission => s.permission
  | .available => s.available
  | .ready => s.ready
  | .necessity => s.necessity
  | .escort => s.escort
  | .measures => s.measures
  | .impractical => s.impractical
  | .signals => s.signals
  | .positive => s.positive

/-- A Boolean for each party. -/
structure Parties where
  aircraft : Bool
  traffic : Bool
  tug : Bool
  escort : Bool
  inspection : Bool
  crew : Bool
  deriving DecidableEq, Repr, Inhabited

def Parties.member (s : Parties) : Party → Bool
  | .aircraft => s.aircraft
  | .traffic => s.traffic
  | .tug => s.tug
  | .escort => s.escort
  | .inspection => s.inspection
  | .crew => s.crew

/-- A grant of `item` to `party` at `place` from `source`.  An instruction's terms: its medium,
whether it is conditioned on an arrival or a departure, whether it is a following instruction and
behind which `leader`, whether that leader is unambiguous (`distinct`), for airfield checks a
specific proceed and the applicable holds, and its `scope`, the place from which it applies. -/
structure Grant where
  party : Party
  place : Place
  item : Item
  source : Source
  medium : Medium
  conditional : Bool
  follows : Bool
  leader : Party
  distinct : Bool
  proceed : Bool
  holds : Bool
  scope : Place
  deriving DecidableEq, Repr, Inhabited

/-- The terms of an instruction that remain relevant after its issue. -/
structure Terms where
  follows : Bool
  leader : Party
  scope : Place
  deriving DecidableEq, Repr, Inhabited

def Grant.terms (g : Grant) : Terms := ⟨g.follows, g.leader, g.scope⟩

/-- A fact that happened. -/
inductive Fact where
  | enter (p : Party) (place : Place)
  | clear (p : Party) (place : Place)
  | grant (g : Grant)
  | revoke (p : Party) (place : Place) (item : Item)
  | resolve (p : Party) (place : Place) (item : Item)
  | dispute (p : Party) (place : Place) (item : Item)
  | radio (p : Party)
  | trained (p : Party) (current : Bool)
  | loseRadio (p : Party)
  | loseEscort (p : Party)
  | accompany (p : Party) (place : Place)
  | locate (p : Party)
  | compliance (p : Party) (current : Bool)
  deriving DecidableEq, Repr

/-- The airport's facts for the visit. -/
structure Airport where
  /-- Part 139 covers the airport. -/
  covered : Bool
  /-- An airport traffic control tower is in operation. -/
  tower : Bool
  /-- Procedures under §139.329(b), with consequences of noncompliance, are in place. -/
  procedures : Bool
  /-- The holder of local authority over the gates. -/
  gate : Source
  /-- The holder of local authority over the ramp. -/
  ramp : Source
  /-- The holder of readiness evidence. -/
  readiness : Source
  /-- The holder that assigns escorts. -/
  assignments : Source
  /-- The holder of evidence that two-way radio is operationally impractical. -/
  impracticality : Source
  /-- The items other than movement instructions whose grants last beyond the party's exit. -/
  lasting : Items
  /-- The parties whose operations on the movement area need positive control: airfield checks
  and the other airport operations to which §3-7-1(b) applies. -/
  checks : Parties
  /-- The parties whose use of a gate or the ramp needs local permission, availability, and
  readiness evidence. -/
  localUse : Parties
  deriving DecidableEq, Repr, Inhabited

/-- An item that a clear of the party from its place does not end.  A movement instruction always
ends at an exit. -/
def Airport.lasts (a : Airport) (item : Item) : Bool := item != .instruction && a.lasting.get item

/-- `h` holds an `a` with no fact in `stop` after it. -/
def Since (a : Fact) (stop : Fact → Prop) (h : List Fact) : Prop :=
  ∃ newer older, h = newer ++ a :: older ∧ ∀ f ∈ newer, ¬ stop f

/-- `p` is in `place`: observed there and not observed clear since. -/
def Present (h : List Fact) (p : Party) (place : Place) : Prop :=
  Since (.enter p place) (· = .clear p place) h

/-- Two-way radio is established for `p` and not lost: with the tower where one operates. -/
def Radio (h : List Fact) (p : Party) : Prop := Since (.radio p) (· = .loseRadio p) h

/-- The latest report says that the training of `p` is current. -/
def Trained (h : List Fact) (p : Party) : Prop := Since (.trained p true) (· = .trained p false) h

/-- An entry or a clear of `p`. -/
def Moves (p : Party) (f : Fact) : Prop := (∃ r, f = .enter p r) ∨ ∃ r, f = .clear p r

/-- The tower determined the position of `p`, and `p` has not moved since. -/
def Located (h : List Fact) (p : Party) : Prop := Since (.locate p) (Moves p) h

/-- The escort is reported to accompany `p` at `place`, with no loss of accompaniment, no clear
of `p` or of the escort from `place`, and no entry of the escort there since: a report made
before the escort arrives does not count. -/
def Accompanied (h : List Fact) (p : Party) (place : Place) : Prop :=
  Since (.accompany p place) (fun f => f = .loseEscort p ∨ f = .clear p place ∨
    f = .clear .escort place ∨ f = .enter .escort place) h

/-- `g` grants `item` to `p` at `place`. -/
def Key (p : Party) (place : Place) (item : Item) (g : Grant) : Prop :=
  g.party = p ∧ g.place = place ∧ g.item = item

/-- `q` is observed on the movement area operating in accordance with its movement instruction: a
report of compliance with no later loss of that evidence, entry or clear of `q` on the movement area, no withdrawal of its
instruction, and no grant of a movement instruction to it since. -/
def Complies (h : List Fact) (q : Party) : Prop :=
  Since (.compliance q true) (fun f => f = .compliance q false ∨ f = .enter q .movement ∨
    f = .clear q .movement ∨
    f = .revoke q .movement .instruction ∨ ∃ g, f = .grant g ∧ Key q .movement .instruction g) h

/-- A grant that `key` selects meets `ok` on the history before it, and no later fact ends it,
each judged on the history before that fact. -/
def Latest (key : Grant → Prop) (ok : List Fact → Grant → Prop)
    (ends : List Fact → Fact → Prop) (h : List Fact) : Prop :=
  ∃ newer g older, h = newer ++ .grant g :: older ∧ key g ∧ ok older g ∧
    ∀ front f back, newer = front ++ f :: back → ¬ ends (back ++ .grant g :: older) f

/-- The conditions of a movement instruction at issue: from the control tower, by radio or
directional light, not conditioned on an arrival or a departure, after the tower determined the
position of its party, and, for a party whose operations need positive control, a specific
proceed that states the applicable holds. -/
def Issued (a : Airport) (older : List Fact) (g : Grant) : Prop :=
  g.source = .tower ∧ (g.medium = .radio ∨ g.medium = .light) ∧ g.conditional = false ∧
    Located older g.party ∧ (a.checks.member g.party = true → g.proceed = true ∧ g.holds = true)

/-- A grant from an issuer that may give its item at its place, on its own terms.  Local
permission and availability come from the holder of the place's local authority and readiness
evidence from the holder that the airport names, never from the control tower; escort assignments
and evidence that radio is impractical from the holders that the airport names; agreements,
operational necessity, and signals from the airport; measures from the Administrator; and evidence
of positive control from the tower.  An untrusted grant establishes nothing and replaces
nothing. -/
def Trusted (a : Airport) (older : List Fact) (g : Grant) : Prop :=
  match g.item with
  | .instruction => g.place = .movement ∧ Issued a older g
  | .agreement => g.place = .movement ∧ g.source = .airport
  | .permission | .available =>
    g.source ≠ .tower ∧
      ((g.place = .parking ∧ g.source = a.gate) ∨ (g.place = .ramp ∧ g.source = a.ramp))
  | .ready => g.source ≠ .tower ∧ g.source = a.readiness ∧ (g.place = .parking ∨ g.place = .ramp)
  | .necessity | .signals => g.source = .airport ∧ (g.place = .movement ∨ g.place = .safety)
  | .escort => g.source = a.assignments ∧ (g.place = .movement ∨ g.place = .safety)
  | .impractical => g.source = a.impracticality ∧ (g.place = .movement ∨ g.place = .safety)
  | .measures => g.source = .administrator ∧ (g.place = .movement ∨ g.place = .safety)
  | .positive => g.source = .tower ∧ g.place = .movement

/-- `f` ends the item of `p` at `place` when it is a withdrawal, a clear of the party from `place`
for an item that does not last beyond an exit, or a later trusted grant of the same item, which
replaces it. -/
def Ends (a : Airport) (p : Party) (place : Place) (item : Item) (h : List Fact) (f : Fact) :
    Prop :=
  f = .revoke p place item ∨ (f = .clear p place ∧ a.lasts item = false) ∨
    ∃ g, f = .grant g ∧ Key p place item g ∧ Trusted a h g

/-- `h` holds a fact that `starts` on the history before it, and no later fact `stops` on the
history before that fact. -/
def Recent (starts stops : List Fact → Fact → Prop) (h : List Fact) : Prop :=
  ∃ newer x older, h = newer ++ x :: older ∧ starts older x ∧
    ∀ front f back, newer = front ++ f :: back → ¬ stops (back ++ x :: older) f

/-- `f` disputes the item of `p` at `place`: an untrusted grant of it, the tower's own grant that
fails its terms among them, or a claim against it that the host has not verified. -/
def Disputes (a : Airport) (p : Party) (place : Place) (item : Item) (h : List Fact) (f : Fact) :
    Prop :=
  f = .dispute p place item ∨ ∃ g, f = .grant g ∧ Key p place item g ∧ ¬ Trusted a h g

/-- `f` resolves a dispute of the item: a host-verified resolution or a trusted grant. -/
def Resolves (a : Airport) (p : Party) (place : Place) (item : Item) (h : List Fact) (f : Fact) :
    Prop :=
  f = .resolve p place item ∨ ∃ g, f = .grant g ∧ Key p place item g ∧ Trusted a h g

/-- The item of `p` at `place` is in dispute, and nothing has resolved the dispute since. -/
def Contested (a : Airport) (h : List Fact) (p : Party) (place : Place) (item : Item) : Prop :=
  Recent (Disputes a p place item) (Resolves a p place item) h

/-- `q` holds a trusted movement instruction that is not a following instruction. -/
def Direct (a : Airport) (h : List Fact) (q : Party) : Prop :=
  Latest (Key q .movement .instruction) (fun older g => Trusted a older g ∧ g.follows = false)
    (Ends a q .movement .instruction) h

/-- The leader of a following instruction at its issue: an aircraft other than the instruction's
party, named unambiguously, observed on the movement area, holding a direct instruction that is
not in dispute, and observed operating in accordance with it. -/
def Leads (a : Airport) (older : List Fact) (g : Grant) : Prop :=
  g.leader ≠ g.party ∧ g.leader.flies = true ∧ g.distinct = true ∧
    Present older g.leader .movement ∧ Direct a older g.leader ∧
    ¬ Contested a older g.leader .movement .instruction ∧ Complies older g.leader

/-- A trusted grant that, as a following instruction, has a leader. -/
def Valid (a : Airport) (older : List Fact) (g : Grant) : Prop :=
  Trusted a older g ∧ (g.item = .instruction → g.follows = true → Leads a older g)

/-- The item of `p` at `place` holds: its latest trusted grant is valid and nothing ended it. -/
def Effective (a : Airport) (h : List Fact) (p : Party) (place : Place) (item : Item) : Prop :=
  Latest (Key p place item) (Valid a) (Ends a p place item) h

/-- The item holds and is not in dispute. -/
def InForce (a : Airport) (h : List Fact) (p : Party) (place : Place) (item : Item) : Prop :=
  Effective a h p place item ∧ ¬ Contested a h p place item

/-- The movement instruction of `p` holds, and its terms meet `P`. -/
def Holds (a : Airport) (h : List Fact) (p : Party) (P : Terms → Prop) : Prop :=
  Latest (Key p .movement .instruction) (fun older g => Valid a older g ∧ P g.terms)
    (Ends a p .movement .instruction) h

/-- The movement instruction of `p` is a following instruction behind `q`, and since its issue no
fact has ended it, `q` has not been observed clear of the movement area, and `q`'s own movement
instruction has not ended. -/
def Followed (a : Airport) (h : List Fact) (p q : Party) : Prop :=
  Latest (Key p .movement .instruction)
    (fun older g => Valid a older g ∧ g.follows = true ∧ g.leader = q)
    (fun older f => Ends a p .movement .instruction older f ∨ f = .clear q .movement ∨
      Ends a q .movement .instruction older f) h

/-- `p` holds an undisputed movement instruction whose scope is where `p` is, or `p` is on the
movement area; if it is a following instruction, its leader has not left the movement area or lost
its instruction since its issue and its instruction is not in dispute now; and, for a party whose
operations need positive control, evidence of positive control is in force.  A party whose
operations do not need positive control may hold an applicable agreement instead. -/
def Instructed (a : Airport) (h : List Fact) (p : Party) : Prop :=
  (Holds a h p (fun t => Present h p t.scope ∨ Present h p .movement) ∧
      ¬ Contested a h p .movement .instruction ∧
      (∀ q, Holds a h p (fun t => t.follows = true ∧ t.leader = q) →
        Followed a h p q ∧ ¬ Contested a h q .movement .instruction) ∧
      (a.checks.member p = true → InForce a h p .movement .positive)) ∨
    (a.checks.member p = false ∧ InForce a h p .movement .agreement)

/-- The latest trusted movement instruction of `q` is a following instruction, valid or not. -/
def Following (a : Airport) (h : List Fact) (q : Party) : Prop :=
  Latest (Key q .movement .instruction) (fun older g => Trusted a older g ∧ g.follows = true)
    (Ends a q .movement .instruction) h

/-- A following instruction `g` rests, at its issue, on a basis outside this model: its leader is
not an aircraft, or the leader's latest trusted movement instruction is itself a following one, or
the leader holds an agreement in force without an effective movement instruction.  The test reads
the leader's authority, not its position: a leader on such a basis is outside this model whether
or not it is on the movement area. -/
def Outside (a : Airport) (older : List Fact) (g : Grant) : Prop :=
  g.leader.flies = false ∨ Following a older g.leader ∨
    (¬ Effective a older g.leader .movement .instruction ∧
      InForce a older g.leader .movement .agreement)

/-- The latest trusted movement instruction of `p` is a following instruction on a basis outside
this model. -/
def Foreign (a : Airport) (h : List Fact) (p : Party) : Prop :=
  Latest (Key p .movement .instruction)
    (fun older g => Trusted a older g ∧ g.follows = true ∧ Outside a older g)
    (Ends a p .movement .instruction) h

/-- `p` is accompanied at `place` by the escort under a confirmed assignment, and the escort has
two-way radio with the tower and is there. -/
def Escorted (a : Airport) (h : List Fact) (p : Party) (place : Place) : Prop :=
  p ≠ .escort ∧ InForce a h p place .escort ∧ Accompanied h p place ∧ Radio h .escort ∧
    Present h .escort place

/-- Measures that the Administrator authorized, with evidence that two-way radio with the
participant or its escort is operationally impractical. -/
def Measured (a : Airport) (h : List Fact) (p : Party) (place : Place) : Prop :=
  InForce a h p place .measures ∧ InForce a h p place .impractical

/-- The control of a pedestrian or ground vehicle at `place` under §139.329(c) or (d). -/
def Controlled (a : Airport) (h : List Fact) (p : Party) (place : Place) : Prop :=
  if a.tower then Radio h p ∨ Escorted a h p place ∨ Measured a h p place
  else Radio h p ∨ InForce a h p place .signals

/-- The reasons for which a proposal can fail. -/
inductive Finding where
  | permission
  | availability
  | readiness
  | instruction
  | procedures
  | necessity
  | training
  | control
  | escortAuthority
  | escortTraining
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- The project scenarios' local requirements apply to the use of a gate or the ramp by `p`. -/
def Local (a : Airport) (p : Party) (place : Place) : Prop :=
  a.localUse.member p = true ∧ (place = .parking ∨ place = .ramp)

/-- §139.329 governs the entry of `p` into `place`: a pedestrian or ground vehicle, a movement
or safety area, a covered airport. -/
def Regulated (a : Airport) (p : Party) (place : Place) : Prop :=
  p.flies = false ∧ (place = .movement ∨ place = .safety) ∧ a.covered = true

/-- The requirements of the entry of `p` into `place` that concern `p` alone.  `unknown` holds
where no rule of the model authorizes the entry: an aircraft in a safety area, an aircraft on the
movement area without an operating tower, a pedestrian or ground vehicle in a movement or safety
area at an airport that part 139 does not cover, and an entry onto the movement area that rests
on a following instruction on a basis outside this model. -/
def Basic (a : Airport) (h : List Fact) (p : Party) (place : Place) : Finding → Prop
  | .permission => Local a p place ∧ ¬ InForce a h p place .permission
  | .availability => Local a p place ∧ ¬ InForce a h p place .available
  | .readiness => Local a p place ∧ ¬ InForce a h p place .ready
  | .instruction => place = .movement ∧ a.tower = true ∧ ¬ Instructed a h p
  | .procedures => Regulated a p place ∧ a.procedures = false
  | .necessity => Regulated a p place ∧ ¬ InForce a h p place .necessity
  | .training => Regulated a p place ∧ ¬ Trained h p
  | .control => Regulated a p place ∧ ¬ Controlled a h p place
  | .escortAuthority | .escortTraining => False
  | .unknown =>
    (p.flies = true ∧ (place = .safety ∨ (place = .movement ∧ a.tower = false))) ∨
      (p.flies = false ∧ (place = .movement ∨ place = .safety) ∧ a.covered = false) ∨
      (place = .movement ∧ a.tower = true ∧ ¬ Instructed a h p ∧ Foreign a h p)

/-- A pedestrian or ground vehicle with an escort assignment in force, without its own radio and
without measures, relies on the escort for control with a tower in operation. -/
def UsesEscort (a : Airport) (h : List Fact) (p : Party) (place : Place) : Prop :=
  Regulated a p place ∧ a.tower = true ∧ p ≠ .escort ∧ InForce a h p place .escort ∧
    ¬ Radio h p ∧ ¬ Measured a h p place

/-- The requirement that each finding names fails for the entry of `p` into `place` after `h`.
For a party that relies on the escort, the escort's own authority there, its requirements other
than training, and its training are findings of their own. -/
def Missing (a : Airport) (h : List Fact) (p : Party) (place : Place) : Finding → Prop
  | .escortAuthority =>
    UsesEscort a h p place ∧ ∃ k, k ≠ .training ∧ Basic a h .escort place k
  | .escortTraining => UsesEscort a h p place ∧ ¬ Trained h .escort
  | k => Basic a h p place k

/-- The entry of `p` into `place` after `h` has the evidence that it needs. -/
def Authorized (a : Airport) (h : List Fact) (p : Party) (place : Place) : Prop :=
  ∀ k, ¬ Missing a h p place k

/-- `p` entered `place` without the evidence that its entry needed and has not been observed
clear since.  An observation of `p` in `place` while it is there is no new entry. -/
def Unresolved (a : Airport) (h : List Fact) (p : Party) (place : Place) : Prop :=
  ∃ newer older, h = newer ++ .enter p place :: older ∧ ¬ Present older p place ∧
    ¬ Authorized a older p place ∧ Fact.clear p place ∉ newer

/-- `p` is in `place` without the evidence that its entry would need now. -/
def Lapsed (a : Airport) (h : List Fact) (p : Party) (place : Place) : Prop :=
  Present h p place ∧ ¬ Authorized a h p place

end Demos.ATC.Apron
