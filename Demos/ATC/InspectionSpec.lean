module

public import LeanExe.Base

@[expose] public section

/-! Decision criteria for an airport operator's self-inspections, condition reporting, and snow
and ice control under 14 CFR §§139.327, 139.339, and 139.313, for a research simulation.  The
criteria grade each required finding of each key as met, failed, pending, unknown, or
inconsistent from the history of host-supplied events.

A key names one subject of a requirement: an inspection period under the daily schedule or under
the schedule of the Airport Certification Manual, an unusual condition, an accident or incident,
a member of the inspection personnel, an instruction that a member must receive, an airport
condition in one of the nine categories of §139.339(c), the dissemination of a condition to one
air carrier, a snow or ice event, the notification of one air carrier under §139.313(b)(5), or
one element of the inspection program, the condition reporting systems, or the snow and ice
control plan.  A key carries its kind, an identifier, and a second identifier: the air carrier
of a dissemination or a notification, and 0 otherwise.  A dissemination names its condition by identifier.
A notification names a contaminant or a snowbank or drift report by identifier.  Each report
starts separate duties for its carriers.  For dissemination, the category and safety findings
belong to the report.  Normal access to a portion and adequate clearance for an aircraft depend
on the carrier, so both judgments belong to the notification.

An event raises a key (its trigger occurred), discharges it (execution evidence that covers this
key), lapses it (the host's judgment that the time allowed for it has run out), or reports a
judgment, true or false, on one point of the key.  Each key has one trigger.  The evidence of a key
after a history (`Evidence.of`) records whether a trigger occurred; whether a duty is due, that is
triggered and neither discharged nor lapsed since; whether a lapse came while it was due (`missed`);
whether a discharge came after the trigger, in time or late (`acted`); whether the key is irregular,
that is triggered a second time or, for a dissemination or a notification, raised itself, or for a
key without a trigger raised at all; and for each point a value: unknown when no judgment counted,
yes or no when the judgments agree, and conflict when both were reported.  A discharge or a lapse
while the key is not due counts for nothing toward its duty, a judgment on a record, a topic, a date
of training, or a channel counts only after the action that it describes, and any other judgment on
a key with a trigger counts only after the trigger, so that evidence counts only on the applicable
side of its trigger.  A missed duty stays missed: a later discharge or record leaves `missed` set,
and a late action still needs its record, its topics, and its channel.  The evidence of an irregular
key stays as it was before the event that made it irregular (`settled`): no later event reaches it,
so that two actions are never mixed in one key's evidence.  A grade of an irregular key is failed
when that evidence shows a failure and inconsistent otherwise, so that an irregular event never
hides a failure recorded before it.  A dissemination or a notification reads its report key's
evidence, which follows the report key's own history: a judgment on the condition after the
dissemination became irregular can still decide whether a lapse recorded before that is a
failure.

A duty's grade (`dutyGrade`) is inconsistent when its scope is in conflict, met when it does not
apply, failed when it applies and was missed, pending when it applies and is due, unknown when
its scope is unknown and it was missed or is due, and met otherwise.  A standard's grade
(`standardGrade`) is inconsistent when its scope or its satisfaction is in conflict, met when it
does not apply or is judged satisfied, failed when it applies and is judged unsatisfied, pending
when it is the execution of snow and ice control for an event that is due and has no judgment,
and unknown otherwise.  A met grade for a key without a trigger rests on the host's inventory:
whether the history holds every trigger is a separate premise of the theorems over an inventory
of keys, never a part of a grade.

The trusted inputs, which no check of the model establishes:

1. The history holds every event about the keys of the inventory, in the order in which they
   happened, and each key names one subject with one trigger: one period, one condition, one
   inspection that an unusual condition requires, one accident or incident, one instruction, one
   carrier of one report, one snow or ice event.  A condition that changes or recurs is a new
   condition with a new identifier, which opens its disseminations and notifications again, and an
   unusual condition that requires inspections at several times has a key for each.  Every key other
   than a dissemination or a notification has second identifier 0.  The host resolves identities and
   reports each event with its exact key; the criteria match an event to a key by equality of all
   three fields, and a raise of a condition to its disseminations and notifications by the
   identifier.
2. No two conditions share an identifier, whatever their kinds, so that the identifier of a
   dissemination or a notification names one condition.  The host passes the report key's
   evidence to the criteria; `fits` checks that it answers the key and was triggered when the key
   was, and a grade means what it says only when `fits` holds.
3. The inventory of keys of each requirement is complete: it holds every period of the
   applicable schedule, every unusual condition, accident, and incident, every member of the
   inspection personnel and every instruction due, every condition, every air carrier that a
   dissemination or a notification concerns, every snow or ice event, and every element.  This
   is a premise of `Demos.ATC.Inspection.inventory_met`, never part of a grade.
4. A raise reports the trigger when it occurs.  A discharge reports, for each key separately, that
   an action satisfies that key: an inspection by authorized methods covering it, an instruction
   completed, condition information received by the collecting office, a dissemination or
   notification to that carrier of that report, or the completion of snow and ice control for an
   event.  When one action satisfies overlapping duties, the host reports a discharge for each key
   that it satisfies.  A raise of a dissemination, notification, inspection personnel member, or
   element key itself makes the key irregular: the trigger of a dissemination or a notification is
   its report key's raise, and the others have none.  The discharge and the lapse of a snow or ice
   event end only the pending grade of its unjudged execution; the timeliness of snow and ice
   control is the judgment on its commencement.
5. A lapse reports the host's judgment that the time allowed has run out: the day or the
   manual's period, "immediately", "when required", 12 consecutive calendar months, or
   "prompt".  The criteria contain no number for any of these.
6. Every judgment is the host's or an external checker's: whether an unusual condition may
   affect safe air carrier operations, whether an event is an accident or incident, whether an
   element is provided, a record's content and its retention (from the external record checker),
   a member's qualification under §139.303, whether training was completed after June 9, 2004,
   whether an instruction covered each topic, a condition's category and whether it may affect
   safe operations, whether a carrier is a recipient, whether a carrier normally has access
   to a portion of the movement area and winter clearing suffices for its aircraft, whether a
   channel was appropriate and authorized, and the promptness, completeness, placement,
   materials, and timely commencement of snow and ice control.  A judgment is never withdrawn: a
   contradicting judgment makes the point a conflict.
7. The airport's facts are external findings and hold for the whole history: whether the
   airport holds a certificate under part 139, whether its Airport Certification Manual replaces
   the daily schedule, and whether it is required to have a snow and ice control plan.  The
   manual's schedule replaces only the daily schedule: unusual conditions and accidents and
   incidents keep their own duties.

The criteria judge evidence; they establish no fact about the airport, and a grade other than
met is no evidence of a violation. -/

namespace Demos.ATC.Inspection

/-- The subject of a key. -/
inductive Kind where
  /-- An inspection period under the daily schedule of §139.327(a)(1). -/
  | daily
  /-- An inspection period under a schedule that the Airport Certification Manual requires. -/
  | manual
  /-- One inspection that an unusual condition, such as construction or weather, requires under
  §139.327(a)(2); a condition that requires inspections at several times has a key for each. -/
  | unusual
  /-- An accident or incident of §139.327(a)(3). -/
  | accident
  /-- A member of the inspection personnel. -/
  | person
  /-- An initial or recurrent instruction that a member must receive under §139.327(b)(3). -/
  | instruction
  /-- Conditions of §139.339(c)(1)–(9). -/
  | construction
  | irregularity
  | contaminant
  | drift
  | objects
  | lighting
  | hazard
  | rescue
  | other
  /-- The dissemination of a condition to one air carrier. -/
  | notice
  /-- A snow or ice event. -/
  | snow
  /-- The notification of one air carrier of an insufficiently cleared portion, §139.313(b)(5). -/
  | clearing
  /-- Elements of §139.327(b) and §139.339(b). -/
  | equipment
  | communication
  | personnel
  | reporting
  | strikes
  | systems
  /-- The snow and ice control plan of §139.313(a) and its procedures of §139.313(b)(1)–(5). -/
  | plan
  | planRemoval
  | planPlacement
  | planMaterials
  | planCommencement
  | planNotification
  deriving DecidableEq, Repr, Inhabited

structure Key where
  kind : Kind
  id : UInt64
  other : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The kinds whose duty is an inspection. -/
def Kind.inspected : Kind → Bool
  | .daily | .manual | .unusual | .accident => true
  | _ => false

/-- The nine kinds of airport conditions. -/
def Kind.reported : Kind → Bool
  | .construction | .irregularity | .contaminant | .drift | .objects | .lighting | .hazard
  | .rescue | .other => true
  | _ => false

/-- The elements of the inspection program and the condition reporting systems. -/
def Kind.program : Kind → Bool
  | .equipment | .communication | .personnel | .reporting | .strikes | .systems => true
  | _ => false

/-- The snow and ice control plan and its procedures. -/
def Kind.planned : Kind → Bool
  | .plan | .planRemoval | .planPlacement | .planMaterials | .planCommencement
  | .planNotification => true
  | _ => false

/-- Kinds without a trigger: judgments on them count from the start of the history. -/
def Kind.standing (k : Kind) : Bool := k == .person || k.program || k.planned

/-- Disseminations and notifications: their trigger is the raise of their report key. -/
def Kind.relayed : Kind → Bool
  | .notice | .clearing => true
  | _ => false

/-- `r` is the report key of `k`: a condition of any of the nine kinds with the identifier of a
dissemination and second identifier 0, or a contaminant or drift report for a notification. -/
def Key.answers (k r : Key) : Bool :=
  ((k.kind == .notice && r.kind.reported) || (k.kind == .clearing &&
    (r.kind == .contaminant || r.kind == .drift))) &&
    r.id == k.id && r.other == 0

/-- A point of a key on which the host reports judgments. -/
inductive Point where
  /-- An unusual condition may affect safe air carrier operations; an event is an accident or
  incident. -/
  | requires
  /-- An element is provided. -/
  | present
  /-- A record holds its required content: conditions found and all corrective action, or the
  description and date of training, or the dissemination. -/
  | content
  /-- A record is kept for its required period. -/
  | retention
  /-- Training was completed after June 9, 2004. -/
  | dated
  /-- Instruction topics of §139.327(b)(3)(i)–(v). -/
  | familiarity
  | emergency
  | notam
  | pedestrians
  | discrepancy
  /-- A member is qualified under §139.303. -/
  | qualified
  /-- A condition falls within its category of §139.339(c). -/
  | category
  /-- A condition may affect the safe operations of air carriers. -/
  | safety
  /-- A carrier is a recipient: it uses the airport. -/
  | recipient
  /-- The channel met the NOTAM and authorized system requirements of §139.339(b). -/
  | channel
  /-- Snow, ice, and slush were removed or controlled from every movement area promptly and as
  completely as practical. -/
  | removal
  /-- Snow was placed so that every affected aircraft clears banks and drifts. -/
  | placement
  /-- Materials were authorized and sufficiently adherent. -/
  | materials
  /-- Snow and ice control began in time. -/
  | commencement
  /-- The portion of the movement area is normally available to this carrier. -/
  | available
  /-- Winter clearing of this portion is insufficient for safe use by the carrier's aircraft. -/
  | insufficient
  deriving DecidableEq, Repr, Inhabited

/-- The points whose judgments describe an action: a record, the date and the topics of an
instruction, and the channel of a dissemination or notification.  Their judgments count only
after the action. -/
def Point.action : Point → Bool
  | .content | .retention | .dated | .familiarity | .emergency | .notam | .pedestrians
  | .discrepancy | .channel => true
  | _ => false

inductive Event where
  | raise (k : Key)
  | discharge (k : Key)
  | lapse (k : Key)
  | judge (k : Key) (p : Point) (b : Bool)
  deriving DecidableEq, Repr

/-- The evidence on one point: no judgment, agreeing judgments true or false, or both. -/
inductive Value where
  | unknown
  | yes
  | no
  | conflict
  deriving DecidableEq, Repr, Inhabited

/-- The value after one more judgment `b`. -/
def Value.note (v : Value) (b : Bool) : Value :=
  match v with
  | .unknown => if b then .yes else .no
  | .yes => if b then .yes else .conflict
  | .no => if b then .conflict else .no
  | .conflict => .conflict

/-- Conjunction: conflict if either part is in conflict, otherwise no if either part is no, yes if
both are yes, and unknown otherwise. -/
def Value.both (x y : Value) : Value :=
  if x == .conflict || y == .conflict then .conflict
  else if x == .no || y == .no then .no
  else if x == .yes && y == .yes then .yes
  else .unknown

def Value.negate : Value → Value
  | .yes => .no
  | .no => .yes
  | v => v

/-- A definite value. -/
def Value.ofFlag (b : Bool) : Value := if b then .yes else .no

/-- The value of a point whose judgments include true exactly when `y` and false exactly when
`n`. -/
def Value.ofPair (y n : Bool) : Value :=
  if y then (if n then .conflict else .yes) else (if n then .no else .unknown)

/-- A value for each point. -/
structure Values where
  requires : Value
  present : Value
  content : Value
  retention : Value
  dated : Value
  familiarity : Value
  emergency : Value
  notam : Value
  pedestrians : Value
  discrepancy : Value
  qualified : Value
  category : Value
  safety : Value
  recipient : Value
  channel : Value
  removal : Value
  placement : Value
  materials : Value
  commencement : Value
  available : Value
  insufficient : Value
  deriving DecidableEq, Repr, Inhabited

def Values.read (s : Values) : Point → Value
  | .requires => s.requires
  | .present => s.present
  | .content => s.content
  | .retention => s.retention
  | .dated => s.dated
  | .familiarity => s.familiarity
  | .emergency => s.emergency
  | .notam => s.notam
  | .pedestrians => s.pedestrians
  | .discrepancy => s.discrepancy
  | .qualified => s.qualified
  | .category => s.category
  | .safety => s.safety
  | .recipient => s.recipient
  | .channel => s.channel
  | .removal => s.removal
  | .placement => s.placement
  | .materials => s.materials
  | .commencement => s.commencement
  | .available => s.available
  | .insufficient => s.insufficient

def Values.ofFun (f : Point → Value) : Values :=
  ⟨f .requires, f .present, f .content, f .retention, f .dated, f .familiarity, f .emergency,
    f .notam, f .pedestrians, f .discrepancy, f .qualified, f .category, f .safety, f .recipient,
    f .channel, f .removal, f .placement, f .materials, f .commencement, f .available,
    f .insufficient⟩

/-- The evidence of a key: its values and whether it was triggered, is due, lapsed while due, was
discharged after a trigger, and is irregular. -/
structure Evidence where
  key : Key
  values : Values
  raised : Bool
  due : Bool
  missed : Bool
  acted : Bool
  irregular : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## The history -/

/-- The event `f` is a trigger of `k`: for a dissemination or a notification a raise of its report
key, for a standing key nothing, and for every other key a raise of `k`. -/
def triggers (k : Key) : Event → Bool
  | .raise r => if k.kind.relayed then k.answers r else if k.kind.standing then false
    else decide (r = k)
  | _ => false

/-- A trigger of `k` occurred. -/
def Raised (h : List Event) (k : Key) : Prop := ∃ f ∈ h, triggers k f = true

/-- A trigger of `k` occurred, and since the latest one `k` was neither discharged nor lapsed.
Histories list events newest first. -/
def Due (h : List Event) (k : Key) : Prop :=
  ∃ newer f older, h = newer ++ f :: older ∧ triggers k f = true ∧
    Event.discharge k ∉ newer ∧ Event.lapse k ∉ newer

/-- `k` lapsed while it was due. -/
def Missed (h : List Event) (k : Key) : Prop :=
  ∃ newer older, h = newer ++ .lapse k :: older ∧ Due older k

/-- `k` was discharged after a trigger, in time or late: the action that a record, a topic, or a
channel describes. -/
def Acted (h : List Event) (k : Key) : Prop :=
  ∃ newer older, h = newer ++ .discharge k :: older ∧ Raised older k

/-- The event `f` after the history `h` breaks the rule that a key has at most one trigger: it is
a trigger of `k` after an earlier trigger, or a raise of `k` itself when the trigger of `k` is
another key's raise or `k` has none. -/
def Breaks (k : Key) (h : List Event) (f : Event) : Prop :=
  (triggers k f = true ∧ Raised h k) ∨ ((k.kind.relayed || k.kind.standing) = true ∧ f = .raise k)

/-- Some event of `h` broke the rule that `k` has at most one trigger. -/
def Irregular (h : List Event) (k : Key) : Prop :=
  ∃ newer f older, h = newer ++ f :: older ∧ Breaks k older f

/-- A judgment `b` on the point `p` of `k` counts: it was reported, a judgment on an action came
after the action, and any other judgment on a key with a trigger came after a trigger. -/
def Says (h : List Event) (k : Key) (p : Point) (b : Bool) : Prop :=
  ∃ newer older, h = newer ++ .judge k p b :: older ∧
    ((p.action = true ∧ Acted older k) ∨
      (p.action = false ∧ (k.kind.standing = true ∨ Raised older k)))

open Classical in
/-- The history whose events the evidence of `k` reads: `h` while `k` is regular, and once an event
broke the rule of one trigger, the history before the first such event. -/
noncomputable def settled (k : Key) : List Event → List Event
  | [] => []
  | f :: h => if Irregular h k then settled k h else if Breaks k h f then h else f :: h

open Classical in
/-- The evidence of `k` read from the history `h`, without the rule of one trigger. -/
noncomputable def Evidence.read (h : List Event) (k : Key) : Evidence :=
  ⟨k, Values.ofFun fun p => Value.ofPair (decide (Says h k p true)) (decide (Says h k p false)),
    decide (Raised h k), decide (Due h k), decide (Missed h k), decide (Acted h k), false⟩

open Classical in
/-- The evidence of `k` after the history `h`: the evidence read from its settled history, so that
the evidence of an irregular key stays as it was before the event that made it irregular, and
whether it is irregular. -/
noncomputable def Evidence.of (h : List Event) (k : Key) : Evidence :=
  { Evidence.read (settled k h) k with irregular := decide (Irregular h k) }

/-! ## The decision criteria -/

inductive Grade where
  | met
  | failed
  | pending
  | unknown
  | inconsistent
  deriving DecidableEq, Repr, Inhabited

/-- The external findings about the airport. -/
structure Airport where
  /-- The airport holds a certificate under part 139. -/
  covered : Value
  /-- Its Airport Certification Manual requires a schedule other than daily inspections. -/
  manual : Value
  /-- It is required to have a snow and ice control plan. -/
  designated : Value
  deriving DecidableEq, Repr, Inhabited

/-- The required findings. -/
inductive Finding where
  /-- §139.327(a): the inspection of a period, unusual condition, or accident or incident. -/
  | inspection
  /-- §139.327(c)(1): the record of that inspection. -/
  | inspectionRecord
  /-- §139.327(b)(3): a member's qualification under §139.303. -/
  | qualification
  /-- §139.327(b)(3): an initial or recurrent instruction. -/
  | instruction
  /-- §139.327(b)(3)(i)–(v): the topics of an instruction. -/
  | familiarity
  | emergency
  | notam
  | pedestrians
  | discrepancy
  /-- §139.327(c)(2): the record of an instruction. -/
  | trainingRecord
  /-- §139.327(b), §139.339(b), and §139.313(a) and (b): an element is provided. -/
  | element
  /-- §139.339(a): collection of a condition. -/
  | collection
  /-- §139.339(a) and (c): dissemination of a condition to one carrier. -/
  | dissemination
  /-- §139.339(b): the channel of a dissemination or a notification. -/
  | channel
  /-- §139.339(d): the record of a dissemination or a notification. -/
  | disseminationRecord
  /-- §139.313(b)(1)–(4): the execution of snow and ice control for one event. -/
  | removal
  | placement
  | materials
  | commencement
  /-- §139.313(b)(5): the notification of one carrier. -/
  | notification
  deriving DecidableEq, Repr, Inhabited

/-- The grade of a duty whose scope has the value `scope`. -/
def dutyGrade (scope : Value) (e : Evidence) : Grade :=
  match scope with
  | .conflict => .inconsistent
  | .no => .met
  | .yes => if e.missed then .failed else if e.due then .pending else .met
  | .unknown => if e.missed || e.due then .unknown else .met

/-- The grade of a standard whose scope and satisfaction have the values `scope` and `sat`, with
`waiting` whether the event that it describes is still due. -/
def standardGrade (scope sat : Value) (waiting : Bool) : Grade :=
  if scope == .conflict || sat == .conflict then .inconsistent
  else if scope == .no then .met
  else if sat == .yes then .met
  else if sat == .no && scope == .yes then .failed
  else if sat == .unknown && scope == .yes && waiting then .pending
  else .unknown

/-- The scope of an inspection duty: the daily schedule unless the manual replaces it, the
manual's schedule when it does, and an unusual condition or an accident or incident by its own
judgment, whatever the manual says. -/
def inspectionScope (a : Airport) (e : Evidence) : Value :=
  match e.key.kind with
  | .daily => a.covered.both a.manual.negate
  | .manual => a.covered.both a.manual
  | _ => a.covered.both e.values.requires

/-- The scope of a dissemination of the condition `r` to a carrier: the condition falls within its
category and may affect safe operations, and the carrier is a recipient.  The scope of a
notification depends on the snow and ice plan requirement, the carrier's use of the airport,
its normal access to the portion, and insufficient winter clearing for its aircraft. -/
def noticeScope (a : Airport) (e r : Evidence) : Value :=
  if e.key.kind == .notice then
    a.covered.both (r.values.category.both (r.values.safety.both e.values.recipient))
  else
    a.covered.both (a.designated.both (e.values.available.both
      (e.values.recipient.both e.values.insufficient)))

/-- The scope of an element. -/
def elementScope (a : Airport) (k : Kind) : Value :=
  if k.planned then a.covered.both a.designated else a.covered

/-- The scope of the execution of snow and ice control for an event. -/
def snowScope (a : Airport) (e : Evidence) : Value :=
  a.covered.both (a.designated.both (Value.ofFlag e.raised))

/-- `r` is the evidence of the report key of `e`, and it was triggered when `e` was. -/
def reports (e r : Evidence) : Bool := e.key.answers r.key && (!e.raised || r.raised)

/-- The finding `f` applies to the key of `e`, with `r` the report key of a dissemination or a
notification. -/
def fits (f : Finding) (e r : Evidence) : Bool :=
  match f with
  | .inspection | .inspectionRecord => e.key.kind.inspected
  | .qualification => e.key.kind == .person
  | .instruction | .familiarity | .emergency | .notam | .pedestrians | .discrepancy
  | .trainingRecord => e.key.kind == .instruction
  | .element => e.key.kind.program || e.key.kind.planned
  | .collection => e.key.kind.reported && e.key.other == 0
  | .dissemination => e.key.kind == .notice && reports e r
  | .notification => e.key.kind == .clearing && reports e r
  | .channel | .disseminationRecord => reports e r
  | .removal | .placement | .materials | .commencement => e.key.kind == .snow

/-- The findings whose subject is a duty with a trigger. -/
def Finding.duty : Finding → Bool
  | .inspection | .instruction | .collection | .dissemination | .notification => true
  | _ => false

/-- The scope of the finding `f` of the key of `e`, with `r` the report key of a dissemination or a
notification: yes when the requirement applies, no when it does not, unknown or conflict by the
evidence.  A record, a topic, and a channel apply to an action that was taken, in time or late;
an execution of snow and ice control applies to an event that was raised. -/
def scope (a : Airport) (f : Finding) (e r : Evidence) : Value :=
  match f with
  | .inspection => inspectionScope a e
  | .inspectionRecord => (inspectionScope a e).both (Value.ofFlag e.acted)
  | .qualification | .instruction => a.covered
  | .familiarity | .emergency | .notam | .pedestrians | .discrepancy =>
    a.covered.both (Value.ofFlag e.acted)
  | .trainingRecord => a.covered.both ((Value.ofFlag e.acted).both e.values.dated)
  | .element => elementScope a e.key.kind
  | .collection => a.covered.both (e.values.category.both e.values.safety)
  | .dissemination | .notification => noticeScope a e r
  | .channel | .disseminationRecord => (noticeScope a e r).both (Value.ofFlag e.acted)
  | .removal | .placement | .materials | .commencement => snowScope a e

/-- The satisfaction of a standard: the record's content and retention, the qualification, the
topic, the element, the channel, or the execution.  A duty's grade does not read it. -/
def satisfaction (f : Finding) (e : Evidence) : Value :=
  match f with
  | .inspectionRecord | .trainingRecord | .disseminationRecord =>
    e.values.content.both e.values.retention
  | .qualification => e.values.qualified
  | .familiarity => e.values.familiarity
  | .emergency => e.values.emergency
  | .notam => e.values.notam
  | .pedestrians => e.values.pedestrians
  | .discrepancy => e.values.discrepancy
  | .element => e.values.present
  | .channel => e.values.channel
  | .removal => e.values.removal
  | .placement => e.values.placement
  | .materials => e.values.materials
  | .commencement => e.values.commencement
  | .inspection | .instruction | .collection | .dissemination | .notification => .unknown

/-- The execution of snow and ice control for an event. -/
def Finding.execution : Finding → Bool
  | .removal | .placement | .materials | .commencement => true
  | _ => false

/-- The grade of the finding `f` of the key of `e` from its evidence alone, before the rule on
irregular keys.  An execution of snow and ice control without a judgment is pending while its
event is due. -/
def baseGrade (a : Airport) (f : Finding) (e r : Evidence) : Grade :=
  if f.duty then dutyGrade (scope a f e r) e
  else standardGrade (scope a f e r) (satisfaction f e) (f.execution && e.due)

/-- The grade of the finding `f` of the key of `e`, with `r` the report key of a dissemination or
a notification.  It means what it says only when `fits f e r`.  A grade of an irregular key is
failed when its evidence, which stays as it was before the key became irregular, shows a failure,
such as a duty that lapsed while due, and inconsistent otherwise, so that an irregular event
never hides a failure recorded before it. -/
def grade (a : Airport) (f : Finding) (e r : Evidence) : Grade :=
  if e.irregular && baseGrade a f e r != .failed then .inconsistent else baseGrade a f e r

/-- The worse of two grades, for a requirement over several keys: failed before inconsistent,
inconsistent before unknown, unknown before pending, and pending before met. -/
def Grade.worse (g h : Grade) : Grade :=
  if g == .failed || h == .failed then .failed
  else if g == .inconsistent || h == .inconsistent then .inconsistent
  else if g == .unknown || h == .unknown then .unknown
  else if g == .pending || h == .pending then .pending
  else .met

/-- The grade of a requirement over the grades of its keys. -/
def Grade.worst (gs : List Grade) : Grade := gs.foldr Grade.worse .met

/-- The grade of the finding `f` of `k` after the history `h`, with `r` the report key of a
dissemination or a notification. -/
noncomputable def Graded (a : Airport) (f : Finding) (h : List Event) (k r : Key) : Grade :=
  grade a f (Evidence.of h k) (Evidence.of h r)

end Demos.ATC.Inspection
