module

public import LeanExe.Base

@[expose] public section

/-! The relief of one position at a staffed airport tower: the transfer of position responsibility
from one outgoing specialist to one incoming specialist in one episode.  This is a project model
for simulation.  It follows FAA JO 7110.65BB Change 3, Appendix A, §§5 and 6, and paragraph
3-6-1(a), and FAA JO 7210.3, paragraph 2-2-4, for a tower without the ERAM VCI exception.  A change
of a flight's controller, a transfer between positions, the opening or closing of a tower, the
release of a movement, first-duty familiarization, attendance software, and the design of the
facility's checklist are outside the model.

A history lists the acts of the episode, newest first.  Each act has a tag whose role is fixed
(`Tag.role`): the incoming specialist, the outgoing specialist, or the host, which reports its
judgments.  An act of a specialist counts only when its actor is the specialist of its role
(`Setup.attributed`).  Three first events divide the history.  The first indication that the
preview is done (`ready`) ends the preview, whether or not the preview was complete.  The first
indication of assumption by the incoming specialist (`assume`) is the attempt, which closes every
precondition of assumption, whether or not they were met.  The first release by the outgoing
specialist after the attempt is the transfer, which opens the review.

* Preview, by the incoming specialist before the first `ready` and before the attempt: a review of
  the checklist and the status information area, or a pre-position briefing that the host judges
  an authorized equivalent; then, after that review and in any order, observation of the
  equipment, operational situation, and work environment, listening to voice communications and
  observing operational actions, and a correlation of current and pending aircraft and vehicles
  with movement information that the host judges complete; then `ready`.
* Verbal briefing, after the first `ready` and before the attempt: the outgoing specialist briefs
  each topic (abnormal items not posted, special interests, weather, aircraft traffic, vehicle
  traffic, and the communication status of all known aircraft) with the host's judgment of full
  coverage, conveys the pertinent status information, and both specialists assess the briefing as
  complete and accurate.  Each specialist's latest assessment during the briefing must be
  affirmative.  Before the attempt, the outgoing specialist ensures accurate display of the
  assigned status items or relays them to the position responsible.
* Questions: each question of the host's roster must be asked, answered completely, and resolved
  before the attempt.  The stage of a question follows its latest ask: a new ask, also of an open
  question, starts a new attempt at it, so an earlier answer or resolution cannot settle a later
  ask, and an answer to one question settles no other.
* Assumption: the first `assume` by the incoming specialist.  The release follows it, with the
  outgoing specialist's noting of the time.
* Review, after the release: verification and updating of the information and a check of the
  equipment by the incoming specialist; a review of the prescribed sources with advice on
  omissions and updates, a check for needed assistance with its provision or summoning when
  needed, and a notice of status corrections to the position responsible when needed, by the
  outgoing specialist; then the outgoing specialist signs on the incoming specialist with the
  release time and signs off or indicates completion.
* ASDE: on an installation where it applies, its status is determined during the briefing or,
  after the attempt, as soon as possible, which the host judges of the first determination after
  the attempt.
* Recording: the briefing is recorded to the maximum extent practicable, which the host judges.

A duplicate or inverted transition of the one attempt is irregular: a second `ready`, a `ready`
after the attempt, a second attempt, a release before the attempt, a second release, a sign-on
before the release or a second one, and a sign-off or completion before sign-on or after an
earlier one.  So is an act by a specialist other than the one of its role, and an ask, answer,
or resolution of question 0 or before the verbal briefing.  An irregular act sets the error
flag for its phase and advances no step of the episode.  For a question, an
answer without an open ask, a resolution without a complete answer, and an act by another than
the specialist of its role are irregular.

The trusted inputs, which no check of the model establishes, are these.

1. The history holds every act of the episode, each once and in the order in which it happened,
   from before the preview, and attributes each act of a specialist to the specialist who
   performed it.  The host reports an authorized equivalent action as the act that it replaces.
2. The two specialists have distinct positive identities, fixed for the episode.
3. The roster holds every question that the relief needs before the attempt, each once, with a
   positive identity, and the question of every ask, answer, and resolution before the attempt is
   on it.  A question first asked after the attempt belongs to the review: it is not on the roster,
   and neither answer reads its stage or an answer or resolution of it out of order.  An act
   about it by another than the specialist of its role, and an act about the question 0, remain
   irregular acts of the episode.
4. The host's judgments are accurate: location at the position or under procedures that the
   facility air traffic manager established and authorized, reference to the facility's position
   relief checklist, applicability of each topic, of ASDE, of assistance, and of status
   corrections, full coverage of a briefed topic, completeness of a correlation, of the conveyed
   status information, and of an answer, the ensured display and the relay of status items,
   authorization of an equivalent pre-position briefing, adequacy of each review step and of the
   handling of new information, completed communication, timeliness of an ASDE determination after
   the attempt, and recording to the maximum extent practicable.
5. The fidelity of the information is outside the model: it checks that the acts and judgments
   occurred, and that the briefed and displayed information is true is a separate assumption.
6. The time of the release and the time of the sign-on are words of one clock; the model compares
   them for equality and imposes no cutoff.

The attempt is an observation of its own (`Attempted`): it records that the incoming specialist
indicated assumption, even prematurely, and endorses nothing.  No act, finding, or answer of this
model discharges a runway duty; an unresolved activity on a runway remains a separate issue.  A
host may withhold new endorsements during the relief until the completed relief is met, as a
conservative project policy. -/

namespace Demos.ATC.Relief

/-! ## Acts -/

inductive Role where
  | incoming
  | outgoing
  | host
  deriving DecidableEq, Repr, Inhabited

/-- The topics of the verbal briefing. -/
inductive Topic where
  | abnormal
  | special
  | weather
  | aircraft
  | vehicles
  | communications
  deriving DecidableEq, Repr, Inhabited

/-- The points of the host's judgments.  `atPosition` and `authorized` are the two permitted
locations of the relief, `checklist` the reference to the facility's checklist, the six topic
points the applicability of each topic, `asde` the applicability of ASDE, `assistance` and
`corrections` the need for assistance and for status corrections, and `recorded` the recording of
the briefing to the maximum extent practicable. -/
inductive Point where
  | atPosition
  | authorized
  | checklist
  | abnormal
  | special
  | weather
  | aircraft
  | vehicles
  | communications
  | asde
  | assistance
  | corrections
  | recorded
  deriving DecidableEq, Repr, Inhabited

/-- The acts.  The comment of each gives its role and what its fields mean; `value` is the host's
judgment of the act. -/
inductive Tag where
  /-- Incoming: review of the checklist and the status information area. -/
  | review
  /-- Incoming: a pre-position briefing; `value`, an authorized equivalent of the review. -/
  | prebrief
  /-- Incoming: observation of equipment, operational situation, and work environment. -/
  | observe
  /-- Incoming: listening to voice communications and observing operational actions. -/
  | listen
  /-- Incoming: correlation of current and pending aircraft and vehicles with movement
  information; `value`, complete. -/
  | correlate
  /-- Incoming: the preview is done and the verbal briefing may begin. -/
  | ready
  /-- Outgoing: a briefing of `topic`; `value`, full coverage. -/
  | brief
  /-- Outgoing: the pertinent status information conveyed; `value`, complete. -/
  | convey
  /-- Outgoing: the display of its own status items ensured; `value`, ensured. -/
  | display
  /-- Outgoing: status relayed to the position responsible for its display; `value`, done. -/
  | relay
  /-- Incoming: assessment of the briefing; `value`, complete and accurate. -/
  | assessIncoming
  /-- Outgoing: assessment of the briefing; `value`, complete and accurate. -/
  | assessOutgoing
  /-- Incoming: asks the question `question`. -/
  | ask
  /-- Outgoing: answers the question `question`; `value`, completely. -/
  | answer
  /-- Incoming: resolves the question `question`. -/
  | resolve
  /-- Incoming: determines the status of ASDE; `value`, as soon as possible, which counts after
  the attempt. -/
  | asde
  /-- Incoming: indicates assumption of position responsibility. -/
  | assume
  /-- Outgoing: releases the position; `value`, the time noted; `time`, the time. -/
  | release
  /-- Incoming: checks, verifies, and updates the information; `value`, adequate. -/
  | verify
  /-- Incoming: checks the position equipment; `value`, adequate. -/
  | equipment
  /-- Outgoing: reviews the prescribed sources and advises of omissions and updates; `value`,
  adequate. -/
  | advise
  /-- Outgoing: checks whether assistance is needed. -/
  | check
  /-- Outgoing: provides or summons assistance; `value`, done. -/
  | assist
  /-- Outgoing: notifies the position responsible of status corrections; `value`, done. -/
  | notify
  /-- Outgoing signs on the incoming specialist at `time`. -/
  | signOn
  /-- Outgoing: signs off the position. -/
  | signOff
  /-- Outgoing: indicates that the relief is complete. -/
  | complete
  /-- Host: the judgment `value` at `point`. -/
  | judge
  deriving DecidableEq, Repr, Inhabited

def Tag.role : Tag → Role
  | .review => .incoming
  | .prebrief => .incoming
  | .observe => .incoming
  | .listen => .incoming
  | .correlate => .incoming
  | .ready => .incoming
  | .brief => .outgoing
  | .convey => .outgoing
  | .display => .outgoing
  | .relay => .outgoing
  | .assessIncoming => .incoming
  | .assessOutgoing => .outgoing
  | .ask => .incoming
  | .answer => .outgoing
  | .resolve => .incoming
  | .asde => .incoming
  | .assume => .incoming
  | .release => .outgoing
  | .verify => .incoming
  | .equipment => .incoming
  | .advise => .outgoing
  | .check => .outgoing
  | .assist => .outgoing
  | .notify => .outgoing
  | .signOn => .outgoing
  | .signOff => .outgoing
  | .complete => .outgoing
  | .judge => .host

/-- The identities of the two specialists. -/
structure Setup where
  outgoing : UInt64
  incoming : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- One act.  A tag reads only the fields that its comment names. -/
structure Act where
  tag : Tag
  actor : UInt64
  question : UInt64
  topic : Topic
  point : Point
  value : Bool
  time : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The actor of `a` is the specialist of the role of its tag; a judgment is the host's. -/
def Setup.attributed (s : Setup) (a : Act) : Bool :=
  match a.tag.role with
  | .incoming => a.actor == s.incoming
  | .outgoing => a.actor == s.outgoing
  | .host => true

/-- `a` is the act `t` by the specialist of its role. -/
def step (s : Setup) (t : Tag) (a : Act) : Bool := a.tag == t && s.attributed a

/-- The attempt: an indication of assumption by the incoming specialist. -/
def isAttempt (s : Setup) (a : Act) : Bool := step s .assume a

/-- The point of a topic's applicability. -/
def Topic.point : Topic → Point
  | .abnormal => .abnormal
  | .special => .special
  | .weather => .weather
  | .aircraft => .aircraft
  | .vehicles => .vehicles
  | .communications => .communications

/-- A point judged before the attempt: the judgments of the preconditions of assumption. -/
def Point.pre : Point → Bool
  | .atPosition => true
  | .authorized => true
  | .checklist => true
  | .abnormal => true
  | .special => true
  | .weather => true
  | .aircraft => true
  | .vehicles => true
  | .communications => true
  | .asde => false
  | .assistance => false
  | .corrections => false
  | .recorded => false

/-! ## Values and grades -/

/-- The host's judgments at one point: none, only yes, only no, or both. -/
inductive Value where
  | unknown
  | yes
  | no
  | conflict
  deriving DecidableEq, Repr, Inhabited

def Value.note (v : Value) (b : Bool) : Value :=
  match v with
  | .unknown => if b then .yes else .no
  | .yes => if b then .yes else .conflict
  | .no => if b then .conflict else .no
  | .conflict => .conflict

/-- One of two permitted alternatives: conflict if either is in conflict, otherwise yes if either
is yes, no if both are no, and unknown otherwise. -/
def Value.either (x y : Value) : Value :=
  if x == .conflict || y == .conflict then .conflict
  else if x == .yes || y == .yes then .yes
  else if x == .no && y == .no then .no
  else .unknown

inductive Grade where
  | met
  | failed
  | pending
  | unknown
  | inconsistent
  deriving DecidableEq, Repr, Inhabited

/-- The worse of two grades: failed, then inconsistent, unknown, pending, and met. -/
def Grade.worse (g h : Grade) : Grade :=
  if g == .failed || h == .failed then .failed
  else if g == .inconsistent || h == .inconsistent then .inconsistent
  else if g == .unknown || h == .unknown then .unknown
  else if g == .pending || h == .pending then .pending
  else .met

def Value.toGrade : Value → Grade
  | .unknown => .unknown
  | .yes => .met
  | .no => .failed
  | .conflict => .inconsistent

/-- A step that must be done before its window closes: met when done, failed when the window
closed without it, and pending otherwise. -/
def window (done closed : Bool) : Grade :=
  if done then .met else if closed then .failed else .pending

/-- A step that the judgment `v` makes necessary: inconsistent on a conflict, met when it does not
apply or the step is done, unknown when the applicability is unknown and the step is not done, and
the window's grade when it applies. -/
def applied (v : Value) (done closed : Bool) : Grade :=
  match v with
  | .conflict => .inconsistent
  | .no => .met
  | .yes => window done closed
  | .unknown => if done then .met else .unknown

/-! ## Records -/

/-- The host's judgments, one value for each point. -/
structure Judgments where
  atPosition : Value
  authorized : Value
  checklist : Value
  abnormal : Value
  special : Value
  weather : Value
  aircraft : Value
  vehicles : Value
  communications : Value
  asde : Value
  assistance : Value
  corrections : Value
  recorded : Value
  deriving DecidableEq, Repr, Inhabited

def Judgments.applies (j : Judgments) : Topic → Value
  | .abnormal => j.abnormal
  | .special => j.special
  | .weather => j.weather
  | .aircraft => j.aircraft
  | .vehicles => j.vehicles
  | .communications => j.communications

/-- The steps before the attempt. -/
structure Marks where
  reviewed : Bool
  observed : Bool
  listened : Bool
  correlated : Bool
  readied : Bool
  abnormal : Bool
  special : Bool
  weather : Bool
  aircraft : Bool
  vehicles : Bool
  communications : Bool
  conveyed : Bool
  displayed : Bool
  relayed : Bool
  assessedIncoming : Bool
  assessedOutgoing : Bool
  asdeBriefed : Bool
  deriving DecidableEq, Repr, Inhabited

def Marks.covered (m : Marks) : Topic → Bool
  | .abnormal => m.abnormal
  | .special => m.special
  | .weather => m.weather
  | .aircraft => m.aircraft
  | .vehicles => m.vehicles
  | .communications => m.communications

/-- The attempt and the steps after it.  `releaseTime` is the time of a release that noted it,
and 0 otherwise. -/
structure After where
  attempted : Bool
  released : Bool
  noted : Bool
  releaseTime : UInt64
  signedOn : Bool
  signMatch : Bool
  ended : Bool
  verified : Bool
  equipment : Bool
  advised : Bool
  checked : Bool
  assisted : Bool
  notified : Bool
  asdeTimely : Bool
  asdeLate : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The record of an episode: judgments, steps, and irregular acts before (`early`) and after
(`late`) the attempt. -/
structure Episode where
  judgments : Judgments
  marks : Marks
  after : After
  early : Bool
  late : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The stage of a question's latest ask. -/
inductive Stage where
  | unasked
  | asked
  | answered
  | resolved
  deriving DecidableEq, Repr, Inhabited

/-- The record of one question: its stage, whether an act about it was irregular, whether the
attempt occurred, and the stage and irregularity at the attempt. -/
structure Question where
  id : UInt64
  stage : Stage
  irregular : Bool
  attempted : Bool
  frozen : Stage
  frozenIrregular : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## Findings, written once over the records -/

inductive Finding where
  | location
  | checklist
  | preview
  | briefing
  | status
  | assessment
  | regularBefore
  | transfer
  | verification
  | equipment
  | advice
  | assistance
  | corrections
  | signing
  | asde
  | recording
  | regularAfter
  deriving DecidableEq, Repr, Inhabited

def topicGrade (e : Episode) (t : Topic) : Grade :=
  applied (e.judgments.applies t) (e.marks.covered t) e.after.attempted

def briefingGrade (e : Episode) : Grade :=
  (topicGrade e .abnormal).worse ((topicGrade e .special).worse ((topicGrade e .weather).worse
    ((topicGrade e .aircraft).worse ((topicGrade e .vehicles).worse
      (topicGrade e .communications)))))

def previewDone (e : Episode) : Bool :=
  e.marks.reviewed && e.marks.observed && e.marks.listened && e.marks.correlated &&
    e.marks.readied

def asdeGrade (e : Episode) : Grade :=
  match e.judgments.asde with
  | .conflict => .inconsistent
  | .no => .met
  | .unknown => if e.marks.asdeBriefed || e.after.asdeTimely then .met else .unknown
  | .yes =>
    if e.marks.asdeBriefed || e.after.asdeTimely then .met
    else if e.after.asdeLate then .failed
    else .pending

/-- The grade of one finding of an episode.  A precondition of assumption closes at the attempt;
the review of the position closes at sign-on. -/
def grade (f : Finding) (e : Episode) : Grade :=
  match f with
  | .location => (e.judgments.atPosition.either e.judgments.authorized).toGrade
  | .checklist => e.judgments.checklist.toGrade
  | .preview => window (previewDone e) (e.marks.readied || e.after.attempted)
  | .briefing => briefingGrade e
  | .status =>
    window (e.marks.conveyed && (e.marks.displayed || e.marks.relayed)) e.after.attempted
  | .assessment =>
    window (e.marks.assessedIncoming && e.marks.assessedOutgoing) e.after.attempted
  | .regularBefore => if e.early then .inconsistent else .met
  | .transfer => if e.after.released then (if e.after.noted then .met else .failed) else .pending
  | .verification => window e.after.verified e.after.signedOn
  | .equipment => window e.after.equipment e.after.signedOn
  | .advice => window e.after.advised e.after.signedOn
  | .assistance =>
    (window e.after.checked e.after.signedOn).worse
      (applied e.judgments.assistance e.after.assisted e.after.signedOn)
  | .corrections => applied e.judgments.corrections e.after.notified e.after.signedOn
  | .signing =>
    if e.after.signedOn then (if e.after.signMatch then window e.after.ended false else .failed)
    else .pending
  | .asde => asdeGrade e
  | .recording => e.judgments.recorded.toGrade
  | .regularAfter => if e.late then .inconsistent else .met

/-- The answer for assumption from the findings before the attempt and the grade `questions` of
the roster's questions. -/
def assumptionGrade (e : Episode) (questions : Grade) : Grade :=
  (grade .location e).worse ((grade .checklist e).worse ((grade .preview e).worse
    ((grade .briefing e).worse ((grade .status e).worse ((grade .assessment e).worse
      (questions.worse (grade .regularBefore e)))))))

/-- The answer for the completed relief: the answer for assumption and every finding after it. -/
def reliefGrade (e : Episode) (questions : Grade) : Grade :=
  (assumptionGrade e questions).worse ((grade .transfer e).worse ((grade .verification e).worse
    ((grade .equipment e).worse ((grade .advice e).worse ((grade .assistance e).worse
      ((grade .corrections e).worse ((grade .signing e).worse ((grade .asde e).worse
        ((grade .recording e).worse (grade .regularAfter e))))))))))

def stageGrade (st : Stage) (irregular closed : Bool) : Grade :=
  if irregular then .inconsistent else window (st == .resolved) closed

/-- The grade of a question for assumption: at the attempt once it occurred, and as a query on
the current stage before. -/
def Question.standing (q : Question) : Grade :=
  if q.attempted then stageGrade q.frozen q.frozenIrregular true
  else stageGrade q.stage q.irregular false

/-- The current progress of a question, also after the attempt. -/
def Question.progress (q : Question) : Grade := stageGrade q.stage q.irregular false

/-! ## The history -/

/-- An act `a` of `h` meets `R` with the history `older` before it. -/
def Occurs (R : List Act → Act → Prop) (h : List Act) : Prop :=
  ∃ newer a older, h = newer ++ a :: older ∧ R older a

/-- `a` is the act `t` by the specialist of its role. -/
def Step (s : Setup) (t : Tag) (a : Act) : Prop := a.tag = t ∧ s.attributed a = true

def Attempted (s : Setup) (h : List Act) : Prop := Occurs (fun _ a => Step s .assume a) h

/-- A `ready` before the attempt. -/
def Readied (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .ready a ∧ ¬ Attempted s o) h

/-- A release after the attempt. -/
def Released (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .release a ∧ Attempted s o) h

/-- The preview: before the first `ready` and before the attempt. -/
def Previewing (s : Setup) (o : List Act) : Prop := ¬ Readied s o ∧ ¬ Attempted s o

/-- The verbal briefing: after the first `ready` and before the attempt. -/
def Briefing (s : Setup) (o : List Act) : Prop := Readied s o ∧ ¬ Attempted s o

def Reviewed (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => (Step s .review a ∨ (Step s .prebrief a ∧ a.value = true)) ∧
    Previewing s o) h

def Observed (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .observe a ∧ Reviewed s o ∧ Previewing s o) h

def Listened (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .listen a ∧ Reviewed s o ∧ Previewing s o) h

def Correlated (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .correlate a ∧ a.value = true ∧ Reviewed s o ∧ Previewing s o) h

def Covered (s : Setup) (t : Topic) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .brief a ∧ a.topic = t ∧ a.value = true ∧ Briefing s o) h

def Conveyed (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .convey a ∧ a.value = true ∧ Briefing s o) h

def Displayed (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .display a ∧ a.value = true ∧ ¬ Attempted s o) h

def Relayed (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .relay a ∧ a.value = true ∧ ¬ Attempted s o) h

def CurrentAssessment (s : Setup) (t : Tag) (h : List Act) : Prop :=
  ∃ newer a older, h = newer ++ a :: older ∧ Step s t a ∧ Briefing s older ∧ a.value = true ∧
    ∀ p b q, newer = p ++ b :: q → ¬ (Step s t b ∧ Briefing s (q ++ a :: older))

def AssessedIncoming (s : Setup) : List Act → Prop := CurrentAssessment s .assessIncoming

def AssessedOutgoing (s : Setup) : List Act → Prop := CurrentAssessment s .assessOutgoing

def AsdeBriefed (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .asde a ∧ Briefing s o) h

/-- A determination of ASDE status after the attempt. -/
def AsdeAfter (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .asde a ∧ Attempted s o) h

/-- The first determination after the attempt, judged as soon as possible. -/
def AsdeTimely (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .asde a ∧ a.value = true ∧ Attempted s o ∧ ¬ AsdeAfter s o) h

/-- The first determination after the attempt, judged late. -/
def AsdeLate (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .asde a ∧ a.value = false ∧ Attempted s o ∧ ¬ AsdeAfter s o) h

/-- The first release after the attempt noted the time `t`. -/
def NotedAt (s : Setup) (t : UInt64) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .release a ∧ a.value = true ∧ a.time = t ∧ Attempted s o ∧
    ¬ Released s o) h

def Noted (s : Setup) (h : List Act) : Prop := ∃ t, NotedAt s t h

open Classical in
/-- The time that the first release noted, and 0 when it noted none. -/
noncomputable def releaseTime (s : Setup) (h : List Act) : UInt64 :=
  if p : ∃ t, NotedAt s t h then Classical.choose p else 0

def SignedOn (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .signOn a ∧ Released s o) h

/-- The first sign-on after the release used the time that the release noted. -/
def SignedAtRelease (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .signOn a ∧ Released s o ∧ ¬ SignedOn s o ∧ NotedAt s a.time o) h

def Ended (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => (Step s .signOff a ∨ Step s .complete a) ∧ SignedOn s o) h

def Reviewing (s : Setup) (h : List Act) : Prop :=
  Released s h ∧ ¬ SignedOn s h

def ReviewAct (s : Setup) (t : Tag) (h : List Act) : Prop :=
  Occurs (fun o a => Step s t a ∧ a.value = true ∧ Reviewing s o) h

def Checked (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Step s .check a ∧ Reviewing s o ∧ ReviewAct s .advise o) h

/-- Equipment follows verification.  Assistance and correction follow the review for omissions
and the check for needed assistance. -/
def Prerequisite (s : Setup) (t : Tag) (h : List Act) : Prop :=
  match t with
  | .equipment => ReviewAct s .verify h
  | .assist | .notify => Checked s h
  | _ => True

def Done (s : Setup) (t : Tag) (h : List Act) : Prop :=
  Occurs (fun o a => Step s t a ∧ a.value = true ∧ Reviewing s o ∧ Prerequisite s t o) h

/-- A judgment `b` at `p`; a point of a precondition counts only before the attempt. -/
def Judged (s : Setup) (p : Point) (b : Bool) (h : List Act) : Prop :=
  Occurs (fun o a => a.tag = .judge ∧ a.point = p ∧ a.value = b ∧ (p.pre = true → ¬ Attempted s o))
    h

open Classical in
noncomputable def Value.of (yes no : Prop) : Value :=
  if yes ∧ no then .conflict else if yes then .yes else if no then .no else .unknown

noncomputable def judgment (s : Setup) (p : Point) (h : List Act) : Value :=
  Value.of (Judged s p true h) (Judged s p false h)

/-- The irregular acts: an act by another than the specialist of its role, a duplicate or
inverted transition, and an act about the question 0. -/
def Irregular (s : Setup) (o : List Act) (a : Act) : Prop :=
  s.attributed a = false ∨
    (Step s .ready a ∧ (Readied s o ∨ Attempted s o)) ∨
    (Step s .assume a ∧ Attempted s o) ∨
    (Step s .release a ∧ (¬ Attempted s o ∨ Released s o)) ∨
    (Step s .signOn a ∧ (¬ Released s o ∨ SignedOn s o)) ∨
    ((Step s .signOff a ∨ Step s .complete a) ∧ (¬ SignedOn s o ∨ Ended s o)) ∨
    ((a.tag = .ask ∨ a.tag = .answer ∨ a.tag = .resolve) ∧
      (a.question = 0 ∨ (¬ Readied s o ∧ ¬ Attempted s o)))

def Early (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Irregular s o a ∧ ¬ Attempted s o) h

def Late (s : Setup) (h : List Act) : Prop :=
  Occurs (fun o a => Irregular s o a ∧ Attempted s o) h

open Classical in
/-- The record of the episode after `h`, from the history alone. -/
noncomputable def Episode.of (s : Setup) (h : List Act) : Episode where
  judgments :=
    ⟨judgment s .atPosition h, judgment s .authorized h, judgment s .checklist h,
      judgment s .abnormal h, judgment s .special h, judgment s .weather h,
      judgment s .aircraft h, judgment s .vehicles h, judgment s .communications h,
      judgment s .asde h, judgment s .assistance h, judgment s .corrections h,
      judgment s .recorded h⟩
  marks :=
    ⟨decide (Reviewed s h), decide (Observed s h), decide (Listened s h),
      decide (Correlated s h), decide (Readied s h), decide (Covered s .abnormal h),
      decide (Covered s .special h), decide (Covered s .weather h),
      decide (Covered s .aircraft h), decide (Covered s .vehicles h),
      decide (Covered s .communications h), decide (Conveyed s h), decide (Displayed s h),
      decide (Relayed s h), decide (AssessedIncoming s h), decide (AssessedOutgoing s h),
      decide (AsdeBriefed s h)⟩
  after :=
    ⟨decide (Attempted s h), decide (Released s h), decide (Noted s h), releaseTime s h,
      decide (SignedOn s h), decide (SignedAtRelease s h), decide (Ended s h),
      decide (Done s .verify h), decide (Done s .equipment h), decide (Done s .advise h),
      decide (Checked s h), decide (Done s .assist h), decide (Done s .notify h),
      decide (AsdeTimely s h), decide (AsdeLate s h)⟩
  early := decide (Early s h)
  late := decide (Late s h)

/-! ## Questions over the history -/

def Asks (s : Setup) (q : UInt64) (a : Act) : Prop := Step s .ask a ∧ a.question = q

def Completes (s : Setup) (q : UInt64) (a : Act) : Prop :=
  Step s .answer a ∧ a.question = q ∧ a.value = true

def Resolves (s : Setup) (q : UInt64) (a : Act) : Prop := Step s .resolve a ∧ a.question = q

/-- An act about the question `q`, by any actor. -/
def About (q : UInt64) (a : Act) : Prop :=
  (a.tag = .ask ∨ a.tag = .answer ∨ a.tag = .resolve) ∧ a.question = q

def QAsked (s : Setup) (q : UInt64) (h : List Act) : Prop := Occurs (fun _ a => Asks s q a) h

/-- A complete answer after an ask, with no later ask. -/
def QAnswered (s : Setup) (q : UInt64) (h : List Act) : Prop :=
  ∃ newer a older, h = newer ++ a :: older ∧ Completes s q a ∧ QAsked s q older ∧
    ∀ b ∈ newer, ¬ Asks s q b

/-- A resolution after such an answer, with no later ask. -/
def QResolved (s : Setup) (q : UInt64) (h : List Act) : Prop :=
  ∃ newer a older, h = newer ++ a :: older ∧ Resolves s q a ∧ QAnswered s q older ∧
    ∀ b ∈ newer, ¬ Asks s q b

open Classical in
noncomputable def stageOf (s : Setup) (q : UInt64) (h : List Act) : Stage :=
  if ¬ QAsked s q h then .unasked
  else if QResolved s q h then .resolved
  else if QAnswered s q h then .answered
  else .asked

/-- An irregular act about `q`: by another than the specialist of its role, an answer without an
open ask, or a resolution without a complete answer. -/
def QIrregular (s : Setup) (q : UInt64) (h : List Act) : Prop :=
  Occurs (fun o a => About q a ∧
    (s.attributed a = false ∨
      (a.tag = .answer ∧ stageOf s q o ≠ .asked) ∨
      (a.tag = .resolve ∧ stageOf s q o ≠ .answered))) h

/-- The history before its first attempt, or all of it when it holds none. -/
def before (s : Setup) : List Act → List Act
  | [] => []
  | a :: h => if h.any (isAttempt s) then before s h else if isAttempt s a then h else a :: h

open Classical in
/-- The record of the question `q` after `h`, from the history alone. -/
noncomputable def Question.of (s : Setup) (q : UInt64) (h : List Act) : Question :=
  ⟨q, stageOf s q h, decide (QIrregular s q h), decide (Attempted s h),
    if Attempted s h then stageOf s q (before s h) else .unasked,
    decide (Attempted s h ∧ QIrregular s q (before s h))⟩

/-- The grade of the roster's questions for assumption: the worst of their grades. -/
noncomputable def rosterGrade (s : Setup) (roster : List UInt64) (h : List Act) : Grade :=
  roster.foldr (fun q g => (Question.of s q h).standing.worse g) .met

/-! ## The conditions of the answers -/

/-- The conditions of an endorsed assumption after `h`, with the roster `roster`.  Each predicate
reads its own window, so every condition is met before the attempt when one occurred: the location
and the checklist, the ordered preview ended by `ready`, each topic briefed fully after `ready` or
judged not to apply, the status information conveyed and displayed or relayed, both assessments,
every question of the roster resolved on the history before the attempt without an irregular act
about it, and no irregular act before the attempt. -/
structure Endorsable (s : Setup) (roster : List UInt64) (h : List Act) : Prop where
  location : (judgment s .atPosition h = .yes ∨ judgment s .authorized h = .yes) ∧
    judgment s .atPosition h ≠ .conflict ∧ judgment s .authorized h ≠ .conflict
  checklist : judgment s .checklist h = .yes
  reviewed : Reviewed s h
  observed : Observed s h
  listened : Listened s h
  correlated : Correlated s h
  readied : Readied s h
  topics : ∀ t : Topic,
    judgment s t.point h ≠ .conflict ∧ (judgment s t.point h = .no ∨ Covered s t h)
  status : Conveyed s h ∧ (Displayed s h ∨ Relayed s h)
  assessed : AssessedIncoming s h ∧ AssessedOutgoing s h
  questions : ∀ q ∈ roster,
    stageOf s q (before s h) = .resolved ∧ ¬ QIrregular s q (before s h)
  regular : ¬ Early s h

/-- The conditions of a completed relief after `h`: an endorsed assumption, the release after the
attempt with its time noted, review between release and sign-on, assistance and status
corrections where the host judges them needed, the first sign-on after the release at the noted
time, a sign-off or an indication of completion, ASDE status where it applies, the recording of
the briefing, and no irregular act of the episode (`Irregular`) after the attempt.  The stage of
a question first asked after the attempt, and an answer or resolution of it out of order, are
outside the completed relief. -/
structure Completed (s : Setup) (roster : List UInt64) (h : List Act) : Prop where
  endorsed : Endorsable s roster h
  noted : Noted s h
  verified : Done s .verify h
  equipment : Done s .equipment h
  advised : Done s .advise h
  checked : Checked s h
  assistance : judgment s .assistance h ≠ .conflict ∧
    (judgment s .assistance h = .no ∨ Done s .assist h)
  corrections : judgment s .corrections h ≠ .conflict ∧
    (judgment s .corrections h = .no ∨ Done s .notify h)
  signed : SignedAtRelease s h
  ended : Ended s h
  asde : judgment s .asde h ≠ .conflict ∧
    (judgment s .asde h = .no ∨ AsdeBriefed s h ∨ AsdeTimely s h)
  recorded : judgment s .recorded h = .yes
  regular : ¬ Late s h

end Demos.ATC.Relief
