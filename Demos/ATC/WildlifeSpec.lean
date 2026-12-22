module

@[expose] public section

/-! The duties of a certificate holder under 14 CFR 139.337, wildlife hazard management, in the
reviewed interpretation of the request for a present-day operation.  The model is an evidence
monitor for a research simulation: it reports findings about the holder's duties from evidence
that the caller supplies, and it gives no instruction on handling wildlife.

The section's duties, each with the row that checks it:

* (a), `Occurrence`: when the holder detects a wildlife hazard, immediate action consistent with
  the airport certification manual and the section, whether or not an event of (b) occurred.
* (b), `Occurrence`: an assessment conducted in a manner authorized by the Administrator when an
  event occurs on or near the airport: (1) multiple wildlife strikes to an air carrier aircraft,
  (2) a strike that causes an air carrier aircraft damage or structural failure that adversely
  affects its structural strength, performance, or flight characteristics and that would normally
  require major repair or replacement of the affected component, (3) an engine ingestion of
  wildlife by an air carrier aircraft, or (4) wildlife of a size, or in numbers, capable of causing
  one of the first three, observed to have access to a flight pattern or aircraft movement area.
  The fourth event needs no strike.
* (c), `Occurrence`: an assessment conducted by a wildlife damage management biologist with
  professional training or experience in airport wildlife hazard management, or by a person under
  the direct supervision of such a biologist, that contains an analysis of the events that prompted
  it, the species, their numbers, locations, local movements, and daily and seasonal occurrences,
  the features on and near the airport that attract wildlife and their locations, a description of
  the hazards to air carrier operations, and recommended actions to reduce them.
* (d), `Occurrence` and `Plan`: the submission of the assessment to the Administrator, and the
  Administrator's determination of the need for a plan, an external decision.  The model reads no
  factor of the determination, and the Administrator's approval of the assessment is not an input.
* (e), `Plan`: when the Administrator determines that a plan is needed, a plan that uses the
  assessment as its basis and provides measures for air carrier operations, submitted to and
  approved by the Administrator before its implementation, implemented, and included in the airport
  certification manual as authorized.
* (f), `Plan`: the plan's contents (1) to (7).  The execution of the review procedures of (f)(6)
  has its own rows: `Review` in a chain for each period of 12 consecutive months, and
  `EventReview` for each event of (b)(1), (2), or (3).  The procedures' presence in the plan and
  their execution are separate findings, and an event of (b)(4) alone calls for no event review.

One row checks one circumstance or one review period.  `tally` composes the rows of each kind,
with keys that must increase strictly.  `Episode.summary` keeps four kinds apart: immediate
action, the assessment and its submission, the determination and the plan, and the reviews of a
plan in force.  It also checks that the rows of an episode fit together: a plan row for each
occurrence whose assessment is required or uncertain, carrying that occurrence's submission; an
event row for each occurrence, with its facts, its time, and evidence of a plan in force that the
plan rows support; and a chain for each plan in force, starting at the implementation and ending
with a period whose review did not count.  A missing row makes its kind unknown, a row that
disagrees with another makes it inconsistent, and plan rows whose evidence cannot decide whether
a plan was in force make the reviews unknown or inconsistent.  The links are functions of the
specification on typed rows, which the compiled calls do not compute.

The caller supplies these inputs, which the model takes as given:

* For each occurrence, its key and time, the evidence of each fact, the deadline that the caller
  judges immediate and the evidence of the action, whether that action was consistent with the
  manual and the section, and the record of its assessment: the key that the record cites for this
  occurrence, the evidence of its manner, conductor, and contents, the caller's deadlines, and the
  evidence of its completion and submission.  A record that addresses several occurrences appears
  in the row of each with that row's key, and the caller decides whether a record addresses an
  occurrence.
* For each occurrence whose assessment is required or uncertain, a `Plan` row with the
  Administrator's documented decision, the key that the decision cites, the evidence of the
  assessment's submission, and the plan record: the key whose assessment it cites as its basis,
  the evidence of each content, the caller's deadlines, and the evidence of its submission,
  approval, implementation, and inclusion in the manual.
* For each plan in force, every review period of 12 consecutive months in order from the
  implementation, ending with the first period whose review did not count (outstanding,
  deficient, or uncertain at the time of evaluation), each with its start, the caller's deadline,
  and the record of its review: the key it cites, the evidence that it
  covered effectiveness and the aspects to reevaluate, and the evidence of its completion.  For
  each occurrence, the record of the review that followed it, with the caller's deadline and the
  evidence that a plan was in force.  A periodic review cites the plan's key and an event review
  the occurrence's key, and since a plan's key is an occurrence's key, the caller supplies no
  record for both.
* The caller's deadlines, which the model does not compare with each other, and the times of the
  actions and records, which it does not compare with the occurrence's time.  For each action the
  caller supplies the first record that counts, or the last record when none counts, so that a
  later deficient record does not replace one that met the duty.
* The time of evaluation, at or after every recorded time, on the caller's scale.  Missing
  evidence is `unknown`, contradictory evidence is `inconsistent`, and the model resolves neither.
  A row is replayed at each time of evaluation, and a chain from its first period.

The following choices are assumptions that the request leaves open.

* A deadline is the last time at which an action is in time.  An action after its deadline fails
  whatever the other evidence about it.  An action in time counts only when the evidence of its
  record is `yes`: the record cites the row's key, the action is consistent with the manual, the
  assessment's conductor qualifies and its contents are present, the plan's contents are present,
  or the review covered both aspects.  Otherwise the action does not count, so that the duty is
  pending before its deadline and failed after it, or the finding is unknown or inconsistent.
* A record that cites another key is inconsistent evidence, since the caller supplied it for the
  row, and so are a submission before the assessment it submits, a decision before the
  assessment's submission or without it, a plan submitted before the determination, and an
  approval before the plan's submission or without it.  A decision whose assessment submission is
  unknown is unknown.
* Implementation after the approval meets the order of (e), and implementation at the same time
  is unknown, since the caller's clock does not order them.  Implementation before the plan's
  submission, before the approval, or with no approval fails.  The inclusion in the manual follows
  the same order, so that an inclusion of a plan that was not yet approved fails.  An outstanding
  implementation or inclusion awaits the approval of a submitted plan, and before the plan's
  submission it is pending or failed by its own deadline.
* No determination yet makes every duty of the plan `awaiting` once the assessment was submitted,
  and not applicable before.  The approval of a plan that was not submitted is not applicable.
* A period starts at the review that counted for the previous one, also a late one, so that a
  missed review is a late review of its period or the open period that ends the chain.  After a
  period whose review did not count, the chain is closed, and a further period is inconsistent.
* An event review applies when the occurrence is an event of (b)(1), (2), or (3) and a plan was in
  force, each as the caller's evidence, which the episode checks against the occurrence and plan
  rows.  A plan is in force from its implementation, and plan rows whose decision or
  implementation evidence is missing or contradictory leave it unknown or inconsistent whether a
  plan was in force.  An occurrence whose time is after the time of evaluation makes the review
  kind inconsistent and leaves its other kinds unchanged.
* The caller reports an item of (f) present when the plan meets it, including an item of (f)(2)
  for which the assessment identified no action. -/

namespace Demos.ATC.Wildlife

/-- The caller's evidence about one judgment. -/
inductive Evidence where
  | unknown
  | yes
  | no
  | inconsistent
  deriving DecidableEq, Repr

/-- The evidence of an action: unknown, outstanding (not yet taken), taken at a time, or
inconsistent. -/
inductive Act where
  | unknown
  | outstanding
  | done (t : UInt64)
  | inconsistent
  deriving DecidableEq, Repr

/-- A finding: not applicable, met, pending (a duty of the holder whose deadline has not passed),
awaiting (a decision of the Administrator has not been made), failed, unknown, or inconsistent. -/
inductive Finding where
  | notApplicable
  | met
  | pending
  | awaiting
  | failed
  | unknown
  | inconsistent
  deriving DecidableEq, Repr

/-- The finding of a requirement from the evidence that it is met. -/
def Evidence.finding : Evidence → Finding
  | .yes => .met
  | .no => .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- Conjunction of evidence: `no` when either is `no`, then `inconsistent`, then `unknown`. -/
def Evidence.and : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .inconsistent, _ => .inconsistent
  | _, .inconsistent => .inconsistent
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .yes, .yes => .yes

/-- Disjunction of evidence: `yes` when either is `yes`, then `inconsistent`, then `unknown`. -/
def Evidence.or : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .inconsistent, _ => .inconsistent
  | _, .inconsistent => .inconsistent
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .no, .no => .no

/-- The conjunction of a list of evidence. -/
def Evidence.all : List Evidence → Evidence
  | [] => .yes
  | e :: es => e.and (Evidence.all es)

/-- A finding that applies when the evidence `e` of its condition is `yes`. -/
def Evidence.gate (e : Evidence) (f : Finding) : Finding :=
  match e with
  | .yes => f
  | .no => .notApplicable
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-! Deadlines. -/

/-- An action required by an inclusive deadline. -/
structure Due where
  deadline : UInt64
  act : Act
  deriving DecidableEq, Repr

/-- The finding of an action with a deadline at the time `now`. -/
def Due.finding (d : Due) (now : UInt64) : Finding :=
  match d.act with
  | .done t => if t ≤ d.deadline then .met else .failed
  | .outstanding => if now ≤ d.deadline then .pending else .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The finding of an action whose record counts only when its evidence `ok` is `yes`: an action
after the deadline fails, an action in time with `ok` `no` counts as outstanding, and `ok`
`unknown` or `inconsistent` makes it unknown or inconsistent. -/
def Due.check (d : Due) (ok : Evidence) (now : UInt64) : Finding :=
  match d.act with
  | .done t =>
    if d.deadline < t then .failed
    else
      match ok with
      | .yes => .met
      | .no => if now ≤ d.deadline then .pending else .failed
      | .unknown => .unknown
      | .inconsistent => .inconsistent
  | _ => d.finding now

/-- The time of an action that counts. -/
def Due.counted (d : Due) (ok : Evidence) : Option UInt64 :=
  match d.act with
  | .done t => if ok = .yes then some t else none
  | _ => none

/-- The time of an action, 0 unless it was taken. -/
def Act.time : Act → UInt64
  | .done t => t
  | _ => 0

/-- The action was taken. -/
def Act.isDone : Act → Bool
  | .done _ => true
  | _ => false

/-- Every recorded time of the action is at most `now`. -/
def Act.Before (a : Act) (now : UInt64) : Prop := ∀ t, a = .done t → t ≤ now

/-- The finding of a decision of the Administrator: made, awaited, unknown, or inconsistent. -/
def Act.awaited : Act → Finding
  | .done _ => .met
  | .outstanding => .awaiting
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-! Summaries. -/

/-- The kinds of finding that a set of findings contains. -/
structure Summary where
  failed : Bool
  pending : Bool
  awaiting : Bool
  unknown : Bool
  inconsistent : Bool
  deriving DecidableEq, Repr

def Summary.empty : Summary := ⟨false, false, false, false, false⟩

def Summary.or (a b : Summary) : Summary :=
  ⟨a.failed || b.failed, a.pending || b.pending, a.awaiting || b.awaiting,
    a.unknown || b.unknown, a.inconsistent || b.inconsistent⟩

/-- The summary of one finding.  Met and not applicable contribute nothing. -/
def Finding.summary (f : Finding) : Summary :=
  ⟨f = .failed, f = .pending, f = .awaiting, f = .unknown, f = .inconsistent⟩

/-! Occurrences: (a), (b), (c), and the submission of (d). -/

/-- The facts of one occurrence, each as the caller's evidence. -/
structure Facts where
  /-- (a) The holder detected a wildlife hazard. -/
  hazard : Evidence
  /-- (b) The occurrence was on or near the airport. -/
  near : Evidence
  /-- (b)(1) to (3) The aircraft is an air carrier aircraft. -/
  airCarrier : Evidence
  /-- (b)(1) The aircraft had multiple wildlife strikes. -/
  multiple : Evidence
  /-- (b)(2) A strike caused damage or structural failure that adversely affects the aircraft's
  structural strength, performance, or flight characteristics. -/
  damage : Evidence
  /-- (b)(2) The damage would normally require major repair or replacement of the affected
  component. -/
  major : Evidence
  /-- (b)(3) An engine ingested wildlife. -/
  ingestion : Evidence
  /-- (b)(4) The wildlife was of a size, or in numbers, capable of causing an event of (b)(1),
  (2), or (3). -/
  capable : Evidence
  /-- (b)(4) The wildlife was observed to have access to a flight pattern or aircraft movement
  area. -/
  access : Evidence
  deriving DecidableEq, Repr

/-- (b)(1). -/
def Facts.strikes (f : Facts) : Evidence := f.near.and (f.airCarrier.and f.multiple)

/-- (b)(2): both parts of the damage. -/
def Facts.damaged (f : Facts) : Evidence := f.near.and (f.airCarrier.and (f.damage.and f.major))

/-- (b)(3). -/
def Facts.ingested (f : Facts) : Evidence := f.near.and (f.airCarrier.and f.ingestion)

/-- (b)(4), without a strike. -/
def Facts.observed (f : Facts) : Evidence := f.near.and (f.capable.and f.access)

/-- An event of (b)(1), (2), or (3), which also calls for the review of a plan in force. -/
def Facts.event (f : Facts) : Evidence := f.strikes.or (f.damaged.or f.ingested)

/-- An event of (b): an assessment is required. -/
def Facts.required (f : Facts) : Evidence := f.event.or f.observed

/-- The contents of an assessment under (c). -/
structure Contents where
  analysis : Evidence
  species : Evidence
  numbers : Evidence
  locations : Evidence
  movements : Evidence
  daily : Evidence
  seasonal : Evidence
  attractants : Evidence
  hazards : Evidence
  measures : Evidence
  deriving DecidableEq, Repr

def Contents.list (c : Contents) : List Evidence :=
  [c.analysis, c.species, c.numbers, c.locations, c.movements, c.daily, c.seasonal,
    c.attractants, c.hazards, c.measures]

/-- The record of an assessment. -/
structure Assessment where
  /-- The key of the occurrence that the record cites, as the caller reports it for this row: the
  check compares the caller's report with the row's key. -/
  cites : UInt64
  /-- Conducted in a manner authorized by the Administrator. -/
  authorized : Evidence
  /-- Conducted by a qualified wildlife damage management biologist. -/
  biologist : Evidence
  /-- Conducted by a person under the direct supervision of such a biologist. -/
  supervised : Evidence
  contents : Contents
  /-- The caller's deadline and the completion of the assessment. -/
  due : Due
  /-- The caller's deadline and the submission to the Administrator. -/
  submission : Due
  deriving DecidableEq, Repr

/-- The manner and the conductor of an assessment. -/
def Assessment.conductor (a : Assessment) : Evidence :=
  a.authorized.and (a.biologist.or a.supervised)

/-- One occurrence: a detected hazard, a strike, an ingestion, or an observation. -/
structure Occurrence where
  key : UInt64
  /-- The time of the occurrence, which composes rows and enters no finding of the row. -/
  time : UInt64
  facts : Facts
  /-- The caller's immediate deadline and the action of (a). -/
  action : Due
  /-- The action was consistent with the manual and the section. -/
  consistent : Evidence
  assessment : Assessment
  deriving DecidableEq, Repr

/-- (a): immediate action when a hazard was detected. -/
def Occurrence.actionFinding (o : Occurrence) (now : UInt64) : Finding :=
  o.facts.hazard.gate (o.action.check o.consistent now)

/-- The evidence that the assessment record counts: it cites the occurrence, its manner and
conductor qualify, and every content is present. -/
def Occurrence.quality (o : Occurrence) : Evidence :=
  if o.assessment.cites = o.key then
    o.assessment.conductor.and (Evidence.all o.assessment.contents.list)
  else .inconsistent

/-- (b) and (c): the assessment. -/
def Occurrence.assessmentFinding (o : Occurrence) (now : UInt64) : Finding :=
  o.facts.required.gate (o.assessment.due.check o.quality now)

/-- An assessment record that cites the occurrence was completed. -/
def Occurrence.Recorded (o : Occurrence) : Prop :=
  o.assessment.due.act.isDone = true ∧ o.assessment.cites = o.key

instance (o : Occurrence) : Decidable o.Recorded := by
  unfold Occurrence.Recorded
  infer_instance

/-- The finding of each content of (c), reported for a required assessment whose record cites
the occurrence and was completed. -/
def Occurrence.contentFindings (o : Occurrence) : List Finding :=
  o.assessment.contents.list.map fun e =>
    if o.facts.required = .yes ∧ o.Recorded then e.finding else .notApplicable

/-- The evidence that a submission at `s` submitted the assessment: its record cites the
occurrence and was completed at or before `s`. -/
def Occurrence.submits (o : Occurrence) (s : UInt64) : Evidence :=
  match o.assessment.due.act with
  | .done t => if o.assessment.cites = o.key ∧ t ≤ s then .yes else .inconsistent
  | .outstanding => .inconsistent
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- (d): the submission of the assessment to the Administrator. -/
def Occurrence.submissionFinding (o : Occurrence) (now : UInt64) : Finding :=
  o.facts.required.gate
    (o.assessment.submission.check (o.submits o.assessment.submission.act.time) now)

/-- The summary of the immediate action. -/
def Occurrence.actionSummary (o : Occurrence) (now : UInt64) : Summary :=
  (o.actionFinding now).summary

/-- The summary of the assessment and its submission. -/
def Occurrence.assessmentSummary (o : Occurrence) (now : UInt64) : Summary :=
  (o.assessmentFinding now).summary.or (o.submissionFinding now).summary

/-- Every recorded time of the occurrence is at most `now`. -/
def Occurrence.Canonical (o : Occurrence) (now : UInt64) : Prop :=
  o.action.act.Before now ∧ o.assessment.due.act.Before now ∧
    o.assessment.submission.act.Before now

/-! Determinations and plans: (d), (e), and (f). -/

/-- The Administrator's documented decision on the need for a plan: unknown, no decision yet, a
plan needed, no plan needed, or inconsistent. -/
inductive Decision where
  | unknown
  | awaiting
  | needed (t : UInt64)
  | notNeeded (t : UInt64)
  | inconsistent
  deriving DecidableEq, Repr

/-- The contents of a plan: the two parts of (e) and the items of (f). -/
structure PlanContents where
  /-- (e) The plan uses the assessment as its basis. -/
  basis : Evidence
  /-- (e) Measures to alleviate or eliminate wildlife hazards to air carrier operations. -/
  mitigation : Evidence
  /-- (f)(1) The persons with authority and responsibility for each aspect of the plan. -/
  responsibility : Evidence
  /-- (f)(2) The prioritized actions identified in the assessment. -/
  priorities : Evidence
  /-- (f)(2) Targets for the start and completion of each action. -/
  targets : Evidence
  /-- (f)(2) Wildlife population management. -/
  population : Evidence
  /-- (f)(2) Habitat modification. -/
  habitat : Evidence
  /-- (f)(2) Land use changes. -/
  landUse : Evidence
  /-- (f)(3) The requirements for local, state, and federal wildlife control permits. -/
  permits : Evidence
  /-- (f)(3) Copies of the applicable permits. -/
  copies : Evidence
  /-- (f)(4) The resources: personnel, equipment, and supplies. -/
  resources : Evidence
  /-- (f)(5)(i) The persons responsible for the procedures during air carrier operations. -/
  personnel : Evidence
  /-- (f)(5)(ii) Inspections of the movement areas and other critical areas before air carrier
  operations. -/
  inspection : Evidence
  /-- (f)(5)(iii) Wildlife hazard control measures. -/
  controls : Evidence
  /-- (f)(5)(iv) Effective communication with the air traffic control tower. -/
  communication : Evidence
  /-- (f)(6) The procedure to review and evaluate the plan every 12 consecutive months. -/
  periodic : Evidence
  /-- (f)(6) The procedure to review and evaluate it after an event of (b)(1), (2), or (3). -/
  events : Evidence
  /-- (f)(6)(i) The review covers the plan's effectiveness on and near the airport. -/
  effectiveness : Evidence
  /-- (f)(6)(ii) The review covers the aspects of the assessment to reevaluate. -/
  reevaluation : Evidence
  /-- (f)(7) A training program that gives personnel the knowledge and skills to carry out the
  plan. -/
  training : Evidence
  /-- (f)(7) The training is conducted by a qualified wildlife damage management biologist. -/
  trainer : Evidence
  deriving DecidableEq, Repr

def PlanContents.list (c : PlanContents) : List Evidence :=
  [c.basis, c.mitigation, c.responsibility, c.priorities, c.targets, c.population, c.habitat,
    c.landUse, c.permits, c.copies, c.resources, c.personnel, c.inspection, c.controls,
    c.communication, c.periodic, c.events, c.effectiveness, c.reevaluation, c.training,
    c.trainer]

/-- The Administrator's decision on one occurrence's assessment, and the plan that it requires. -/
structure Plan where
  /-- The occurrence whose assessment the decision concerns. -/
  key : UInt64
  decision : Decision
  /-- The key that the decision record cites. -/
  decisionCites : UInt64
  /-- The submission of the assessment, as in the occurrence's row. -/
  assessed : Act
  /-- The key of the occurrence whose assessment the plan cites as its basis. -/
  cites : UInt64
  contents : PlanContents
  /-- The caller's deadline and the submission of the plan to the Administrator. -/
  submission : Due
  /-- The Administrator's approval of the plan. -/
  approval : Act
  /-- The caller's deadline and the implementation of the plan. -/
  implementation : Due
  /-- The caller's deadline and the plan's inclusion in the airport certification manual. -/
  manual : Due
  deriving DecidableEq, Repr

/-- A documented decision at `t` after the assessment's submission, inconsistent before it or
without it and unknown when the submission is unknown. -/
def Plan.after (p : Plan) (t : UInt64) (d : Decision) : Decision :=
  match p.assessed with
  | .done s => if s ≤ t then d else .inconsistent
  | .outstanding => .inconsistent
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The decision, inconsistent when a decision record cites another key, and ordered after the
assessment's submission. -/
def Plan.determination (p : Plan) : Decision :=
  match p.decision with
  | .needed t => if p.decisionCites = p.key then p.after t (.needed t) else .inconsistent
  | .notNeeded t => if p.decisionCites = p.key then p.after t (.notNeeded t) else .inconsistent
  | d => d

/-- A duty of the plan, which applies when a plan was determined to be needed at `d`.  With no
determination yet, it awaits the Administrator once the assessment was submitted. -/
def Plan.gate (p : Plan) (f : UInt64 → Finding) : Finding :=
  match p.determination with
  | .needed d => f d
  | .notNeeded _ => .notApplicable
  | .awaiting =>
    match p.assessed with
    | .done _ => .awaiting
    | .outstanding => .notApplicable
    | .unknown => .unknown
    | .inconsistent => .inconsistent
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The evidence that the plan record counts: it cites the occurrence, was submitted at or after
the determination at `d`, and holds every content. -/
def Plan.quality (p : Plan) (d : UInt64) : Evidence :=
  if p.cites = p.key ∧ d ≤ p.submission.act.time then Evidence.all p.contents.list
  else .inconsistent

/-- (e): the submission of the plan. -/
def Plan.submissionFinding (p : Plan) (now : UInt64) : Finding :=
  p.gate fun d => p.submission.check (p.quality d) now

/-- The state of the Administrator's approval of a plan: approved at a time, awaited after the
submission, not yet submitted, unknown, or inconsistent. -/
inductive Approval where
  | approved (a : UInt64)
  | awaited
  | unsubmitted
  | unknown
  | inconsistent
  deriving DecidableEq, Repr

/-- The approval: an approval at or after the submission of a plan that cites the occurrence and
was submitted at or after the determination at `d`. -/
def Plan.approvalState (p : Plan) (d : UInt64) : Approval :=
  match p.approval, p.submission.act with
  | .done a, .done s => if p.cites = p.key ∧ d ≤ s ∧ s ≤ a then .approved a else .inconsistent
  | .done _, .outstanding => .inconsistent
  | .done _, .unknown => .unknown
  | .done _, .inconsistent => .inconsistent
  | .outstanding, .done _ => .awaited
  | .outstanding, .outstanding => .unsubmitted
  | .outstanding, .unknown => .unknown
  | .outstanding, .inconsistent => .inconsistent
  | .unknown, _ => .unknown
  | .inconsistent, _ => .inconsistent

def Approval.finding : Approval → Finding
  | .approved _ => .met
  | .awaited => .awaiting
  | .unsubmitted => .notApplicable
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- (e): the Administrator's approval of the plan. -/
def Plan.approvalFinding (p : Plan) : Finding :=
  p.gate fun d => (p.approvalState d).finding

/-- The action was not taken by `i`: taken after `i`, or outstanding. -/
def Act.notBy (a : Act) (i : UInt64) : Bool :=
  match a with
  | .done s => i < s
  | .outstanding => true
  | _ => false

/-- An action of the plan by its deadline and after the approval `ap` of a plan submitted by
`sub`: met after the approval and unknown at the same time; failed before the submission, before
the approval, or with no approval.  An outstanding action awaits the approval of a submitted
plan, and is pending or failed by its own deadline after the approval or before the submission. -/
def Due.afterApproval (x : Due) (ap : Approval) (sub : Act) (now : UInt64) : Finding :=
  match x.act with
  | .done i =>
    if x.deadline < i then .failed
    else if sub.notBy i then .failed
    else
      match ap with
      | .approved a => if a < i then .met else if a = i then .unknown else .failed
      | .awaited => .failed
      | .unsubmitted => .failed
      | .unknown => .unknown
      | .inconsistent => .inconsistent
  | .outstanding =>
    match ap with
    | .approved _ => if now ≤ x.deadline then .pending else .failed
    | .unsubmitted => if now ≤ x.deadline then .pending else .failed
    | .awaited => .awaiting
    | .unknown => .unknown
    | .inconsistent => .inconsistent
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- (e): the implementation of the plan after its approval. -/
def Plan.implementationFinding (p : Plan) (now : UInt64) : Finding :=
  p.gate fun d => p.implementation.afterApproval (p.approvalState d) p.submission.act now

/-- (e): the plan's inclusion in the airport certification manual after its approval. -/
def Plan.manualFinding (p : Plan) (now : UInt64) : Finding :=
  p.gate fun d => p.manual.afterApproval (p.approvalState d) p.submission.act now

/-- A submitted plan record that cites the occurrence and follows a determination that a plan is
needed. -/
def Plan.Recorded (p : Plan) : Prop :=
  match p.determination, p.submission.act with
  | .needed d, .done s => p.cites = p.key ∧ d ≤ s
  | _, _ => False

instance (p : Plan) : Decidable p.Recorded := by
  unfold Plan.Recorded
  cases p.determination <;> cases p.submission.act <;> infer_instance

/-- The finding of each content of the plan, reported for a recorded plan. -/
def Plan.contentFindings (p : Plan) : List Finding :=
  p.contents.list.map fun e => if p.Recorded then e.finding else .notApplicable

def Plan.summary (p : Plan) (now : UInt64) : Summary :=
  (p.submissionFinding now).summary.or (p.approvalFinding.summary.or
    ((p.implementationFinding now).summary.or (p.manualFinding now).summary))

/-- Every recorded time of the row is at most `now`. -/
def Plan.Canonical (p : Plan) (now : UInt64) : Prop :=
  (∀ t, p.decision = .needed t ∨ p.decision = .notNeeded t → t ≤ now) ∧
    p.assessed.Before now ∧ p.submission.act.Before now ∧ p.approval.Before now ∧
    p.implementation.act.Before now ∧ p.manual.act.Before now

/-! Reviews of a plan in force: (f)(6). -/

/-- The record of one review and evaluation of a plan. -/
structure Review where
  /-- The key that the review record cites: the plan's key for a periodic review, the
  occurrence's key for an event review. -/
  cites : UInt64
  /-- The review covered the plan's effectiveness on and near the airport. -/
  effectiveness : Evidence
  /-- The review covered the aspects of the assessment to reevaluate. -/
  reevaluation : Evidence
  /-- The start of the period, or the time of the event. -/
  start : UInt64
  /-- The caller's deadline and the completion of the review. -/
  due : Due
  deriving DecidableEq, Repr

/-- The evidence that the review record counts for the key `key`. -/
def Review.quality (r : Review) (key : UInt64) : Evidence :=
  if r.cites = key then r.effectiveness.and r.reevaluation else .inconsistent

/-- The finding of each aspect of a completed review that cites `key`. -/
def Review.coverage (r : Review) (key : UInt64) : List Finding :=
  [r.effectiveness, r.reevaluation].map fun e =>
    if r.due.act.isDone = true ∧ r.cites = key then e.finding else .notApplicable

/-- The review is in its period and its action is at most `now`. -/
def Review.Canonical (r : Review) (now : UInt64) : Prop :=
  r.start ≤ r.due.deadline ∧ ∀ t, r.due.act = .done t → r.start ≤ t ∧ t ≤ now

/-- Where the next period of a chain starts: anywhere before the first period, at the review that
counted for the previous period, or nowhere after a period whose review did not count. -/
inductive Next where
  | start
  | expect (t : UInt64)
  | closed
  deriving DecidableEq, Repr

/-- The state of a chain of review periods: where the next period starts and the kinds of finding
so far. -/
structure Chain where
  next : Next
  seen : Summary
  deriving DecidableEq, Repr

def Chain.initial : Chain := ⟨.start, Summary.empty⟩

/-- The chain continues at the review that counted, or closes when none counted. -/
def Next.after : Option UInt64 → Next
  | some t => .expect t
  | none => .closed

/-- A period that does not start where the chain expects it, or follows a closed chain. -/
def Review.Broken (r : Review) (c : Chain) : Prop :=
  match c.next with
  | .expect e => r.start ≠ e
  | .closed => True
  | .start => False

instance (r : Review) (c : Chain) : Decidable (r.Broken c) := by
  unfold Review.Broken
  cases c.next <;> infer_instance

/-- The finding of one period of 12 consecutive months for the plan with key `key`. -/
def Review.finding (r : Review) (key : UInt64) (c : Chain) (now : UInt64) : Finding :=
  if r.Broken c then .inconsistent else r.due.check (r.quality key) now

def Chain.step (c : Chain) (key : UInt64) (r : Review) (now : UInt64) : Chain :=
  ⟨Next.after (r.due.counted (r.quality key)), c.seen.or (r.finding key c now).summary⟩

def Chain.run (c : Chain) (key : UInt64) (rs : List Review) (now : UInt64) : Chain :=
  rs.foldl (fun c r => c.step key r now) c

/-- The review that follows one occurrence. -/
structure EventReview where
  /-- The key of the occurrence. -/
  key : UInt64
  facts : Facts
  /-- A plan was in force when the occurrence occurred. -/
  inForce : Evidence
  review : Review
  deriving DecidableEq, Repr

/-- The review applies: an event of (b)(1), (2), or (3) with a plan in force. -/
def EventReview.applies (e : EventReview) : Evidence := e.facts.event.and e.inForce

def EventReview.finding (e : EventReview) (now : UInt64) : Finding :=
  e.applies.gate (e.review.due.check (e.review.quality e.key) now)

/-- The findings of the aspects of an event review that applies. -/
def EventReview.coverage (e : EventReview) : List Finding :=
  if e.applies = .yes then e.review.coverage e.key else [.notApplicable, .notApplicable]

/-! Composition. -/

/-- The composition of rows of one kind: the last key and the kinds of finding so far. -/
structure Tally where
  last : Option UInt64
  seen : Summary
  deriving DecidableEq, Repr

def Tally.initial : Tally := ⟨none, Summary.empty⟩

/-- Add a row whose key follows the last key. -/
def Tally.add (t : Tally) (key : UInt64) (s : Summary) : Option Tally :=
  match t.last with
  | some l => if l < key then some ⟨some key, t.seen.or s⟩ else none
  | none => some ⟨some key, t.seen.or s⟩

/-- The composition of a list of rows, none when the keys do not increase strictly. -/
def tally (rows : List (UInt64 × Summary)) : Option Tally :=
  rows.foldl (fun t r => t.bind fun t => t.add r.1 r.2) (some Tally.initial)

/-- The rows of an episode: every occurrence, every decision, the review periods of every
implemented plan from its implementation, and every event review. -/
structure Episode where
  occurrences : List Occurrence
  plans : List Plan
  periodic : List (UInt64 × List Review)
  events : List EventReview
  deriving DecidableEq, Repr

def Summary.unknownOnly : Summary := ⟨false, false, false, true, false⟩

def Summary.inconsistentOnly : Summary := ⟨false, false, false, false, true⟩

/-- The union of summaries. -/
def Summary.union (ss : List Summary) : Summary := ss.foldr Summary.or Summary.empty

/-- Whether a plan is in force: since its implementation, never, or unknown or inconsistent. -/
inductive Force where
  | since (i : UInt64)
  | never
  | unknown
  | inconsistent
  deriving DecidableEq, Repr

/-- A plan determined to be needed is in force from its implementation.  A plan not needed, not
yet determined, or not implemented is never in force, and missing or contradictory evidence of the
decision or the implementation makes it unknown or inconsistent. -/
def Plan.force (p : Plan) : Force :=
  match p.determination with
  | .needed _ =>
    match p.implementation.act with
    | .done i => .since i
    | .outstanding => .never
    | .unknown => .unknown
    | .inconsistent => .inconsistent
  | .notNeeded _ => .never
  | .awaiting => .never
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The evidence that a plan was in force at `t`. -/
def Force.at (f : Force) (t : UInt64) : Evidence :=
  match f with
  | .since i => if i ≤ t then .yes else .no
  | .never => .no
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The plan rows' evidence that some plan was in force at `t`. -/
def Episode.inForceAt (e : Episode) (t : UInt64) : Evidence :=
  e.plans.foldr (fun p acc => (p.force.at t).or acc) .no

/-- The link of the caller's evidence `c` of a plan in force with the plan rows' evidence `p`:
none when they agree or when the caller's evidence is itself uncertain, inconsistent when they
disagree, and unknown or inconsistent when the plan rows cannot decide. -/
def Evidence.agrees (c p : Evidence) : Summary :=
  match c, p with
  | .yes, .yes => Summary.empty
  | .no, .no => Summary.empty
  | .yes, .no => Summary.inconsistentOnly
  | .no, .yes => Summary.inconsistentOnly
  | .yes, .unknown => Summary.unknownOnly
  | .no, .unknown => Summary.unknownOnly
  | .yes, .inconsistent => Summary.inconsistentOnly
  | .no, .inconsistent => Summary.inconsistentOnly
  | _, _ => Summary.empty

/-- The plan rows fit the occurrences: a plan row for each occurrence whose assessment is required
or uncertain, carrying its submission, and no plan row for another key. -/
def Episode.planLinks (e : Episode) : Summary :=
  (Summary.union (e.occurrences.map fun o =>
    if o.facts.required = .no then Summary.empty
    else
      match e.plans.find? (·.key == o.key) with
      | none => Summary.unknownOnly
      | some p =>
        if p.assessed = o.assessment.submission.act then Summary.empty
        else Summary.inconsistentOnly)).or
  (Summary.union (e.plans.map fun p =>
    if e.occurrences.any fun o => o.key == p.key && o.facts.required != .no then Summary.empty
    else Summary.inconsistentOnly))

/-- The event rows fit the occurrences: an event row for each occurrence, with its facts and its
time as the review's start, an occurrence time at or before `now`, and evidence of a plan in force
that the plan rows support, and no event row for another key. -/
def Episode.eventLinks (e : Episode) (now : UInt64) : Summary :=
  (Summary.union (e.occurrences.map fun o =>
    match e.events.find? (·.key == o.key) with
    | none => Summary.unknownOnly
    | some r =>
      if r.facts = o.facts ∧ r.review.start = o.time ∧ o.time ≤ now then
        r.inForce.agrees (e.inForceAt o.time)
      else Summary.inconsistentOnly)).or
  (Summary.union (e.events.map fun r =>
    if e.occurrences.any (·.key == r.key) then Summary.empty else Summary.inconsistentOnly))

/-- The chains fit the plans: a chain for each plan in force, starting at the implementation and
ending with a period whose review did not count, unknown when a plan's force is unknown, and no
chain for a plan never in force or for another key. -/
def Episode.chainLinks (e : Episode) : Summary :=
  (Summary.union (e.plans.map fun p =>
    match p.force with
    | .since i =>
      match e.periodic.find? (·.1 == p.key) with
      | none => Summary.unknownOnly
      | some (_, rs) =>
        match rs.head?, rs.getLast? with
        | some r0, some rl =>
          if r0.start ≠ i then Summary.inconsistentOnly
          else if (rl.due.counted (rl.quality p.key)).isSome then Summary.unknownOnly
          else Summary.empty
        | _, _ => Summary.unknownOnly
    | .never => Summary.empty
    | .unknown => Summary.unknownOnly
    | .inconsistent => Summary.inconsistentOnly)).or
  (Summary.union (e.periodic.map fun kr =>
    if e.plans.any fun p => p.key == kr.1 && p.force != .never then Summary.empty
    else Summary.inconsistentOnly))

/-- The kinds of duty of an episode. -/
structure Kinds where
  action : Summary
  assessment : Summary
  plan : Summary
  review : Summary
  deriving DecidableEq, Repr

/-- The rows of each kind: immediate actions, assessments, plans, periods, and event reviews. -/
def Episode.rows (e : Episode) (now : UInt64) : List (List (UInt64 × Summary)) :=
  [e.occurrences.map fun o => (o.key, o.actionSummary now),
    e.occurrences.map fun o => (o.key, o.assessmentSummary now),
    e.plans.map fun p => (p.key, p.summary now),
    e.periodic.map fun kr => (kr.1, (Chain.initial.run kr.1 kr.2 now).seen),
    e.events.map fun r => (r.key, (r.finding now).summary)]

/-- The kinds of finding of an episode, none when the keys of a kind do not increase strictly.
The plan kind adds the plan rows' links, and the review kind adds the links of the event rows and
of the chains. -/
def Episode.summary (e : Episode) (now : UInt64) : Option Kinds :=
  match e.rows now with
  | [r0, r1, r2, r3, r4] =>
    match tally r0, tally r1, tally r2, tally r3, tally r4 with
    | some t0, some t1, some t2, some t3, some t4 =>
      some ⟨t0.seen, t1.seen, t2.seen.or e.planLinks,
        t3.seen.or (t4.seen.or ((e.eventLinks now).or e.chainLinks))⟩
    | _, _, _, _, _ => none
  | _ => none

end Demos.ATC.Wildlife
