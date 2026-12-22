module

@[expose] public section

/-! Selected duties of a certificate holder under 14 CFR 139.321, in the reviewed interpretation
of the request, for a present-day operation after the 2004 transition.  The model is a generic
compliance checker: it reports findings about the holder's airport program from evidence that
the caller supplies, and it issues no clearance and designs no procedure.  The retention of
records under 139.301, including its class of fueling agent inspection records, stays with the
retention model.  This model checks the retention that 139.321(d) and (f) themselves require.
Training of 139.303 stays outside.

The duties, each with the rows that check it:

* (a), `Program`: where the holder handles regulated air cargo, protective procedures established
  and maintained, designated personnel, assurance from the shipper including any required handling,
  and special storage areas.
* (b), `Program`: where fuel other than cargo is handled, standards authorized by the Administrator
  that cover facilities, procedures, and training and address bonding, public protection, access to
  storage, fire safety in fuel farms and storage areas, fire safety in mobile fuelers, pits, and
  cabinets, training under (e), and the local fire code.
* (c), `Program`: the holder's compliance when it acts as a fueling agent, the requirement imposed
  on other agents, and reasonable surveillance of all fueling activities.
* (d), `Interval` and `Record`: an inspection of each tenant agent's physical facilities in every
  3 consecutive months, each record kept 12 consecutive calendar months.
* (e)(1), `Supervisor` and `Interval`: at least one supervisor of each agent who has completed the
  authorized course; each designated supervisor trained before initial duty, or enrolled when duties
  began and completing within 90 days; recurrent instruction every 24 consecutive calendar months.
* (e)(2), `Interval`: initial on-the-job training and recurrent instruction every 24 consecutive
  calendar months, from a supervisor qualified under (e)(1), for each other employee who fuels
  aircraft, accepts shipments, or otherwise handles fuel.
* (f), `Interval` and `Record`: written confirmation from each tenant agent, once in each 12
  consecutive calendar months, that the training of (e) was accomplished, each confirmation kept 12
  consecutive calendar months.
* (g), `Incident`: on learning of a tenant's noncompliance, the holder requires immediate
  corrective action unless the Administrator authorizes otherwise.  Discovery of a violation
  that cannot be corrected within a reasonable time requires immediate notice to the Regional
  Airports Division Manager.

The advisory methods of (h) add no step and have no input.

Times are words on one scale that the caller chooses.  The caller computes every deadline from
its calendar: the last time of the 3 consecutive months, the 12 or 24 consecutive calendar
months, the 90 days, an initial training, or an immediate action that the duty allows.  The model
compares times and never adds to one, so it never equates 90 days with 3 months and no word
wraps.  A deadline is inclusive: an action at the deadline is in time.

The host establishes the following facts, and the theorems take them as given.

* The program facts: whether the holder handles regulated air cargo, whether fuel other than
  cargo is stored, dispensed, or handled on the airport, whether the holder acts as a fueling
  agent, and whether other fueling agents operate; and the evidence of each program item.
* For each recurring duty and actor, every interval in order from the start of the duty through
  the interval open at the time of evaluation: its start (the start of the duty or the time of
  the action that closed the previous interval), its deadline, and the evidence of the action
  that closes it; and for employee training, whether the trainer was a supervisor qualified under
  (e)(1) at the time of the training, which the caller decides.  One chain holds the intervals of
  one duty of one actor.  An employee's initial training and recurrent instruction form one chain,
  and a supervisor's recurrent instruction starts at the completion of the course.  At each time
  of evaluation the host replays the chain from its initial state with that time: the state that
  one call returns is valid only for the next call with the same time.  A chain whose last
  interval is closed reports the worst finding of its intervals, which is complete only when the
  duty has ended.
* For each inspection of (d) and each confirmation of (f), its record, with the last time it must
  be kept and the evidence of its holding.  A record that was never made is reported as disposed of
  at the time of the action.
* For each designated supervisor of an agent, every one of them, the last time at which training
  counts as before initial duty, the last time within 90 days of starting duties, whether the
  supervisor was enrolled in the authorized course when duties began, and the evidence of
  completion.  The agent's completion finding is a snapshot at the time of evaluation, replayed
  over all the agent's designated supervisors with that time.  It does not record an earlier
  period in which no supervisor had completed the course.
* For each incident of noncompliance that the holder learned of, whether another authorization
  of the Administrator covers the corrective requirement, the applicable deadlines, whether the
  noncompliance can be corrected within a reasonable time, and the evidence of each action.
* The time of evaluation, at or after every action time.  Missing evidence is `unknown`,
  contradictory evidence is `inconsistent`, and the model resolves neither.  Three findings do
  not depend on such evidence.  A course outstanding or completed after its 90 days fails
  whatever the enrollment, and an employee's training after its deadline fails whatever the
  trainer evidence.  A notice given in time is met when the correctability is unknown or
  contradictory: no resolution gives a failure, although a noncompliance that can be corrected
  would make the notice not applicable.  The assumptions below state the one finding that the
  model reports unknown or inconsistent although every resolution gives enrolled only.

The following choices are assumptions that the request leaves open.

* A deadline is the last time at which an action is in time.  Training at or before `start` counts
  as before initial duty.
* An interval starts at the action that closed the previous one, also a late action, and the
  chain reports its worst finding, ranked failed, inconsistent, unknown, pending, met.  An
  employee's training by a trainer who was not qualified does not close its interval, and the
  trainer finding is reported beside the interval's finding without entering the chain.
* An agent's completion finding is enrolled only when no designated supervisor has completed the
  course and one is enrolled and within 90 days of starting duties.  The model then reports that
  the completion requirement is unmet on the evidence and that a supervisor is enrolled, and it
  does not decide whether the enrollment excuses the requirement.  A supervisor whose course is
  outstanding contributes failed before duties begin, after the 90 days, or when not enrolled.
  Missing or contradictory evidence of a supervisor's completion outranks enrollment, since that
  supervisor may have completed the course.  Missing or contradictory evidence of the enrollment
  of a supervisor whose course is outstanding also outranks enrollment, so that the agent's
  finding is then unknown or inconsistent even when another supervisor is enrolled only, which
  every resolution would report as enrolled only.
* A record disposed of at its last day fails, and a record held after it is met.
* A program with no applicable item has every applicable item met.
* The authorization exception in the first sentence of (g) applies to the corrective requirement.
  The second sentence states a separate duty to notify.  The caller establishes the deadlines.
* A supervisor who completes within 90 days without enrollment at the start of duties fails the
  initial provision.  Completion still counts in the separate snapshot.  The caller supplies
  enrollment and completion independently and establishes trainer qualification at each session
  from the supervisor's training and recurrence history. -/

namespace Demos.ATC.Fuel

/-- The host's evidence about one judgment. -/
inductive Evidence where
  | unknown
  | yes
  | no
  | inconsistent
  deriving DecidableEq, Repr

/-- The evidence of a required action: unknown, outstanding (not yet taken), taken at a time, or
inconsistent. -/
inductive Act where
  | unknown
  | outstanding
  | done (t : UInt64)
  | inconsistent
  deriving DecidableEq, Repr

/-- A finding: not applicable, met, pending (a future obligation whose deadline has not passed),
enrolled only (no supervisor has completed the course and one is enrolled within 90 days), failed,
unknown, or inconsistent. -/
inductive Finding where
  | notApplicable
  | met
  | pending
  | enrolledOnly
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

/-! Deadlines. -/

/-- An action required by an inclusive deadline. -/
structure Due where
  deadline : UInt64
  act : Act
  deriving DecidableEq, Repr

/-- The action was taken by its deadline. -/
def Due.Met (d : Due) : Prop := ∃ t, d.act = .done t ∧ t ≤ d.deadline

/-- The action was taken after its deadline, or is outstanding after it. -/
def Due.Late (d : Due) (now : UInt64) : Prop :=
  (∃ t, d.act = .done t ∧ d.deadline < t) ∨ (d.act = .outstanding ∧ d.deadline < now)

/-- The action is outstanding and its deadline has not passed. -/
def Due.Open (d : Due) (now : UInt64) : Prop := d.act = .outstanding ∧ now ≤ d.deadline

/-- The finding of an action with a deadline at the time `now`. -/
def Due.finding (d : Due) (now : UInt64) : Finding :=
  match d.act with
  | .done t => if t ≤ d.deadline then .met else .failed
  | .outstanding => if now ≤ d.deadline then .pending else .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-! The program of (a), (b), and (c). -/

/-- The facts that select the program items. -/
structure Facts where
  cargo : Bool
  fuel : Bool
  holderAgent : Bool
  otherAgents : Bool
  deriving DecidableEq, Repr

/-- The items of (a). -/
structure Cargo where
  procedures : Evidence
  personnel : Evidence
  assurance : Evidence
  storage : Evidence
  deriving DecidableEq, Repr

/-- The items of (b). -/
structure Standards where
  authorized : Evidence
  facilities : Evidence
  procedures : Evidence
  training : Evidence
  bonding : Evidence
  publicProtection : Evidence
  storageAccess : Evidence
  farms : Evidence
  mobile : Evidence
  fuelerTraining : Evidence
  fireCode : Evidence
  deriving DecidableEq, Repr

/-- The items of (c). -/
structure Agents where
  holder : Evidence
  others : Evidence
  surveillance : Evidence
  deriving DecidableEq, Repr

/-- The program of a holder. -/
structure Program where
  facts : Facts
  cargo : Cargo
  standards : Standards
  agents : Agents
  deriving DecidableEq, Repr

/-- The program items, in the order of the findings word. -/
inductive Item where
  | cargoProcedures
  | cargoPersonnel
  | shipperAssurance
  | cargoStorage
  | standardsAuthorized
  | coversFacilities
  | coversProcedures
  | coversTraining
  | bonding
  | publicProtection
  | storageAccess
  | farmFireSafety
  | mobileFireSafety
  | fuelerTraining
  | fireCode
  | holderCompliance
  | agentRequirement
  | surveillance
  deriving DecidableEq, Repr

def items : List Item :=
  [.cargoProcedures, .cargoPersonnel, .shipperAssurance, .cargoStorage, .standardsAuthorized,
    .coversFacilities, .coversProcedures, .coversTraining, .bonding, .publicProtection,
    .storageAccess, .farmFireSafety, .mobileFireSafety, .fuelerTraining, .fireCode,
    .holderCompliance, .agentRequirement, .surveillance]

/-- The evidence of an item. -/
def Program.evidence (p : Program) : Item → Evidence
  | .cargoProcedures => p.cargo.procedures
  | .cargoPersonnel => p.cargo.personnel
  | .shipperAssurance => p.cargo.assurance
  | .cargoStorage => p.cargo.storage
  | .standardsAuthorized => p.standards.authorized
  | .coversFacilities => p.standards.facilities
  | .coversProcedures => p.standards.procedures
  | .coversTraining => p.standards.training
  | .bonding => p.standards.bonding
  | .publicProtection => p.standards.publicProtection
  | .storageAccess => p.standards.storageAccess
  | .farmFireSafety => p.standards.farms
  | .mobileFireSafety => p.standards.mobile
  | .fuelerTraining => p.standards.fuelerTraining
  | .fireCode => p.standards.fireCode
  | .holderCompliance => p.agents.holder
  | .agentRequirement => p.agents.others
  | .surveillance => p.agents.surveillance

/-- Whether an item applies: the items of (a) where the holder handles regulated air cargo, those
of (b) and the surveillance of (c) where fuel is handled, the holder's compliance where it also
acts as a fueling agent, and the requirement on other agents where they also operate. -/
def Item.Applies (f : Facts) : Item → Prop
  | .cargoProcedures | .cargoPersonnel | .shipperAssurance | .cargoStorage => f.cargo = true
  | .holderCompliance => f.fuel = true ∧ f.holderAgent = true
  | .agentRequirement => f.fuel = true ∧ f.otherAgents = true
  | _ => f.fuel = true

instance (f : Facts) (i : Item) : Decidable (i.Applies f) := by
  cases i <;> dsimp only [Item.Applies] <;> infer_instance

/-- The finding of a program item. -/
def Program.finding (p : Program) (i : Item) : Finding :=
  if i.Applies p.facts then (p.evidence i).finding else .notApplicable

/-- Some item failed. -/
def Program.Failed (p : Program) : Prop := ∃ i ∈ items, p.finding i = .failed

/-- Some item is unknown. -/
def Program.Unknown (p : Program) : Prop := ∃ i ∈ items, p.finding i = .unknown

/-- Some item is inconsistent. -/
def Program.Inconsistent (p : Program) : Prop := ∃ i ∈ items, p.finding i = .inconsistent

/-- Every applicable item is met. -/
def Program.AllMet (p : Program) : Prop := ∀ i ∈ items, i.Applies p.facts → p.finding i = .met

instance (p : Program) : Decidable p.Failed := by unfold Program.Failed; infer_instance
instance (p : Program) : Decidable p.Unknown := by unfold Program.Unknown; infer_instance
instance (p : Program) : Decidable p.Inconsistent := by
  unfold Program.Inconsistent; infer_instance
instance (p : Program) : Decidable p.AllMet := by unfold Program.AllMet; infer_instance

/-- A program whose agent facts imply fuel handling and whose inapplicable items are unknown. -/
structure Program.Canonical (p : Program) : Prop where
  holderAgent : p.facts.holderAgent = true → p.facts.fuel = true
  otherAgents : p.facts.otherAgents = true → p.facts.fuel = true
  unused : ∀ i ∈ items, ¬ i.Applies p.facts → p.evidence i = .unknown

/-! Recurring intervals of (d), (e), and (f). -/

/-- The recurring duties. -/
inductive Duty where
  | inspection
  | confirmation
  | supervisorRecurrent
  | employeeInitial
  | employeeRecurrent
  deriving DecidableEq, Repr

/-- The duty is training of an employee under (e)(2). -/
def Duty.Training : Duty → Prop
  | .employeeInitial | .employeeRecurrent => True
  | _ => False

instance (d : Duty) : Decidable d.Training := by
  cases d <;> dsimp only [Duty.Training] <;> infer_instance

/-- One interval of a recurring duty: its start, its deadline, the evidence of the action that
closes it, and, for employee training, the evidence that the trainer was a supervisor qualified
under (e)(1). -/
structure Interval where
  duty : Duty
  start : UInt64
  deadline : UInt64
  act : Act
  trainer : Evidence
  deriving DecidableEq, Repr

/-- The state of a recurring duty before an interval: the time at which the interval must start
when it is known, and the worst finding so far, `none` before any interval. -/
structure Chain where
  expect : Option UInt64
  worst : Option Finding
  deriving DecidableEq, Repr

/-- The rank of a finding in a chain: a failure outranks contradictory evidence, which outranks
unknown evidence, which outranks a pending interval, which outranks a met one. -/
def Finding.rank : Finding → Nat
  | .failed => 5
  | .inconsistent => 4
  | .unknown => 3
  | .pending => 2
  | .met => 1
  | _ => 0

/-- The worse of two findings. -/
def Finding.worse (a b : Finding) : Finding := if a.rank < b.rank then b else a

/-- The worse of a chain's finding and a new one. -/
def worsen : Option Finding → Finding → Option Finding
  | none, b => some b
  | some a, b => some (a.worse b)

/-- The interval does not start where the chain expects. -/
def Interval.Broken (i : Interval) (c : Chain) : Prop :=
  match c.expect with
  | none => False
  | some e => i.start ≠ e

instance (i : Interval) (c : Chain) : Decidable (i.Broken c) := by
  unfold Interval.Broken
  split <;> infer_instance

/-- The action that counts for the interval: for an employee's training, a training given by a
trainer who was not qualified counts as outstanding, and unknown or contradictory evidence of the
trainer makes the action unknown or inconsistent.  For every other duty, the action itself. -/
def Interval.effective (i : Interval) : Act :=
  match i.act with
  | .done t =>
    if i.duty.Training then
      match i.trainer with
      | .yes => .done t
      | .no => .outstanding
      | .unknown => .unknown
      | .inconsistent => .inconsistent
    else .done t
  | a => a

/-- An employee's training given after its deadline, which fails the interval whoever gave it. -/
def Interval.lateTraining (i : Interval) : Bool :=
  match i.act with
  | .done t => decide i.duty.Training && decide (i.deadline < t)
  | _ => false

/-- The finding of an interval's closing action: inconsistent when the interval breaks the
chain, failed for an employee's training after its deadline whatever the trainer evidence, and
otherwise the finding of the action that counts, with its deadline. -/
def Interval.finding (i : Interval) (c : Chain) (now : UInt64) : Finding :=
  if i.Broken c then .inconsistent
  else if i.lateTraining then .failed
  else (⟨i.deadline, i.effective⟩ : Due).finding now

/-- The trainer of an employee's training was qualified, when the training was given. -/
def Interval.trainerFinding (i : Interval) : Finding :=
  match i.act with
  | .done _ => if i.duty.Training then i.trainer.finding else .notApplicable
  | _ => .notApplicable

/-- The time of an action that was taken. -/
def Act.taken : Act → Option UInt64
  | .done t => some t
  | _ => none

/-- The chain after an interval: the next interval starts at the time of the action that counts,
when it was taken, and the worst finding includes the interval's. -/
def Chain.step (c : Chain) (i : Interval) (now : UInt64) : Chain :=
  ⟨i.effective.taken, worsen c.worst (i.finding c now)⟩

/-- The chain after a list of intervals. -/
def Chain.run (c : Chain) (is : List Interval) (now : UInt64) : Chain :=
  is.foldl (fun c i => c.step i now) c

/-- An interval that states only what its duty reads: its deadline at or after its start, its
action at or after its start and by `now`, and the trainer's evidence only for employee training
that was given. -/
structure Interval.Canonical (i : Interval) (now : UInt64) : Prop where
  deadline : i.start ≤ i.deadline
  act : ∀ t, i.act = .done t → i.start ≤ t ∧ t ≤ now
  trainer : (¬ i.duty.Training ∨ ∀ t, i.act ≠ .done t) → i.trainer = .unknown

/-! Records of (d) and (f). -/

/-- The records: an inspection record of (d) or a written confirmation of (f). -/
inductive Kept where
  | inspection
  | confirmation
  deriving DecidableEq, Repr

/-- The evidence of a record's holding: unknown, held now, disposed of at a time, or
inconsistent. -/
inductive Holding where
  | unknown
  | held
  | disposed (t : UInt64)
  | inconsistent
  deriving DecidableEq, Repr

/-- A record with the last time it must be kept. -/
structure Record where
  kind : Kept
  keep : UInt64
  holding : Holding
  deriving DecidableEq, Repr

/-- The finding of a record at the time `now`: pending while it must be kept and is held, met once
its term has passed with the record held or disposed of after the term, and failed when it was
disposed of within the term. -/
def Record.finding (r : Record) (now : UInt64) : Finding :=
  match r.holding with
  | .held => if now ≤ r.keep then .pending else .met
  | .disposed t => if t ≤ r.keep then .failed else .met
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- A record disposed of by `now`. -/
def Record.Canonical (r : Record) (now : UInt64) : Prop := ∀ t, r.holding = .disposed t → t ≤ now

/-! Supervisors of (e)(1). -/

/-- A designated supervisor: the last time at which training counts as before initial duty, the
last time within 90 days of starting duties, whether the supervisor was enrolled in the
authorized course when duties began, and the evidence of completing the course. -/
structure Supervisor where
  start : UInt64
  ninety : UInt64
  enrolled : Evidence
  act : Act
  deriving DecidableEq, Repr

/-- The finding of a condition that holds through enrollment: the evidence of enrollment when the
other condition holds, and failed when it does not. -/
def Evidence.enrolled (e : Evidence) (within : Bool) (ok : Finding) : Finding :=
  match e with
  | .yes => if within then ok else .failed
  | .no => .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The provision of (e)(1) for one supervisor: met when trained before initial duty, or enrolled
when duties began and completing within 90 days; pending before duties begin or while enrolled
within 90 days; failed when the 90 days passed without completion, or when duties began without
training or enrollment.  The enrollment is read only between the start of duties and the end of
the 90 days, so that unknown enrollment never hides a deadline that has passed. -/
def Supervisor.provision (s : Supervisor) (now : UInt64) : Finding :=
  match s.act with
  | .done t =>
    if t ≤ s.start then .met else if s.ninety < t then .failed else s.enrolled.enrolled true .met
  | .outstanding =>
    if now ≤ s.start then .pending else if s.ninety < now then .failed
    else s.enrolled.enrolled true .pending
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- What one supervisor contributes to the requirement that at least one supervisor has completed
the course: met when completed, enrolled only when enrolled after starting duties and within 90
days, failed when not completed otherwise. -/
def Supervisor.completion (s : Supervisor) (now : UInt64) : Finding :=
  match s.act with
  | .done _ => .met
  | .outstanding =>
    if s.start < now ∧ now ≤ s.ninety then s.enrolled.enrolled true .enrolledOnly else .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The rank of an agent's completion finding: a completed supervisor settles the requirement,
then contradictory, unknown, and enrolled-only evidence, then failure. -/
def Finding.standing : Finding → Nat
  | .met => 4
  | .inconsistent => 3
  | .unknown => 2
  | .enrolledOnly => 1
  | _ => 0

/-- The better of two completion findings. -/
def Finding.better (a b : Finding) : Finding := if a.standing < b.standing then b else a

/-- The completion finding of an agent's designated supervisors, starting from `failed` when no
supervisor is listed. -/
def completion (ss : List Supervisor) (now : UInt64) : Finding :=
  ss.foldl (fun a s => a.better (s.completion now)) .failed

/-- Deadline and action times for a supervisor at evaluation. -/
structure Supervisor.Canonical (s : Supervisor) (now : UInt64) : Prop where
  ninety : s.start ≤ s.ninety
  act : ∀ t, s.act = .done t → t ≤ now

/-! Incidents of (g). -/

/-- An incident of noncompliance that the holder learned of: whether another authorization of the
Administrator covers the corrective requirement, the action required from the tenant, whether the
noncompliance can be corrected within a reasonable time, and the notice to the Regional Airports
Division Manager. -/
structure Incident where
  excepted : Bool
  corrective : Due
  correctable : Evidence
  notice : Due
  deriving DecidableEq, Repr

/-- The finding of the requirement of corrective action. -/
def Incident.correctiveFinding (g : Incident) (now : UInt64) : Finding :=
  if g.excepted then .notApplicable else g.corrective.finding now

/-- The finding of the notice: not applicable when the noncompliance can be corrected within a
reasonable time, the finding of the notice when it cannot, and, when that is unknown or
inconsistent, met if the notice was given in time and the evidence of correctability otherwise. -/
def Incident.noticeFinding (g : Incident) (now : UInt64) : Finding :=
  match g.correctable with
    | .yes => .notApplicable
    | .no => g.notice.finding now
    | .unknown => if g.notice.finding now = .met then .met else .unknown
    | .inconsistent => if g.notice.finding now = .met then .met else .inconsistent

/-- An incident whose actions are by `now`, and which states nothing that no applicable duty
reads. -/
structure Incident.Canonical (g : Incident) (now : UInt64) : Prop where
  corrective : ∀ t, g.corrective.act = .done t → t ≤ now
  notice : ∀ t, g.notice.act = .done t → t ≤ now
  excepted : g.excepted = true → g.corrective = ⟨0, .unknown⟩
  correctable : g.correctable = .yes → g.notice = ⟨0, .unknown⟩

end Demos.ATC.Fuel
