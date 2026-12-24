module

@[expose] public section

/-! Record retention and production tests for one record of a certificated airport under 14 CFR
139.301 and 139.329(f), in the reviewed interpretation of the request.  The model concerns one
externally identified record at one time of evaluation.  It decides no deletion: the
interpretation sets minimum terms, and a lapsed minimum term grants no permission to discard a
record.

Section 139.301(b) assigns each record class a minimum term in consecutive calendar months.

| Class | Records | Term |
|---:|---|---|
| 1 | personnel training records and orientation materials under 139.303, 139.327, 139.402(d) | 24 |
| 2 | training of rescue, firefighting, and emergency medical personnel under 139.319 | 24 |
| 3 | fueling agent inspections | 12 |
| 4 | training of fueling personnel under 139.321 | 12 |
| 5 | self-inspections under 139.327 | 12 |
| 6 | training under 139.329 of persons with access to movement and safety areas | 24 |
| 7 | movement and safety area accidents or incidents, air carrier aircraft or ground vehicle | 12 |
| 8 | dissemination of airport condition information under 139.339 | 12 |
| 9 | safety risk management documentation under 139.402(b)(2) | see below |
| 10 | safety communications under 139.402(d) | 12 |

Class 9 is retained until both 36 consecutive calendar months after the completed hazard risk
analysis and, when mitigations are required, 12 consecutive calendar months after their
completion have elapsed.

Section 139.329(f)(1) independently requires a record of the description and date of the
training of each individual with access to movement and safety areas trained after June 9, 2004,
retained throughout the individual's access and for 24 consecutive months after the access ends.
Its clock is the access clock, separate from the class 6 clock.  Section 139.329(f)(2) requires a
record of the description and date of each accident or incident in those areas involving an air
carrier aircraft, a ground vehicle, or a pedestrian.  The 12 consecutive calendar months from
the event apply to an accident or incident after June 9, 2004.  For a covered record of an
earlier event the model checks the contents and infers no retroactive duty to create it.  A pedestrian alone brings an event under
139.329(f)(2) and not under class 7.  When a general and a specific provision both apply, both
findings appear.  Section 139.301(a) requires the certificate holder to furnish required records
upon a request of the Administrator, in the manner the Administrator authorizes.  The model sets no
deadline for furnishing, and a request does not change the retention requirement.

The host establishes the following facts, and the theorems take them as given.

* Coverage of the airport, the record's identity, its class, and the applicable duties,
  including additional records that the Administrator, Part 139, or the Airport Certification
  Manual require under 139.301(c) and any applicable exception.  `Row.inventory` states whether
  the rules that the class and facts select, together with `Inventory.other`, are every duty that
  applies to the record.
* The facts that select the rules: the parties of an accident or incident, whether the training or
  the event came after June 9, 2004, and whether the hazard risk analysis requires mitigations.
  These are known `Bool`s.  A host that cannot establish one reports the inventory as incomplete,
  and it may set the fact so that the rule applies with its clock and content unknown.
* Reference dates and interval semantics: for each clock, whether its interval has started and
  the number of complete intervals elapsed since its reference date, counted as the clock's rule
  defines its interval.  The model compares that count with the term and never computes dates.
* Whether the record is maintained in the manner authorized by the Administrator, whether it holds
  the description and date that 139.329(f) requires, and the state of any request to furnish.
* Contradictory evidence about the maintenance of the record, its content, a clock, or a request
  is reported as `inconsistent`, and missing evidence as `unknown`.  The model never resolves
  either, and it detects no contradiction between different fields.

The following choices of the model are assumptions that the request leaves open.

* A row has one class.  A record that belongs to several classes is submitted as one row per
  class.  Each row's inventory treats the class rules of the record's other rows as covered by
  those rows, and the record's minimum terms have ended only when every row reports them ended.
* The model has no input for exceptions.  An exception that removes every modeled duty of a
  record is applied by submitting no row.  An exception that removes only some of the rules that
  a row selects cannot be stated, and the host does not alter the class or the facts to state
  one.
* A term has ended when the count of complete intervals is at least the term.
* Within a rule, a contradictory clock decides the finding before a running clock, a running clock
  before an unknown one, and an unknown one before an ended one.  While a term runs, its finding is
  the evidence that the record is maintained: pending, failed, unknown, or inconsistent.  The
  evidence of maintenance is read only when some clock of the rule runs and none is
  contradictory.  A finding of unknown or inconsistent therefore comes from a clock or from the
  evidence of maintenance, and the disposition tells which only when one term rule applies.
* Retention is required when some applicable term runs on the evidence of one clock, whatever the
  evidence of maintenance or of the rule's other clock, or when a duty outside these rules
  requires it.  The disposition's unknown and inconsistent bits report only clocks: a term is
  undetermined when none of its clocks runs or is contradictory and one is unknown.  Unknown or
  contradictory evidence of maintenance appears only in the findings.
* The inventory states one of three values, so a host whose inventory is incomplete and that
  also knows of another duty requiring retention reports one of them; either withholds the
  positive disposition.
* A content finding of 139.329(f) is reported whenever its rule applies, also after its term has
  ended.  A finding under 139.301(a) is reported whenever a request exists, also for a record that
  no modeled rule requires to be maintained.
* Class 7 and 139.329(f)(2) read separate counts, since the host sets each reference date.
* The positive disposition ignores content, the request, and maintenance, and it holds when no
  term rule applies and the inventory is complete.  It grants no permission to discard. -/

namespace Demos.ATC.Retention

/-- The record classes of 139.301(b), in the order of the table.  `incident` is the type of every
movement and safety area accident or incident record, including one with a pedestrian alone that
falls only under 139.329(f)(2). -/
inductive Kind where
  | personnel
  | rescue
  | fuelInspection
  | fuelTraining
  | selfInspection
  | access
  | incident
  | condition
  | risk
  | communication
  deriving DecidableEq, Repr

/-- The term of each class under 139.301(b), in complete consecutive calendar months.  For class 9
it is the term after the completed hazard risk analysis. -/
def Kind.months : Kind → Nat
  | .personnel => 24
  | .rescue => 24
  | .fuelInspection => 12
  | .fuelTraining => 12
  | .selfInspection => 12
  | .access => 24
  | .incident => 12
  | .condition => 12
  | .risk => 36
  | .communication => 12

/-- Facts that decide which rules apply: the parties of an accident or incident, whether the
training or the event came after June 9, 2004, and whether a hazard risk analysis requires
mitigations. -/
structure Facts where
  aircraft : Bool
  vehicle : Bool
  pedestrian : Bool
  recent : Bool
  mitigations : Bool
  deriving DecidableEq, Repr

/-- The host's evidence about one judgment. -/
inductive Evidence where
  | unknown
  | yes
  | no
  | inconsistent
  deriving DecidableEq, Repr

/-- The host's evidence about one clock: unknown, running (the interval has not started, as while
access continues or mitigations are incomplete), elapsed with the number of complete intervals
since the reference date, or inconsistent. -/
inductive Clock where
  | unknown
  | running
  | elapsed (n : UInt64)
  | inconsistent
  deriving DecidableEq, Repr

/-- The state of a request of the Administrator under 139.301(a) to furnish the record: none, not
yet answered, furnished in the authorized manner, refused or furnished otherwise, unknown, or
inconsistent. -/
inductive Request where
  | absent
  | outstanding
  | furnished
  | refused
  | unknown
  | inconsistent
  deriving DecidableEq, Repr

/-- Whether the rules that the class and facts select, together with `other`, are every duty that
applies to the record: not known to be complete, complete, or complete with a duty outside these
rules, such as one under 139.301(c), that still requires retention. -/
inductive Inventory where
  | incomplete
  | complete
  | other
  deriving DecidableEq, Repr

/-- One record: its class, the facts of its rules, whether it is maintained in the authorized
manner, whether it holds the description and date of 139.329(f), the clock of its class (for
class 9 the hazard risk analysis), a second clock (the access clock of 139.329(f)(1), the event
clock of 139.329(f)(2), or the mitigation clock of class 9), the request to furnish, and the
inventory. -/
structure Row where
  kind : Kind
  facts : Facts
  held : Evidence
  content : Evidence
  primary : Clock
  secondary : Clock
  request : Request
  inventory : Inventory
  deriving DecidableEq, Repr

/-- The rules of a row: the term of its class under 139.301(b), the content and the term of
139.329(f)(1) and of 139.329(f)(2), and furnishing under 139.301(a). -/
inductive Rule where
  | general
  | trainingContent
  | trainingTerm
  | incidentContent
  | incidentTerm
  | furnish
  deriving DecidableEq, Repr

/-- Whether a rule applies to the record. -/
def Applies (r : Row) : Rule → Prop
  | .general => r.kind = .incident → r.facts.aircraft = true ∨ r.facts.vehicle = true
  | .trainingContent => r.kind = .access ∧ r.facts.recent = true
  | .trainingTerm => r.kind = .access ∧ r.facts.recent = true
  | .incidentContent => r.kind = .incident ∧
      (r.facts.aircraft = true ∨ r.facts.vehicle = true ∨ r.facts.pedestrian = true)
  | .incidentTerm => r.kind = .incident ∧ r.facts.recent = true ∧
      (r.facts.aircraft = true ∨ r.facts.vehicle = true ∨ r.facts.pedestrian = true)
  | .furnish => r.request ≠ .absent

instance (r : Row) (rule : Rule) : Decidable (Applies r rule) := by
  cases rule <;> dsimp only [Applies] <;> infer_instance

/-- The clocks that the term of a rule reads, each with its term in complete intervals.  The
class rule reads the clock of the class, and for class 9 with required mitigations also the
mitigation clock; 139.329(f)(1) reads the access clock and 139.329(f)(2) the event clock. -/
def clocks (r : Row) : Rule → List (Clock × Nat)
  | .general => (r.primary, r.kind.months) ::
      (if r.kind = .risk ∧ r.facts.mitigations = true then [(r.secondary, 12)] else [])
  | .trainingTerm => [(r.secondary, 24)]
  | .incidentTerm => [(r.secondary, 12)]
  | _ => []

/-- The clock's term still runs: its interval has not started, or fewer complete intervals than
the term have elapsed. -/
def Clock.Runs : Clock → Nat → Prop
  | .running, _ => True
  | .elapsed n, term => n.toNat < term
  | _, _ => False

/-- The clock's term has ended on known evidence. -/
def Clock.Ended : Clock → Nat → Prop
  | .elapsed n, term => term ≤ n.toNat
  | _, _ => False

instance (c : Clock) (term : Nat) : Decidable (c.Runs term) := by
  cases c <;> dsimp only [Clock.Runs] <;> infer_instance

instance (c : Clock) (term : Nat) : Decidable (c.Ended term) := by
  cases c <;> dsimp only [Clock.Ended] <;> infer_instance

/-- Some clock of the rule holds contradictory evidence. -/
def Contradicted (r : Row) (rule : Rule) : Prop := ∃ c ∈ clocks r rule, c.1 = .inconsistent

/-- Some clock of the rule shows that its term still runs. -/
def Running (r : Row) (rule : Rule) : Prop := ∃ c ∈ clocks r rule, c.1.Runs c.2

/-- Some clock of the rule is unknown. -/
def Unestablished (r : Row) (rule : Rule) : Prop := ∃ c ∈ clocks r rule, c.1 = .unknown

/-- Every clock of the rule shows that its term has ended. -/
def TermEnded (r : Row) (rule : Rule) : Prop := ∀ c ∈ clocks r rule, c.1.Ended c.2

instance (r : Row) (rule : Rule) : Decidable (Contradicted r rule) :=
  inferInstanceAs (Decidable (∃ c ∈ clocks r rule, c.1 = .inconsistent))

instance (r : Row) (rule : Rule) : Decidable (Running r rule) :=
  inferInstanceAs (Decidable (∃ c ∈ clocks r rule, c.1.Runs c.2))

instance (r : Row) (rule : Rule) : Decidable (Unestablished r rule) :=
  inferInstanceAs (Decidable (∃ c ∈ clocks r rule, c.1 = .unknown))

instance (r : Row) (rule : Rule) : Decidable (TermEnded r rule) :=
  inferInstanceAs (Decidable (∀ c ∈ clocks r rule, c.1.Ended c.2))

/-- The finding of one rule: not applicable, met, pending (a running term with the record
maintained, or a request not yet answered), elapsed (the minimum term has ended), failed, unknown,
or inconsistent. -/
inductive Finding where
  | notApplicable
  | met
  | pending
  | elapsed
  | failed
  | unknown
  | inconsistent
  deriving DecidableEq, Repr

/-- The finding of a running term from the evidence that the record is maintained. -/
def Evidence.retained : Evidence → Finding
  | .yes => .pending
  | .no => .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The finding of a content requirement from the evidence that the record holds the description
and date. -/
def Evidence.contains : Evidence → Finding
  | .yes => .met
  | .no => .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The finding of 139.301(a) from the state of the request. -/
def Request.finding : Request → Finding
  | .absent => .notApplicable
  | .outstanding => .pending
  | .furnished => .met
  | .refused => .failed
  | .unknown => .unknown
  | .inconsistent => .inconsistent

/-- The finding of a term: inconsistent when a clock holds contradictory evidence, the evidence
that the record is maintained when a clock's term still runs, unknown when a clock is unknown,
and elapsed otherwise, which is when every clock's term has ended. -/
def termFinding (r : Row) (rule : Rule) : Finding :=
  if Contradicted r rule then .inconsistent
  else if Running r rule then r.held.retained
  else if Unestablished r rule then .unknown
  else .elapsed

/-- The finding of each rule. -/
def finding (r : Row) (rule : Rule) : Finding :=
  if Applies r rule then
    match rule with
    | .general | .trainingTerm | .incidentTerm => termFinding r rule
    | .trainingContent | .incidentContent => r.content.contains
    | .furnish => r.request.finding
  else .notApplicable

/-- The rules with a term. -/
def termRules : List Rule := [.general, .trainingTerm, .incidentTerm]

/-- Some duty requires retention now: an applicable term runs on the evidence of one of its
clocks, or a duty outside these rules requires it. -/
def Retain (r : Row) : Prop :=
  (∃ rule ∈ termRules, Applies r rule ∧ Running r rule) ∨ r.inventory = .other

/-- Some applicable term is undetermined: none of its clocks is contradictory or known to run, and
one is unknown. -/
def Undetermined (r : Row) : Prop :=
  ∃ rule ∈ termRules,
    Applies r rule ∧ ¬ Contradicted r rule ∧ ¬ Running r rule ∧ Unestablished r rule

/-- Some applicable term reads a contradictory clock. -/
def Contradictory (r : Row) : Prop := ∃ rule ∈ termRules, Applies r rule ∧ Contradicted r rule

/-- The inventory of duties is not known to be complete. -/
def Incomplete (r : Row) : Prop := r.inventory = .incomplete

/-- The minimum terms of every listed duty have ended on known and consistent evidence, and the
inventory is complete.  This is the only positive disposition, and it is no permission to
discard the record. -/
def TermsEnded (r : Row) : Prop :=
  ¬ Retain r ∧ ¬ Undetermined r ∧ ¬ Contradictory r ∧ ¬ Incomplete r

instance (r : Row) : Decidable (Retain r) := by unfold Retain; infer_instance
instance (r : Row) : Decidable (Undetermined r) := by unfold Undetermined; infer_instance
instance (r : Row) : Decidable (Contradictory r) := by unfold Contradictory; infer_instance
instance (r : Row) : Decidable (Incomplete r) := by unfold Incomplete; infer_instance
instance (r : Row) : Decidable (TermsEnded r) := by unfold TermsEnded; infer_instance

/-- A row whose facts are those that its class defines, the parties only for an accident or
incident, the date after June 9, 2004 only for class 6 training or an accident or incident, and
required mitigations only for class 9, and whose content judgment and clocks are unknown where no
applicable rule reads them. -/
structure Row.Canonical (r : Row) : Prop where
  parties : r.facts.aircraft = true ∨ r.facts.vehicle = true ∨ r.facts.pedestrian = true →
    r.kind = .incident
  recent : r.facts.recent = true → r.kind = .access ∨ r.kind = .incident
  mitigations : r.facts.mitigations = true → r.kind = .risk
  content : ¬ Applies r .trainingContent → ¬ Applies r .incidentContent → r.content = .unknown
  primary : ¬ Applies r .general → r.primary = .unknown
  secondary : ¬ Applies r .trainingTerm → ¬ Applies r .incidentTerm →
    ¬ (r.kind = .risk ∧ r.facts.mitigations = true) → r.secondary = .unknown

end Demos.ATC.Retention
