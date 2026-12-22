module

public import Demos.ATC.ReopeningSpec

@[expose] public section

/-! This module specifies a typed model of the inputs of the educational checker for one
reopening: the opening of airport 1 and physical runway 1 of the sample vocabulary (action open,
word 1) at a proposed version.  A partial observation gives each field a known value or leaves it
unknown, except the reported version, which is always known.  A complete record gives each field
one legal value.

## Fields

The record's fields and their legal values are the issuer (tags 0 to 5 of FacilityPlan's
`authority`), the reported airport, physical runway, and action (tags 1 and 2 each), the reported
version (any word), the selector (tags 1 to 3), and the six bits of FacilityPlan's `selection` in
its argument order: delegation, affected, coordinated, competing, windFirst, and compliant.  The
record also holds one assessment, considered, not applicable, or omitted, for each factor
category of 10-1-6.  The categories are FacilityPlan's factor items in order: 1 wind including
gusts, 2 wind shear or microburst alerts and reports, 3 airport conditions, 4 local and adjacent
traffic flows, 5 weather, 6 restrictions and traffic initiatives, and 7 every other relevant
factor.  Every field is independent of the others, and `Record.safety` is a total function on the
seven categories, so a record has all seven by construction.

## Coverage

One factor call per category is a project choice.  `Record.evidence` gives every record exactly
seven factor calls, one per category in order, so evidence whose factor calls are empty or lack a
category is the evidence of no record.  Category 7 merges every other relevant factor into one
assessment and one call, where the obligation of `Demos.ATC.ReopeningSpec` asks for one call per
other relevant factor.  Under the partition of the host obligations, a category's call is met
exactly when every factor of the category meets FacilityPlan's `Factor`, so the merge loses no
factor that was known and not considered.

## Fitting

`Fits` compares a record with an observation field by field: a known field admits its value, an
unknown field admits every legal value, and the reported version must equal the observed one.
It reads no list of alternatives and no finding, so it is independent of the host's grouping and
of the decisions.  `Record.evidence` writes a record in the words of FacilityPlan's calls, with
one factor call per category, identity word 1, the category as item, and the known and
considered words (1 and 1 for considered, 0 and 0 for not applicable, 1 and 0 for omitted).
`Acceptable` restates `Positive` for a record in the typed vocabulary.

## Host obligations

The observation is faithful: the actual record fits it, so a known field holds the actual value.
This obligation is the hypothesis `fit` of `Demos.ATC.Reopening.Input.input_fused` and
`Demos.ATC.Reopening.Input.input_sound`.  The theorems on the code,
`Demos.ATC.Reopening.Input.input_code`, `Demos.ATC.Reopening.Input.input_code_typed`, and
`Demos.ATC.Reopening.Input.input_calls`, speak of every fitting record and need no actual record.

The actual record also describes every material fact, an obligation with no counterpart in Lean.
The issuer is the actor that issues the opening, the reported fields are those of the opening
report, and the selection's fields are those of the selection of the active runway.  The three
assessments partition the cases of a category: omitted when some known factor of the category
was not considered, considered when some factor of it is known and every known factor of it was
considered, and not applicable when no factor of it is known.  The Lean statements claim nothing
about how the editor obtains these facts, about external data, or about the execution of the
editor's code. -/

namespace Demos.ATC.Reopening.Input

/-- A field of a partial observation: a known value, or unknown. -/
inductive Observed (α : Type) where
  | known (value : α)
  | unknown
  deriving DecidableEq, Repr

/-- The values that an observed field admits: its known value, or every value when unknown. -/
def Observed.Admits {α : Type} : Observed α → α → Prop
  | .known x, y => y = x
  | .unknown, _ => True

/-- The issuer of the opening, tags 0 to 5: none named, the management of the airport, its
military operations office, air traffic control, an aircraft or pilot report, and another
party. -/
inductive Issuer where
  | none | management | military | control | aircraft | other
  deriving DecidableEq, Repr

def Issuer.word : Issuer → UInt64
  | .none => 0
  | .management => 1
  | .military => 2
  | .control => 3
  | .aircraft => 4
  | .other => 5

/-- A reported airport, runway, or action, tags 1 and 2.  For the action, 1 is open and 2 is
close. -/
inductive Tag where
  | one | two
  deriving DecidableEq, Repr

def Tag.word : Tag → UInt64
  | .one => 1
  | .two => 2

/-- The selector, tags 1 to 3: the tower supervisor or controller-in-charge, a delegated
position, and another person. -/
inductive Selector where
  | supervisor | delegated | other
  deriving DecidableEq, Repr

def Selector.word : Selector → UInt64
  | .supervisor => 1
  | .delegated => 2
  | .other => 3

/-- The assessment of one factor category. -/
inductive Assessment where
  | considered | notApplicable | omitted
  deriving DecidableEq, Repr

/-- The known word of the category's factor call. -/
def Assessment.knownWord : Assessment → UInt64
  | .considered => 1
  | .notApplicable => 0
  | .omitted => 1

/-- The considered word of the category's factor call. -/
def Assessment.consideredWord : Assessment → UInt64
  | .considered => 1
  | .notApplicable => 0
  | .omitted => 0

def boolWord : Bool → UInt64
  | true => 1
  | false => 0

/-- A complete record.  `safety i` is the assessment of category `i + 1`. -/
structure Record where
  issuer : Issuer
  airport : Tag
  runway : Tag
  action : Tag
  reported : UInt64
  selector : Selector
  delegation : Bool
  affected : Bool
  coordinated : Bool
  competing : Bool
  windFirst : Bool
  compliant : Bool
  safety : Fin 7 → Assessment

/-- A partial observation.  The reported version is always known. -/
structure Observation where
  issuer : Observed Issuer
  airport : Observed Tag
  runway : Observed Tag
  action : Observed Tag
  reported : UInt64
  selector : Observed Selector
  delegation : Observed Bool
  affected : Observed Bool
  coordinated : Observed Bool
  competing : Observed Bool
  windFirst : Observed Bool
  compliant : Observed Bool
  safety : Fin 7 → Observed Assessment

/-- The record fits the observation: every field admits the record's value, and the reported
versions are equal. -/
def Fits (o : Observation) (r : Record) : Prop :=
  o.issuer.Admits r.issuer ∧ o.airport.Admits r.airport ∧ o.runway.Admits r.runway ∧
    o.action.Admits r.action ∧ r.reported = o.reported ∧ o.selector.Admits r.selector ∧
    o.delegation.Admits r.delegation ∧ o.affected.Admits r.affected ∧
    o.coordinated.Admits r.coordinated ∧ o.competing.Admits r.competing ∧
    o.windFirst.Admits r.windFirst ∧ o.compliant.Admits r.compliant ∧
    ∀ i, (o.safety i).Admits (r.safety i)

/-- The record in the words of FacilityPlan's calls: one factor call per category, with identity
word 1 and the category as item. -/
def Record.evidence (r : Record) : Evidence where
  actor := r.issuer.word
  airport := r.airport.word
  runway := r.runway.word
  number := r.reported
  action := r.action.word
  selector := r.selector.word
  delegation := boolWord r.delegation
  affected := boolWord r.affected
  coordinated := boolWord r.coordinated
  competing := boolWord r.competing
  windFirst := boolWord r.windFirst
  compliant := boolWord r.compliant
  factors := (List.finRange 7).map fun i =>
    (1, UInt64.ofNat (i.val + 1), (r.safety i).knownWord, (r.safety i).consideredWord)

/-- The evidence of the records that fit the observation. -/
def Fitting (o : Observation) (e : Evidence) : Prop := ∃ r, Fits o r ∧ r.evidence = e

/-- The opening of airport 1 and runway 1 at `version` in the typed vocabulary: an authorized
issuer, the exact report, the selection's four findings, and no omitted category. -/
def Acceptable (version : UInt64) (r : Record) : Prop :=
  (r.issuer = .management ∨ r.issuer = .military) ∧ r.airport = .one ∧ r.runway = .one ∧
    r.action = .one ∧ r.reported = version ∧
    (r.selector = .supervisor ∨ (r.selector = .delegated ∧ r.delegation = true)) ∧
    (r.affected = true → r.coordinated = true) ∧ (r.competing = true → r.windFirst = true) ∧
    r.compliant = true ∧ ∀ i, r.safety i ≠ .omitted

end Demos.ATC.Reopening.Input
