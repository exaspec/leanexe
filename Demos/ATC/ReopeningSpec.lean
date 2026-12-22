module

public import Demos.ATC.ConditionsSpec
public import Demos.ATC.FacilityPlanSpec

@[expose] public section

/-! This module specifies the decisions on the status changes of one physical runway, from the
empty history through closures and reopenings.  It rests on FAA Order JO 7210.3EE Change 3 (July
9, 2026), paragraphs 10-1-6 and 10-1-8, and on history rules that are project choices.  It also
states what the host passes to the Conditions monitor and how it forms the seven finding words of
a reopening from FacilityPlan's calls.

## Sources

Under 10-1-8 only the management of the airport or its military operations office opens or
closes a runway.  Under 10-1-6 the tower supervisor or controller-in-charge, or a position to
which that person delegated the selection, selects the active runway, after coordination with
each affected facility and with the preference that the paragraph states.
`Demos.ATC.FacilityPlanSpec` states these findings, and `Positive` collects the results that a
reopening needs.

## History rules

These rules are project choices, not quotations from FAA orders.  One history serves one airport and
physical runway in either direction.  A proposal is an observed status change of that runway with a
kind, a version, and seven findings, and an entry of an annotated history pairs a proposal with its
decision, forward or withhold.  The runway is `Closed` after a closing report with no forwarded
reopening after it.  A closing report is a trusted status report and is always forwarded.  A late
closing report, whose version does not exceed the current version, closes the runway as well and
makes the Conditions monitor's condition disordered.  Another nonactive configuration, an unsafe or
unknown status, is forwarded and ends no closure.  An ordinary active plan, a direction alone, is
forwarded exactly when the runway is not closed.  A reopening for active use is forwarded exactly
when the runway is closed, its version is `Later` (above zero and above every forwarded version),
and every finding is met.  A withheld proposal leaves the closure, the versions, and the Conditions
history unchanged, so it starts no recovery and permits no movement.  The current version
(`Current`) is the greatest forwarded version, and 0 before any.

## Words

`Answer` states the reply of one call on its raw words.  A finding word is 1 met, 2 failed, 3
pending, 4 unknown, or 5 inconsistent, and the call validates all seven also where its kind reads
none.  Code 0 answers a malformed call, code 1 forwards the change, and code 2 withholds it.  The
closure word and the version word of the reply are the state words for the next call.

## Conditions

The host calls the Conditions monitor with a change of the runway's condition at the proposal's
version for each forwarded proposal and for no other, so the changes of that condition in the
Conditions history are the forwarded versions in order (`Carries`).  Recoveries and every other
event of the Conditions history leave the two state words unchanged.  After a forwarded
reopening the Conditions monitor requires an observed recovery of the new version and a new
report for it, as `Demos.ATC.ConditionsSpec` defines.

## Evidence

The seven findings are the issuing authority, the report's match with the opening (the same
airport and runway, the proposal's version as the change number, and the action open), the four
findings of the selection, and the consideration of every supplied factor.  For complete
evidence each is a FacilityPlan result, and `Positive` requires all of them.  The host supplies
one factor call for each item of 10-1-6 and for each other relevant factor, since
`FactorsResult` reads only the supplied calls.  A malformed word of complete evidence makes its
FacilityPlan call return 0, and the reopening call is then malformed.

For partial evidence the host first checks each observed word against its range, and for a
malformed word it passes the code 0 that FacilityPlan returns for every finding of that call,
which makes the reopening call malformed.  Otherwise it forms the set of interpretations: the
complete evidence, with every word in range, that fits the observations.  The observations are
true of the actual evidence, so the set holds it, and the host fuses each finding over the set
(`FusedFindings`).  When no complete evidence fits the observations, the host sends 5
(inconsistent) for every finding, which withholds a reopening.

The Lean statements require only that the set hold the actual evidence, and none requires the set
to be exactly the evidence that fits the observations.  A host whose set also holds evidence that
does not fit forwards no reopening that the exact set would withhold
(`Demos.ATC.Reopening.fused_mono`).  Such a host may withhold a reopening that the exact set would
forward, so the guarantee of forwarding when every fitting interpretation is positive rests on the
host's construction of the set.

## Host assumptions

The host is responsible for the provenance of each report, the completeness of its observations,
the identification of the same physical runway across reports for either direction, and the time
and attribution of each finding.  It calls this monitor once for each observed status change in
observation order and passes back the two state words of each reply.  It keeps the closure word
in the runway record and the version in the Conditions monitor. -/

namespace Demos.ATC.Reopening

/-- A finding, words 1 to 5. -/
inductive Finding where
  | met | failed | pending | unknown | inconsistent
  deriving DecidableEq, Repr

/-- The kind of a proposed status change, words 1 to 4: a closing report, another nonactive
configuration (unsafe or unknown), an active direction alone, and a reopening for active use. -/
inductive Kind where
  | closing | nonactive | active | reopening
  deriving DecidableEq, Repr

/-- The seven findings of a proposal, in host order. -/
structure Findings (α : Type) where
  authority : α
  matching : α
  selector : α
  coordination : α
  wind : α
  procedures : α
  factors : α
  deriving DecidableEq, Repr

/-- Every finding is met. -/
def Findings.Endorsed (f : Findings Finding) : Prop :=
  f.authority = .met ∧ f.matching = .met ∧ f.selector = .met ∧ f.coordination = .met ∧
    f.wind = .met ∧ f.procedures = .met ∧ f.factors = .met

structure Proposal where
  kind : Kind
  version : UInt64
  findings : Findings Finding
  deriving DecidableEq, Repr

inductive Decision where
  | forward | withhold
  deriving DecidableEq, Repr

/-- A proposal and the decision on it. -/
abbrev Entry := Proposal × Decision

/-- A forwarded reopening. -/
def Reopened (e : Entry) : Prop := e.1.kind = .reopening ∧ e.2 = .forward

/-- A closing report with no forwarded reopening after it. -/
def Closed (h : List Entry) : Prop :=
  ∃ before e after, h = before ++ e :: after ∧ e.1.kind = .closing ∧ ∀ x ∈ after, ¬ Reopened x

/-- Greater than zero and than every forwarded version. -/
def Later (h : List Entry) (v : UInt64) : Prop :=
  0 < v ∧ ∀ e ∈ h, e.2 = .forward → e.1.version < v

/-- The decision on a proposal after the history `h`. -/
def Legal (h : List Entry) (p : Proposal) (d : Decision) : Prop :=
  match p.kind with
  | .closing => d = .forward
  | .nonactive => d = .forward
  | .active => (d = .forward ↔ ¬ Closed h)
  | .reopening => (d = .forward ↔ Closed h ∧ Later h p.version ∧ p.findings.Endorsed)

/-- Every decision is legal after the entries before it. -/
def Annotated (h : List Entry) : Prop :=
  ∀ before e after, h = before ++ e :: after → Legal before e.1 e.2

/-- `v` is the greatest forwarded version, or 0 when none was forwarded. -/
def Current (h : List Entry) (v : UInt64) : Prop :=
  (∀ e ∈ h, e.2 = .forward → e.1.version ≤ v) ∧
    (v = 0 ∨ ∃ e ∈ h, e.2 = .forward ∧ e.1.version = v)

/-! Words. -/

def Finding.word : Finding → UInt64
  | .met => 1
  | .failed => 2
  | .pending => 3
  | .unknown => 4
  | .inconsistent => 5

def Kind.word : Kind → UInt64
  | .closing => 1
  | .nonactive => 2
  | .active => 3
  | .reopening => 4

def Decision.word : Decision → UInt64
  | .forward => 1
  | .withhold => 2

/-- The nine words of a proposal in host order: kind, version, and the seven findings. -/
def Proposal.words (p : Proposal) : List UInt64 :=
  [p.kind.word, p.version, p.findings.authority.word, p.findings.matching.word,
    p.findings.selector.word, p.findings.coordination.word, p.findings.wind.word,
    p.findings.procedures.word, p.findings.factors.word]

/-- The closure word `c` and the version word `v` describe the history `h`. -/
def Represents (h : List Entry) (c v : UInt64) : Prop :=
  c ≤ 1 ∧ (c = 1 ↔ Closed h) ∧ Current h v

/-- The reply `(code, closed, version)` of a call on the closure word `c`, the current version
`v`, the kind `k`, the proposed version `p`, and the findings `a`, `m`, `s`, `o`, `w`, `r`, and
`f`.  A malformed call returns code 0 with `c` and `v`.  A valid call forwards a closing report
and another nonactive configuration, an active direction exactly when `c` is 0, and a reopening
exactly when `c` is 1, `p` exceeds `v`, and every finding is met.  A forwarded change returns
code 1, the closure word 1 after a closing report, 0 after a reopening, and `c` otherwise, and
the greater of `v` and `p`.  A withheld change returns code 2 with `c` and `v`. -/
def Answer (c v k p a m s o w r f : UInt64) (out : UInt64 × UInt64 × UInt64) : Prop :=
  let valid := c ≤ 1 ∧ 1 ≤ k ∧ k ≤ 4 ∧ ∀ x ∈ [a, m, s, o, w, r, f], 1 ≤ x ∧ x ≤ 5
  let forward := k = 1 ∨ k = 2 ∨ (k = 3 ∧ c = 0) ∨
    (k = 4 ∧ c = 1 ∧ v < p ∧ ∀ x ∈ [a, m, s, o, w, r, f], x = 1)
  (¬ valid → out = (0, c, v)) ∧
  (valid → forward → out = (1, if k = 1 then 1 else if k = 4 then 0 else c, max v p)) ∧
  (valid → ¬ forward → out = (2, c, v))

/-! Conditions. -/

variable {κ : Type} [DecidableEq κ]

/-- The changes of the runway's condition `c` in the Conditions history `hc` are the forwarded
versions of `h`, in order. -/
def Carries (hc : List (Conditions.Event κ)) (c : κ) (h : List Entry) : Prop :=
  Conditions.changesOf c hc = (h.filter fun e => decide (e.2 = .forward)).map (·.1.version)

/-! Evidence. -/

/-- Complete evidence for one reopening in the words of FacilityPlan's calls: the actor tag of
the issuing authority, the airport, runway, change number, and action that the report claims,
the seven words of the selection, and one factor call (identity, item, known, considered) for
each supplied factor. -/
structure Evidence where
  actor : UInt64
  airport : UInt64
  runway : UInt64
  number : UInt64
  action : UInt64
  selector : UInt64
  delegation : UInt64
  affected : UInt64
  coordinated : UInt64
  competing : UInt64
  windFirst : UInt64
  compliant : UInt64
  factors : List (UInt64 × UInt64 × UInt64 × UInt64)
  deriving DecidableEq, Repr

open FacilityPlan (Within Bit Holds)

/-- 10-1-8: the issuing authority is the airport's management or its military operations
office. -/
def AuthorityResult (e : Evidence) : Prop :=
  Within e.actor 0 5 ∧ FacilityPlan.Authorized e.actor.toNat

/-- 10-1-8: the report names the opening of `airport` and `runway` with change number `version`
exactly. -/
def ReportResult (airport runway version : UInt64) (e : Evidence) : Prop :=
  Within e.action 1 2 ∧
    FacilityPlan.Matches ⟨airport.toNat, runway.toNat, version.toNat, 1⟩
      ⟨e.airport.toNat, e.runway.toNat, e.number.toNat, e.action.toNat⟩

/-- The words of the selection are in range. -/
def SelectionWords (e : Evidence) : Prop :=
  Within e.selector 1 3 ∧ Bit e.delegation ∧ Bit e.affected ∧ Bit e.coordinated ∧
    Bit e.competing ∧ Bit e.windFirst ∧ Bit e.compliant

/-- 10-1-6: the supervisor or controller-in-charge, or a delegated position, selected. -/
def SelectorResult (e : Evidence) : Prop :=
  SelectionWords e ∧ FacilityPlan.Selector e.selector.toNat (Holds e.delegation)

/-- 10-1-6: the selecting position coordinated with each affected facility. -/
def CoordinationResult (e : Evidence) : Prop :=
  SelectionWords e ∧ FacilityPlan.AffectedCoordination (Holds e.affected) (Holds e.coordinated)

/-- 10-1-6: competing wind considerations were preferred. -/
def WindResult (e : Evidence) : Prop :=
  SelectionWords e ∧ FacilityPlan.WindPreference (Holds e.competing) (Holds e.windFirst)

/-- 10-1-6: the procedures and letters of agreement for runway selection comply. -/
def ProceduresResult (e : Evidence) : Prop :=
  SelectionWords e ∧ FacilityPlan.Compliance (Holds e.compliant)

/-- 10-1-6: every supplied factor call is in range, and each known factor was considered. -/
def FactorsResult (e : Evidence) : Prop :=
  ∀ x ∈ e.factors, (Within x.2.1 1 7 ∧ Bit x.2.2.1 ∧ Bit x.2.2.2) ∧
    FacilityPlan.Factor (Holds x.2.2.1) (Holds x.2.2.2)

/-- Every positive result that a reopening of `airport` and `runway` at `version` needs. -/
def Positive (airport runway version : UInt64) (e : Evidence) : Prop :=
  AuthorityResult e ∧ ReportResult airport runway version e ∧ SelectorResult e ∧
    CoordinationResult e ∧ WindResult e ∧ ProceduresResult e ∧ FactorsResult e

/-- The host's fusion of one finding over the interpretations `S` of partial evidence: the word
`w` is 1 exactly when every interpretation meets the result `P`, 2 exactly when none does, and
otherwise 3 (pending) or 4 (unknown). -/
def Fused (S : Evidence → Prop) (P : Evidence → Prop) (w : UInt64) : Prop :=
  (w = 1 ↔ ∀ e, S e → P e) ∧ (w = 2 ↔ ∀ e, S e → ¬ P e) ∧ 1 ≤ w ∧ w ≤ 4

/-- The host's obligations for partial evidence: the set `S` of interpretations holds the actual
complete evidence `actual`, and each of the seven finding words is fused over `S` from its
FacilityPlan result. -/
def FusedFindings (S : Evidence → Prop) (actual : Evidence) (airport runway version : UInt64)
    (f : Findings UInt64) : Prop :=
  S actual ∧ Fused S AuthorityResult f.authority ∧
    Fused S (ReportResult airport runway version) f.matching ∧ Fused S SelectorResult f.selector ∧
    Fused S CoordinationResult f.coordination ∧ Fused S WindResult f.wind ∧
    Fused S ProceduresResult f.procedures ∧ Fused S FactorsResult f.factors

end Demos.ATC.Reopening
