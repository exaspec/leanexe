module

public import Demos.ATC.Findings
public import Demos.ATC.IssuedSpec

@[expose] public section

/-! The criteria for crossing an active runway ahead of or behind an arriving aircraft, assessed
over a chronological record of one interaction.  The ordinary criteria are those of
[JO 7110.65BB Change 3, 3-7-2(g)(2)](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/chap3_section_7.html),
and the separate alternative of 3-7-2(g)(3) concerns an arrival under a land and hold short
clearance.  The model assesses completed or partial records for research.  It issues no
instruction, and no result authorizes one.

An interaction key binds one arrival and one crossing visit by one aircraft or vehicle at one
point on one physical runway.  Equal keys denote the same binding, so each member of a convoy has
its own key, and the host delivers an observation of the arrival to every key bound to that
arrival.  The host supplies the observations of every key in the order in which the events
occurred, interprets each as one `Fact` of its key, and establishes that the record of the key
is complete up to its last observation.  A complete record includes the arrival's threshold
crossing whenever it occurred: a record that observes the arrival passing the point or completing
its landing roll before any threshold crossing states that the arrival had not crossed the
threshold at that time, which a point before a displaced threshold or an arrival that stops
before the threshold permits, so the model accepts such a record.  A missing observation is
never evidence that an event did not occur.  When the host cannot establish completeness, it
supplies each possible completion of the record as a separate history, or withholds
endorsement.

The record orders every pair of events, and each alternative requires strict precedence.  An
observed exact tie counts as failure: the host places the deadline of the test first, the
threshold crossing before a completion for (a) and the marking crossing before an antecedent for
(b), (c), and (g)(3).  Evidence that two events fall in the same reported second does not by
itself establish a tie.  The host supplies each order of events whose chronology it cannot
resolve as a separate possible history and evaluates each; when the histories disagree,
`Findings.combine` reports the result as unknown.  The host rejects a call that the checker
refuses or a record that it marks malformed, and withholds endorsement.  An acknowledgment or
a land and hold short clearance in the record stands until the marking crossing: the model has
no withdrawal or amendment, so the host records only those still in effect at that crossing.
Go-around, judgments that the host supplies from outside the record, other duties of the
controller, section 3-10, and emergency discretion lie outside the model.

The four alternatives, each with the outcomes met, failed, and pending:

* (a) `completedFirst`: the crossing participant completed the crossing strictly before the
  arrival crossed the landing threshold.  The threshold first fails it, and a later completion
  cannot repair it.  Neither yet leaves it pending.
* (b) `arrivalPassed`: the arrival had passed the intended crossing point before the crossing
  participant crossed the holding position marking.
* (c) `holdingShort`: before that marking crossing the arrival had completed its landing roll,
  and it had acknowledged an instruction to exit before the point or to hold short of it, or the
  controller had observed it exiting before the point.  The two facts may occur in either
  order.  Touchdown contributes nothing.
* (g)(3) `landAndHoldShort`: before that marking crossing the arrival had acknowledged a land
  and hold short clearance, whose authority and applicability under JO 7110.118 the host
  establishes, the crossing point was beyond the arrival's hold-short point, and the crossing
  participant had been informed that the landing traffic will hold short.

(b), (c), and (g)(3) are fixed at the first marking crossing.  An antecedent observed after
that crossing changes none of them.  An antecedent that occurred
earlier but became known later belongs at its place in the chronological record, and the host
evaluates the corrected record from its start.  The record of a key may hold at most one
marking crossing, one threshold crossing, and one completion, and a completion only after the
marking crossing.  Any other record is `Malformed` and receives no assessment.

Before a marking crossing is known, the results have different lives.  (b), (c), and (g)(3)
stay pending without limit until the marking crossing.  A completion requires an earlier marking
crossing, so (a) cannot yet be met: it stays pending until the threshold crossing, which fails
it for the rest of the visit.  The disjunction is therefore neither met nor failed.  A malformed
record is final, since no later fact restores an assessment.  A call that the checker refuses
changes no record and decides no result, and the host corrects the observation or abandons the
record. -/

namespace Demos.ATC.Arrival

open Demos.ATC.Findings (Outcome)

/-- One observed event of an interaction, as the host interprets it.

* `marking`: the crossing participant crossed the holding position marking onto the runway.
* `completion`: the crossing participant completed the crossing.
* `threshold`: the arrival crossed the landing threshold.
* `passed`: the arrival passed the intended crossing point.
* `rollout`: the arrival completed its landing roll.
* `exitAck`, `holdAck`: the arrival acknowledged an instruction to exit before the point, or to
  hold short of it.
* `exitSeen`: the controller visually observed the arrival exiting before the point.
* `lahsoAck`: the arrival acknowledged a land and hold short clearance.
* `beyond`: the host's determination that the crossing point lies beyond the hold-short point
  of that clearance, recorded when the clearance fixes that point.
* `informed`: the crossing participant was informed that the landing traffic will hold short.
* `clearance`, `readback`, `motion`, `touchdown`, `stop`, `instructed`: a crossing instruction, its
  acknowledgment by the crossing participant, the participant's start of motion, the arrival's
  touchdown, a stop instruction or a report that the crossing participant stopped, and an
  instruction or clearance to the arrival that it has not yet acknowledged.  These satisfy no
  criterion. -/
inductive Fact where
  | marking | completion | threshold
  | passed | rollout | exitAck | holdAck | exitSeen | lahsoAck | beyond | informed
  | clearance | readback | motion | touchdown | stop | instructed
  deriving DecidableEq, Repr

/-- The word of each fact at the host's interface. -/
def tag : Fact → UInt64
  | .marking => 1 | .completion => 2 | .threshold => 3
  | .passed => 4 | .rollout => 5 | .exitAck => 6 | .holdAck => 7 | .exitSeen => 8
  | .lahsoAck => 9 | .beyond => 10 | .informed => 11
  | .clearance => 12 | .readback => 13 | .motion => 14 | .touchdown => 15 | .stop => 16
  | .instructed => 17

/-- An observation of one fact for the interaction `key`. -/
structure Observation where
  key : UInt64
  fact : Fact
  deriving DecidableEq, Repr

/-- The words that the host passes for an observation: the key and the tag. -/
def Observation.words (o : Observation) : UInt64 × UInt64 := (o.key, tag o.fact)

/-- The facts of the interaction `k`, in order. -/
def facts (k : UInt64) (h : List Observation) : List Fact :=
  h.filterMap fun o => if o.key = k then some o.fact else none

/-- `x` occurs at a position where the facts before it satisfy `P`. -/
def Occurs (x : Fact) (P : List Fact → Prop) (fs : List Fact) : Prop :=
  ∃ u w, fs = u ++ x :: w ∧ P u

/-- `x` occurs twice. -/
def Repeated (x : Fact) (fs : List Fact) : Prop :=
  ∃ u v w, fs = u ++ x :: v ++ x :: w

/-- A second marking crossing, threshold crossing, or completion, or a completion with no
marking crossing before it. -/
def Malformed (fs : List Fact) : Prop :=
  Repeated .marking fs ∨ Repeated .threshold fs ∨ Repeated .completion fs ∨
    Occurs .completion (.marking ∉ ·) fs

/-- The alternatives (a), (b), and (c) of 3-7-2(g)(2) and the alternative of 3-7-2(g)(3). -/
inductive Alternative where
  | completedFirst | arrivalPassed | holdingShort | landAndHoldShort
  deriving DecidableEq, Repr

def Alternative.all : List Alternative :=
  [.completedFirst, .arrivalPassed, .holdingShort, .landAndHoldShort]

/-- The outcome of a condition `P` on the facts before the first marking crossing: met or failed
at that crossing, and pending while no marking crossing has occurred. -/
def AtEntry (P : List Fact → Prop) (fs : List Fact) : Outcome → Prop
  | .met => Occurs .marking (fun u => .marking ∉ u ∧ P u) fs
  | .failed => Occurs .marking (fun u => .marking ∉ u ∧ ¬P u) fs
  | .pending => .marking ∉ fs

/-- The arrival passed the crossing point. -/
def Passed (u : List Fact) : Prop := .passed ∈ u

/-- The arrival completed its landing roll, and it acknowledged an instruction to exit before
the point or to hold short of it, or was observed exiting before the point. -/
def HoldingShort (u : List Fact) : Prop :=
  .rollout ∈ u ∧ (.exitAck ∈ u ∨ .holdAck ∈ u ∨ .exitSeen ∈ u)

/-- The arrival acknowledged a land and hold short clearance whose hold-short point lies before
the crossing point, and the crossing participant was informed. -/
def LandAndHoldShort (u : List Fact) : Prop :=
  .lahsoAck ∈ u ∧ .beyond ∈ u ∧ .informed ∈ u

/-- The outcome of each alternative on the facts `fs`. -/
def Judged (fs : List Fact) : Alternative → Outcome → Prop
  | .completedFirst, .met => Occurs .completion (.threshold ∉ ·) fs
  | .completedFirst, .failed => Occurs .threshold (.completion ∉ ·) fs
  | .completedFirst, .pending => .completion ∉ fs ∧ .threshold ∉ fs
  | .arrivalPassed, o => AtEntry Passed fs o
  | .holdingShort, o => AtEntry HoldingShort fs o
  | .landAndHoldShort, o => AtEntry LandAndHoldShort fs o

/-- The inclusive disjunction of the alternatives: met if one is met, failed if all have
failed, and pending otherwise. -/
def Combined (fs : List Fact) : Outcome → Prop
  | .met => ∃ a, Judged fs a .met
  | .failed => ∀ a, Judged fs a .failed
  | .pending => (∀ a, ¬Judged fs a .met) ∧ ∃ a, Judged fs a .pending

/-- Awaiting the marking crossing, between it and the completion, or after the completion. -/
inductive Stage where
  | awaiting | entered | completed
  deriving DecidableEq, Repr

def Stage.code : Stage → UInt64
  | .awaiting => 1 | .entered => 2 | .completed => 3

def Staged (fs : List Fact) : Stage → Prop
  | .awaiting => .marking ∉ fs
  | .entered => .marking ∈ fs ∧ .completion ∉ fs
  | .completed => .marking ∈ fs ∧ .completion ∈ fs

/-- The six words of an assessment: the stage and the outcomes of (a), (b), (c), (g)(3), and
their disjunction, with the codes 1, 2, and 3 of `Findings.code` for met, failed, and pending.
A malformed record gives 4 and five zeros. -/
def Reported (fs : List Fact) (r : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    Prop :=
  (Malformed fs ∧ r = (4, 0, 0, 0, 0, 0)) ∨
  (¬Malformed fs ∧ ∃ p a b c g e, Staged fs p ∧ Judged fs .completedFirst a ∧
    Judged fs .arrivalPassed b ∧ Judged fs .holdingShort c ∧
    Judged fs .landAndHoldShort g ∧ Combined fs e ∧
    r = (p.code, Findings.code a, Findings.code b, Findings.code c, Findings.code g,
      Findings.code e))

/-- A fact that (b), (c), or (g)(3) reads before the marking crossing. -/
def Antecedent (f : Fact) : Prop :=
  f ∈ [.passed, .rollout, .exitAck, .holdAck, .exitSeen, .lahsoAck, .beyond, .informed]

/-! ## Decision procedures

These instances decide the specification through every split `before ++ x :: rest` of the
record, independently of the checker, so that the kernel can evaluate it on test records. -/

theorem occurs_iff_splits {x : Fact} {P : List Fact → Prop} {fs : List Fact} :
    Occurs x P fs ↔ ∃ s ∈ Issued.splits fs, s.2.1 = x ∧ P s.1 := by
  constructor
  · rintro ⟨u, w, eq, p⟩
    exact ⟨(u, x, w), Issued.mem_splits.mpr eq, rfl, p⟩
  · rintro ⟨⟨u, y, w⟩, mem, rfl, p⟩
    exact ⟨u, w, Issued.mem_splits.mp mem, p⟩

instance (x : Fact) (P : List Fact → Prop) [DecidablePred P] (fs : List Fact) :
    Decidable (Occurs x P fs) :=
  decidable_of_iff _ occurs_iff_splits.symm

theorem repeated_iff {x : Fact} {fs : List Fact} : Repeated x fs ↔ Occurs x (x ∈ ·) fs := by
  constructor
  · rintro ⟨u, v, w, rfl⟩
    exact ⟨u ++ x :: v, w, by simp, by simp⟩
  · rintro ⟨u', w, rfl, mem⟩
    obtain ⟨u, v, rfl⟩ := List.append_of_mem mem
    exact ⟨u, v, w, by simp⟩

instance (x : Fact) (fs : List Fact) : Decidable (Repeated x fs) :=
  decidable_of_iff _ repeated_iff.symm

instance (fs : List Fact) : Decidable (Malformed fs) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

instance (u : List Fact) : Decidable (Passed u) := inferInstanceAs (Decidable (_ ∈ _))

instance (u : List Fact) : Decidable (HoldingShort u) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

instance (u : List Fact) : Decidable (LandAndHoldShort u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (P : List Fact → Prop) [DecidablePred P] (fs : List Fact) :
    (o : Outcome) → Decidable (AtEntry P fs o)
  | .met => inferInstanceAs (Decidable (Occurs _ _ _))
  | .failed => inferInstanceAs (Decidable (Occurs _ _ _))
  | .pending => inferInstanceAs (Decidable (_ ∉ _))

instance (fs : List Fact) : (a : Alternative) → (o : Outcome) → Decidable (Judged fs a o)
  | .completedFirst, .met => inferInstanceAs (Decidable (Occurs _ _ _))
  | .completedFirst, .failed => inferInstanceAs (Decidable (Occurs _ _ _))
  | .completedFirst, .pending => inferInstanceAs (Decidable (_ ∧ _))
  | .arrivalPassed, o => inferInstanceAs (Decidable (AtEntry _ _ o))
  | .holdingShort, o => inferInstanceAs (Decidable (AtEntry _ _ o))
  | .landAndHoldShort, o => inferInstanceAs (Decidable (AtEntry _ _ o))

theorem Alternative.mem_all (a : Alternative) : a ∈ Alternative.all := by
  cases a <;> simp [Alternative.all]

instance (fs : List Fact) : (o : Outcome) → Decidable (Combined fs o)
  | .met => decidable_of_iff (∃ a ∈ Alternative.all, Judged fs a .met)
      ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, a.mem_all, h⟩⟩
  | .failed => decidable_of_iff (∀ a ∈ Alternative.all, Judged fs a .failed)
      ⟨fun h a => h a a.mem_all, fun h a _ => h a⟩
  | .pending => decidable_of_iff ((∀ a ∈ Alternative.all, ¬Judged fs a .met) ∧
        ∃ a ∈ Alternative.all, Judged fs a .pending)
      ⟨fun ⟨h, a, _, p⟩ => ⟨fun a => h a a.mem_all, a, p⟩,
        fun ⟨h, a, p⟩ => ⟨fun a _ => h a, a, a.mem_all, p⟩⟩

instance (fs : List Fact) : (p : Stage) → Decidable (Staged fs p)
  | .awaiting => inferInstanceAs (Decidable (_ ∉ _))
  | .entered => inferInstanceAs (Decidable (_ ∧ _))
  | .completed => inferInstanceAs (Decidable (_ ∧ _))

instance (f : Fact) : Decidable (Antecedent f) := inferInstanceAs (Decidable (_ ∈ _))

/-- The outcome that the specification gives, decided through the splits of the record. -/
def outcome (fs : List Fact) (a : Alternative) : Outcome :=
  if Judged fs a .met then .met else if Judged fs a .failed then .failed else .pending

def combined (fs : List Fact) : Outcome :=
  if Combined fs .met then .met else if Combined fs .failed then .failed else .pending

def stage (fs : List Fact) : Stage :=
  if .marking ∉ fs then .awaiting else if .completion ∉ fs then .entered else .completed

/-- The assessment that the specification gives, decided through the splits of the record. -/
def reference (fs : List Fact) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if Malformed fs then (4, 0, 0, 0, 0, 0)
  else ((stage fs).code, Findings.code (outcome fs .completedFirst),
    Findings.code (outcome fs .arrivalPassed), Findings.code (outcome fs .holdingShort),
    Findings.code (outcome fs .landAndHoldShort), Findings.code (combined fs))

/-- The reply to the observation `o` when the facts of `k` so far are `fs`: 2 for another key,
3 when the record of `k` becomes or stays malformed, 4 for an antecedent of (b), (c), or (g)(3)
after the marking crossing, which changes none of them, and 1 otherwise. -/
def reply (k : UInt64) (fs : List Fact) (o : Observation) : UInt64 :=
  if o.key ≠ k then 2
  else if Malformed (fs ++ [o.fact]) then 3
  else if .marking ∈ fs ∧ Antecedent o.fact then 4
  else 1

end Demos.ATC.Arrival
