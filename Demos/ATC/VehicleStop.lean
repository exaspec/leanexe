module

public import Demos.ATC.Convoy

@[expose] public section

/-! A project restriction on entries after a stop transmission, beside the access bases of
JO 7110.65BB Change 3 3-7-2(d), (e), and (f) that `Convoy.Authorized` states.  The model assesses
records for research.  It issues no instruction, and no result authorizes one.

The restriction concerns one member visit: one participant at one point of one physical runway at
one airport, with the immutable binding of `Convoy.Binding`.  A stop transmission addressed to the
participant on that visit bars every later entry onto the runway until a fresh controller movement
instruction for that visit: a movement instruction addressed to the participant on that visit that
names the visit's runway, or a crossing instruction for that runway that is not premature under
the convoy model's previous-runway rule (`Lifts`).  Another stop after such an instruction bars
again.  Nothing else lifts the bar: a readback or acknowledgment, an emergency call or reply, an
authorization of work, a determination of coverage or its restriction, a letter of agreement, a
closure or reopening, a cancellation, a release report, and a verified stop short leave it in
force, as does an instruction to another participant, to the same participant on another visit, or
for another runway.  An observed entry while barred is a violation (`Violation`), recorded whatever
else authorized the entry, and no later item removes it.

The restriction holds apart from the access bases.  An entry satisfies the combined criterion
(`Permitted`) when `Convoy.Authorized` holds for the convoy facts before it and no bar is in force,
so a fresh instruction never supplies a missing access basis, and fresh instructions are not facts
of the convoy record, so they change none of the convoy model's criteria: work, closure, sites,
occupancy, the project duty, and its reports.

The record of a visit holds the convoy facts and the fresh movement instructions (`Item`) in the
order of the events.  A fresh instruction is the host's explicit evidence that the controller
directed the participant's movement on that visit.  The host records an instruction to a group once
for each addressed visit, and every convention of the convoy model about the record applies.

The host gives the events of all participants as one history (`Event`), each with the participant
and the visit to which it attributes the event, and the instructions with the runway that they
name.  An event concerns the visit when it names the visit's participant and key and, for a fresh
or crossing instruction, the visit's runway.  It concerns another visit when it names another
visit key, when it names another participant and no visit key, or when, as an instruction, it
names another runway.  Its bearing is unresolved otherwise: when a name is missing and none of
the others differs, a participant or visit `none` or a runway whose airport or strip key is 0, and
when it names the visit's key with another participant, which contradicts the binding.  An
unresolved event may or may not concern the visit, so the history stands for every record that
keeps or drops each unresolved event (`completions`).  Each finding is failed when it holds for
every such record, met when it holds for none, and unknown otherwise (`Judged`): `Requirement` for
an entry at the end of the history, and `Breach` for the entries that the history records.

The host establishes that the history is complete: it holds, in order, every stop transmission,
movement or crossing instruction, record of the previous crossing, and observed entry that concerns
the visit, and every such event whose bearing it cannot resolve, with each name that it cannot
resolve or support missing.  The absence of an event from a complete history means that it did not
occur.  The host records a crossing instruction as the convoy fact `cross`, never as a fresh
instruction, so that the previous-runway rule applies to it.  When the host cannot establish
completeness, the order of two events, including events observed at the same instant, or whether
the route crossed another runway first, it evaluates each possible history and binding
separately, reports a finding as unknown when their outcomes differ, and endorses nothing then.
Events observed at the same instant, and events that fall in the same reported second, are events
of unresolved order.  For this restriction and the combined criterion, this rule replaces the
convoy model's fixed order of simultaneous events, and the host evaluates both modules on each
order. -/

namespace Demos.ATC.VehicleStop

open Demos.ATC.Convoy (Fact Binding)

/-- One item of the record of a member visit: a fact of the convoy record, or a fresh controller
movement instruction addressed to the participant on the visit, naming runway `r`. -/
inductive Item where
  | fact (f : Fact)
  | fresh (r : Runway)
  deriving DecidableEq, Repr

/-- The convoy record of a record: its facts, without the fresh instructions. -/
def convoy (fs : List Item) : List Fact :=
  fs.filterMap fun | .fact f => some f | .fresh _ => none

/-- `x` lifts a bar on runway `r0`, given the items `u` before it: a fresh instruction for `r0`,
or a crossing instruction for `r0` that the convoy model does not hold premature. -/
def Lifts (r0 : Runway) (p : Bool) (u : List Item) (x : Item) : Prop :=
  x = .fresh r0 ∨ (x = .fact (.cross r0) ∧ (p = false ∨ .fact .prior ∈ u))

/-- A stop transmission with no later item that lifts the bar. -/
def Barred (r0 : Runway) (p : Bool) (fs : List Item) : Prop :=
  ∃ u w, fs = u ++ .fact .stopCall :: w ∧
    ∀ v x t, w = v ++ x :: t → ¬Lifts r0 p (u ++ .fact .stopCall :: v) x

/-- An observed entry while barred. -/
def Violation (r0 : Runway) (p : Bool) (fs : List Item) : Prop :=
  ∃ u w, fs = u ++ .fact .entered :: w ∧ Barred r0 p u

/-- The combined criterion for an entry after the record `fs`: an access basis of the convoy model
and no bar. -/
def Permitted (r0 : Runway) (p : Bool) (fs : List Item) : Prop :=
  Convoy.Authorized r0 p (convoy fs) ∧ ¬Barred r0 p fs

/-- An observed entry that the combined criterion did not permit. -/
def Conflict (r0 : Runway) (p : Bool) (fs : List Item) : Prop :=
  ∃ u w, fs = u ++ .fact .entered :: w ∧ ¬Permitted r0 p u

/-! ## Unresolved evidence -/

/-- An item of the evidence of a visit: known to concern the visit, or possibly concerning it. -/
inductive Evidence where
  | known (i : Item)
  | unclear (i : Item)
  deriving DecidableEq, Repr

/-- The records that the evidence may stand for: every known item, and each unclear item kept or
dropped, in order. -/
def completions : List Evidence → List (List Item)
  | [] => [[]]
  | .known i :: es => (completions es).map (i :: ·)
  | .unclear i :: es => (completions es).map (i :: ·) ++ completions es

inductive Outcome where
  | met | failed | unknown
  deriving DecidableEq, Repr

/-- The outcome of a criterion `P` of the record under the evidence `es`: failed when every record
that the evidence may stand for satisfies `P`, met when none does, and unknown otherwise. -/
def Judged (P : List Item → Prop) (es : List Evidence) : Outcome → Prop
  | .failed => ∀ fs ∈ completions es, P fs
  | .met => ∀ fs ∈ completions es, ¬P fs
  | .unknown => (∃ fs ∈ completions es, P fs) ∧ ∃ fs ∈ completions es, ¬P fs

/-! ## The history of all participants -/

/-- An event of the history: an item, and the participant and visit to which the host attributes
it, each `none` when the host could not resolve it.  An instruction names its runway in its item,
with key 0 for an airport or strip that the host could not resolve. -/
structure Event (κ : Type) where
  participant : Option Aircraft
  visit : Option κ
  item : Item
  deriving DecidableEq, Repr

variable {κ : Type}

/-- The runway that a fresh or crossing instruction names. -/
def Item.named : Item → List Runway
  | .fresh r => [r]
  | .fact (.cross r) => [r]
  | _ => []

/-- The item with the runway that it names replaced by `r0`. -/
def Item.on (r0 : Runway) : Item → Item
  | .fresh _ => .fresh r0
  | .fact (.cross _) => .fact (.cross r0)
  | i => i

/-- Each part of runway `r` is that of `r0` or missing. -/
def MayBe (r0 r : Runway) : Prop :=
  (r.airport.key = 0 ∨ r.airport = r0.airport) ∧ (r.strip.key = 0 ∨ r.strip = r0.strip)

/-- The event names the participant and the key of the visit of `b`, and the runway of `b` when it
is an instruction that names one. -/
def Concerns (b : Binding κ) (e : Event κ) : Prop :=
  e.participant = some b.visit.movement.aircraft ∧ e.visit = some b.visit.key ∧
    ∀ r ∈ e.item.named, r = b.runway

/-- The event may concern the visit of `b`: its visit is that of `b` or missing, its participant is
that of `b` or missing unless its visit is that of `b`, and each part of the runway that it names
is that of `b` or missing. -/
def MayConcern (b : Binding κ) (e : Event κ) : Prop :=
  (e.participant = none ∨ e.participant = some b.visit.movement.aircraft ∨
      e.visit = some b.visit.key) ∧
    (e.visit = none ∨ e.visit = some b.visit.key) ∧ ∀ r ∈ e.item.named, MayBe b.runway r

instance (r0 r : Runway) : Decidable (MayBe r0 r) := inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableEq κ] (b : Binding κ) (e : Event κ) : Decidable (Concerns b e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance [DecidableEq κ] (b : Binding κ) (e : Event κ) : Decidable (MayConcern b e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The evidence that an event gives about the visit of `b`: known when it concerns the visit,
unclear when it may, with the visit's runway in an instruction, and none otherwise. -/
def Event.evidence [DecidableEq κ] (b : Binding κ) (e : Event κ) : Option Evidence :=
  if Concerns b e then some (.known e.item)
  else if MayConcern b e then some (.unclear (e.item.on b.runway))
  else none

def evidence [DecidableEq κ] (b : Binding κ) (h : List (Event κ)) : List Evidence :=
  h.filterMap (Event.evidence b)

/-- The post-stop rule for an entry at the end of the history: failed when a fresh instruction is
required, met when none is, and unknown when the evidence leaves it open. -/
def Requirement [DecidableEq κ] (b : Binding κ) (h : List (Event κ)) : Outcome → Prop :=
  Judged (Barred b.runway b.predecessor) (evidence b h)

/-- The post-stop rule for the entries of the history: failed when an entry occurred while
barred, met when none did, and unknown when the evidence leaves it open. -/
def Breach [DecidableEq κ] (b : Binding κ) (h : List (Event κ)) : Outcome → Prop :=
  Judged (Violation b.runway b.predecessor) (evidence b h)

/-! ## Decision procedures

These instances decide the criteria through every split of a record, independently of the checker,
so that the kernel can evaluate them on test records. -/

theorem barred_iff_splits {r0 : Runway} {p : Bool} {fs : List Item} :
    Barred r0 p fs ↔ ∃ s ∈ Issued.splits fs, s.2.1 = .fact .stopCall ∧
      ∀ s' ∈ Issued.splits s.2.2, ¬Lifts r0 p (s.1 ++ .fact .stopCall :: s'.1) s'.2.1 := by
  constructor
  · rintro ⟨u, w, eq, none⟩
    refine ⟨(u, .fact .stopCall, w), Issued.mem_splits.mpr eq, rfl, fun s' mem => ?_⟩
    exact none _ _ _ (Issued.mem_splits.mp mem)
  · rintro ⟨⟨u, y, w⟩, mem, rfl, none⟩
    exact ⟨u, w, Issued.mem_splits.mp mem,
      fun v x t eq => none (v, x, t) (Issued.mem_splits.mpr eq)⟩

theorem violation_iff_splits {r0 : Runway} {p : Bool} {fs : List Item} :
    Violation r0 p fs ↔ ∃ s ∈ Issued.splits fs, s.2.1 = .fact .entered ∧ Barred r0 p s.1 := by
  constructor
  · rintro ⟨u, w, eq, b⟩
    exact ⟨(u, .fact .entered, w), Issued.mem_splits.mpr eq, rfl, b⟩
  · rintro ⟨⟨u, y, w⟩, mem, rfl, b⟩
    exact ⟨u, w, Issued.mem_splits.mp mem, b⟩

theorem conflict_iff_splits {r0 : Runway} {p : Bool} {fs : List Item} :
    Conflict r0 p fs ↔ ∃ s ∈ Issued.splits fs, s.2.1 = .fact .entered ∧ ¬Permitted r0 p s.1 := by
  constructor
  · rintro ⟨u, w, eq, b⟩
    exact ⟨(u, .fact .entered, w), Issued.mem_splits.mpr eq, rfl, b⟩
  · rintro ⟨⟨u, y, w⟩, mem, rfl, b⟩
    exact ⟨u, w, Issued.mem_splits.mp mem, b⟩

instance (r0 : Runway) (p : Bool) (u : List Item) (x : Item) : Decidable (Lifts r0 p u x) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (r0 : Runway) (p : Bool) (fs : List Item) : Decidable (Barred r0 p fs) :=
  decidable_of_iff _ barred_iff_splits.symm

instance (r0 : Runway) (p : Bool) (fs : List Item) : Decidable (Violation r0 p fs) :=
  decidable_of_iff _ violation_iff_splits.symm

instance (r0 : Runway) (p : Bool) (fs : List Item) : Decidable (Permitted r0 p fs) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (r0 : Runway) (p : Bool) (fs : List Item) : Decidable (Conflict r0 p fs) :=
  decidable_of_iff _ conflict_iff_splits.symm

instance (P : List Item → Prop) [DecidablePred P] (es : List Evidence) :
    (v : Outcome) → Decidable (Judged P es v)
  | .failed => inferInstanceAs (Decidable (∀ fs ∈ completions es, P fs))
  | .met => inferInstanceAs (Decidable (∀ fs ∈ completions es, ¬P fs))
  | .unknown => inferInstanceAs (Decidable ((∃ fs ∈ completions es, P fs) ∧
      ∃ fs ∈ completions es, ¬P fs))

/-- The outcome that the specification gives, decided through the completions. -/
def judged (P : List Item → Prop) [DecidablePred P] (es : List Evidence) : Outcome :=
  if Judged P es .failed then .failed else if Judged P es .met then .met else .unknown

end Demos.ATC.VehicleStop
