module

public import Demos.ATC.Model

@[expose] public section

/-! Issued movements and their resolution over a chronological history of evidence.

A visit is one movement: a key and the crossing that it binds, which names the airport,
the physical strip, the point, the aircraft, and the issuing position.  The history lists
events oldest first.  A proposal, a withheld endorsement, and a withdrawal of coordination
are recorded and open no duty.  An issued instruction or an observed entry opens the duty
of its visit, whatever the checker answered to the proposal.  After the latest issue or
entry, the duty ends by an observed clear followed by a completion report.  If no entry of
the visit was observed, it also ends by a cancellation, the crew's acknowledgment, a
verified stop short, and a stop report, in that order.  An issue or entry after either
sequence opens the duty again.

The caller establishes the following facts about the evidence.

* Identity: each event names the visit of the movement that its source describes.  A new
  movement, including another visit by the same aircraft to the same point, gets a fresh key.
  The strip of a visit is the physical-runway value that the authority's requests use, for
  either designator.  An entry without an instruction gets a visit whose issuer is the
  position responsible for the aircraft.
* Order: the history lists the events in the order in which they occurred.
* Completeness: every issue and every observed entry of a movement appears in the history.
  Each issue or entry event stands for a distinct transmission or observation, since a
  repeated one opens a resolved duty again.
* Applicability: a clear observation shows that the aircraft passed the holding position
  marking and then left the runway: every part of it beyond the edge of the visit's strip
  by which it left, with no restriction on its movement beyond the applicable holding
  position marking.  An aircraft that has not passed the marking supplies only the stop of
  the second sequence.  The acknowledgment answers that cancellation.  The stop short is
  verified at the visit's point.  Each report concerns that visit and goes from the issuing
  position to the other controller of the coordination.  The model does not record the
  recipient, so the caller establishes it.
* Sources: issues and cancellations come from transmissions of the issuing position,
  acknowledgments from the crew, and entries, clears, and stops from observation of the
  aircraft. -/

namespace Demos.ATC.Issued

/-- One movement.  A repeated visit by the same aircraft has another key. -/
structure Visit (κ : Type) where
  key : κ
  movement : Crossing
  deriving DecidableEq, Repr

/-- The physical strip, shared by both runway directions. -/
def Visit.runway {κ : Type} (v : Visit κ) : Runway := v.movement.point.runway

inductive Fact where
  | proposed | withheld | withdrawn
  | issued | entered
  | clear | completionReport
  | cancel | acknowledge | stopShort | stopReport
  deriving DecidableEq, Repr

structure Event (κ : Type) where
  visit : Visit κ
  fact : Fact
  deriving DecidableEq, Repr

variable {κ : Type}

/-- An issued instruction or an observed entry. -/
def Opening (v : Visit κ) (e : Event κ) : Prop :=
  e = ⟨v, .issued⟩ ∨ e = ⟨v, .entered⟩

/-- An observed clear, then a completion report. -/
def Cleared (v : Visit κ) (rest : List (Event κ)) : Prop :=
  List.Sublist [⟨v, .clear⟩, ⟨v, .completionReport⟩] rest

/-- A cancellation, the crew's acknowledgment, a verified stop short, then a stop report. -/
def StoppedShort (v : Visit κ) (rest : List (Event κ)) : Prop :=
  List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩, ⟨v, .stopReport⟩] rest

/-- `x` is the latest issue or entry of `v`, and `rest` holds the events after it.
Neither alternative is complete in `rest`.  The second alternative needs an issue at `x`
and no observed entry anywhere in `h`. -/
def Open (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ before x rest, h = before ++ x :: rest ∧ Opening v x ∧ (∀ y ∈ rest, ¬ Opening v y) ∧
    ¬ Cleared v rest ∧ ¬ (x = ⟨v, .issued⟩ ∧ Event.mk v .entered ∉ h ∧ StoppedShort v rest)

/-- Some visit on the physical strip has an open duty. -/
def Occupied (h : List (Event κ)) (r : Runway) : Prop :=
  ∃ v : Visit κ, v.runway = r ∧ Open h v

/-- Every way to write a list as `before ++ x :: rest`. -/
def splits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | a :: t => ([], a, t) :: (splits t).map fun s => (a :: s.1, s.2.1, s.2.2)

theorem mem_splits {α : Type} {h : List α} {s : List α × α × List α} :
    s ∈ splits h ↔ h = s.1 ++ s.2.1 :: s.2.2 := by
  induction h generalizing s with
  | nil => simp [splits]
  | cons a t ih =>
    obtain ⟨b, x, r⟩ := s
    cases b with
    | nil =>
      simp only [splits, List.mem_cons, List.mem_map, List.nil_append, List.cons.injEq]
      constructor
      · rintro (eq | ⟨_, _, eq⟩)
        · cases eq
          exact ⟨rfl, rfl⟩
        · cases eq
      · rintro ⟨rfl, rfl⟩
        exact .inl rfl
    | cons c b =>
      simp only [splits, List.mem_cons, List.mem_map, List.cons_append, List.cons.injEq]
      constructor
      · rintro (eq | ⟨⟨b', x', r'⟩, mem, eq⟩)
        · cases eq
        · cases eq
          exact ⟨rfl, ih.mp mem⟩
      · rintro ⟨rfl, eq⟩
        exact .inr ⟨⟨b, x, r⟩, ih.mpr eq, rfl⟩

theorem open_iff_splits [DecidableEq κ] {h : List (Event κ)} {v : Visit κ} :
    Open h v ↔ ∃ s ∈ splits h, Opening v s.2.1 ∧ (∀ y ∈ s.2.2, ¬ Opening v y) ∧
      ¬ Cleared v s.2.2 ∧
      ¬ (s.2.1 = ⟨v, .issued⟩ ∧ Event.mk v .entered ∉ h ∧ StoppedShort v s.2.2) := by
  constructor
  · rintro ⟨b, x, r, eq, rest⟩
    exact ⟨(b, x, r), mem_splits.mpr eq, rest⟩
  · rintro ⟨⟨b, x, r⟩, mem, rest⟩
    exact ⟨b, x, r, mem_splits.mp mem, rest⟩

theorem open_mem {h : List (Event κ)} {v : Visit κ} (o : Open h v) :
    ∃ e ∈ h, e.visit = v := by
  obtain ⟨b, x, r, rfl, opening, _⟩ := o
  refine ⟨x, by simp, ?_⟩
  rcases opening with rfl | rfl <;> rfl

theorem occupied_iff_mem {h : List (Event κ)} {r : Runway} :
    Occupied h r ↔ ∃ e ∈ h, e.visit.runway = r ∧ Open h e.visit := by
  constructor
  · rintro ⟨v, rfl, o⟩
    obtain ⟨e, mem, rfl⟩ := open_mem o
    exact ⟨e, mem, rfl, o⟩
  · rintro ⟨e, _, strip, o⟩
    exact ⟨e.visit, strip, o⟩

variable [DecidableEq κ]

instance (v : Visit κ) (e : Event κ) : Decidable (Opening v e) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (v : Visit κ) (rest : List (Event κ)) : Decidable (Cleared v rest) := by
  unfold Cleared
  infer_instance

instance (v : Visit κ) (rest : List (Event κ)) : Decidable (StoppedShort v rest) := by
  unfold StoppedShort
  infer_instance

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Open h v) :=
  decidable_of_iff _ open_iff_splits.symm

instance (h : List (Event κ)) (r : Runway) : Decidable (Occupied h r) :=
  decidable_of_iff _ occupied_iff_mem.symm

end Demos.ATC.Issued
