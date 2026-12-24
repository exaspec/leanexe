module

public import Demos.ATC.IssuedProof

@[expose] public section

/-! Tower service, periods without tower service, and the reconciliation that a tower must
complete before it resumes grants, over finite chronological histories.

## Sources and project policy

| Source | Reading used here |
|---|---|
| FAA AC 90-66C | Covers operation at airports without an operating control tower, including periods when a part-time tower is closed.  This model reads radio advisories, self-announcements, and observed movement while no tower service operates as evidence only, which grants no ATC authority, and keeps recommended pilot reports on the published CTAF apart from tower authorization. |
| JO 7110.65BB 3-1-1, 3-1-5b, 3-1-7, 3-1-12 | Known traffic, runway occupancy, position determination, and visual scans of runways. |

The host supplies traffic coverage, local procedures, and the observations that identify a
movement.  It establishes which positions control which functions during each period.  The
following recovery requirements are project policy.

A history begins without tower service.  Each restoration starts a new period.  A condition
change invalidates the recorded positions and assignments of responsibility.  An observation
or a report about a movement invalidates that movement's position evidence.  To resume grants,
the tower must account for the relevant movements in one successful reconciliation.  The
separate runway tests exclude open duties and recorded grants.  The host also checks the
requirements of the proposed movement.

Every movement with a naming event stays relevant throughout the history.  The position
record can establish that a movement has left.  The responsible position must still account
for that movement.  A grant without any naming event makes the movement relevant for the
duration of the grant.  The host retains the binding after release.

A contradiction requires a competent judgment followed by fresh evidence of position and
responsibility in either order.  That evidence can settle the contradiction during a
closure.  Recovery still needs position and responsibility evidence in the new period.
After recovery, a report always withdraws authority.  An observation of a previously listed
movement, or one issued an instruction since that reconciliation, preserves the authority.
The runway duties continue to track both kinds of movement.

The issuing position retains control until an effective transfer.  An uncertain transfer
prevents either position from assuming responsibility.  A final refusal resolves the
uncertainty and leaves control with the last effective holder.  Each instruction keeps
its original issuer.  The host must check authority before issue and record any observed
instruction even if the check would fail.

## Model

The host supplies the determination that resolves a contradiction.  Each transfer record
identifies the receiving position and the effective, uncertain, or declined outcome.
`Demos.ATC.Tower.Handover.outcomes` relates that input to the control check for a list of
possible accounts of the same exchange.

A service transition closes the tower, records a loss of tower service, or restores service.
It is recorded apart from a blocked runway, a loss of radio or surface surveillance, or a change
of runway configuration, which arrive as condition changes and leave the service as it was.

A movement is an `Issued.Visit`, whose crossing names its single issuing position.  Its crossing
duty follows the issued-movement model: an issued instruction or an observed entry opens it, and
only an observed clear followed by a completion report, or, for an issue of a movement never
observed to enter, a cancellation, the crew's acknowledgment, a verified stop short, and a stop
report, release it.  The events of a release must lie in one stretch of tower service, so events
while no tower service operates never release.  A transition, a handover, a control transfer, a
report, and a scan release nothing.  Where service operates throughout, the duty is
`Demos.ATC.Issued.Open` of the issued-movement evidence (`Demos.ATC.Tower.obligated_issued`).

A listed movement is ready when its position was determined in the current period after its
latest issued-movement event or report and after the latest condition change, the position that
controls it took responsibility in the current period after the latest condition change and the
latest control-transfer decision, and no contradiction about it is unresolved.  A
reconciliation succeeds when service operates, its list names every relevant movement, and every
listed movement is ready.  The authority is recovered when the latest reconciliation succeeded
and nothing since invalidated it.

## Replies

A proposed grant for a movement is answered with the authority status, the exclusion test, and
the ledger's test, kept apart.  The authority status is

* recovered (1) after a successful latest reconciliation that nothing invalidated;
* pending (2) while service operates, the authority is not recovered, and no movement is
  conflicted or uncertain: information is missing;
* unknown (3) while service operates, the authority is not recovered, and some movement is
  conflicted or its control is uncertain: information is inconsistent;
* closed (4) when no service period is in force and the latest transition is a closure or there
  is none;
* lost (5) when the latest transition is a loss of service.

The exclusion test passes when no movement on the physical runway has an open duty, and the
ledger's test when the ledger holds no grant on the physical runway.  The model's grant needs
all three.  A reply records nothing: the host records a grant in the ledger with a separate
event.  The reply does not separate a conflict that awaits a judgment from one that awaits
evidence; the slot flags of `Demos.ATC.Tower.Slot` do.

## Input conditions

The theorems take the following conditions as explicit inputs where they use them:
`Demos.ATC.Tower.GrantsFollow`, that the host records a grant only directly after a proposed
grant for the same movement that passed; `Demos.ATC.Tower.GrantsRecorded`, that in addition it
records a grant after every proposed grant that passed, which holds when the host proposes only
grants that the shared authority already passed; and `Demos.ATC.Tower.RecordComplete`, that
every movement of the actual traffic appears in the record.  The other conditions describe what the
events mean and bind the host that supplies them:

* identity: each movement has its own visit, and its runway is the physical strip that requests
  name; the issuing position of a movement observed or reported while no tower service operates
  is the external control condition of the single-position source, which the host takes from
  the facility's assignment of control;
* order: the history lists events in the order in which they occurred, and every transition,
  issued-movement event, condition change, report, position determination, responsibility,
  contradiction, judgment, reconciliation, proposed grant, recorded grant, and release appears
  in it; an omitted event can turn a withheld answer into a grant;
* sources: transitions come from the facility's records, position evidence from a position
  determination of the movement (3-1-7), responsibilities from the position that accepts one,
  contradictions from the host's comparison of reports, control-transfer outcomes from the
  decision made outside the model, and resolutions from competent authority; a scan's findings
  arrive as position determinations or observations of movements;
* lists: a reconciliation's list is the controller's complete list of relevant movements; the
  model never infers a list from the absence of reports;
* times: the model carries no times and sets no time limits.

## Limits

The model cannot tell whether a judgment or a list is correct.  A later reconciliation that
fails withdraws an authority that an earlier one recovered.  Reports carry no content, so the
model never detects contradictory reports itself. -/

namespace Demos.ATC.Tower

open Issued (Visit Fact)

inductive Service where
  | closed | lost | restored
  deriving DecidableEq, Repr

/-- Evidence about a movement that grants nothing and releases nothing: a report on the CTAF,
renewed radio contact, and the report of a single witness. -/
inductive Note where
  | ctaf | contact | witness
  deriving DecidableEq, Repr

/-- The outcome of a control-transfer decision, made outside the model, for a movement and a
receiving position. -/
inductive Transfer where
  | effective | uncertain | declined
  deriving DecidableEq, Repr

inductive Event (κ : Type) where
  /-- Evidence of the issued-movement model: a proposal, an instruction, an observation, or a
  report. -/
  | move (e : Issued.Event κ)
  | service (s : Service)
  /-- A change of runway configuration, a blocked runway, a loss or a restoration of radio, or a
  loss or a restoration of surface surveillance. -/
  | condition (c : κ)
  /-- A reported movement. -/
  | note (v : Visit κ) (n : Note)
  /-- A visual scan of the runways. -/
  | scan
  /-- A position determination of the movement. -/
  | located (v : Visit κ)
  /-- Position `p` acts for the movement and takes responsibility for it. -/
  | responsible (v : Visit κ) (p : Position)
  /-- The host received contradictory evidence about the movement. -/
  | contradiction (v : Visit κ)
  /-- The outcome of a control-transfer decision for the movement and position `p`. -/
  | transfer (v : Visit κ) (p : Position) (d : Transfer)
  /-- The external judgment that competent authority resolved the contradictions about the
  movement. -/
  | resolved (v : Visit κ)
  /-- The controller's list of relevant movements. -/
  | reconcile (movements : List (Visit κ))
  /-- A proposed grant for the movement on its physical runway. -/
  | request (v : Visit κ)
  /-- The ledger records a grant for the movement. -/
  | grant (v : Visit κ)
  /-- The ledger records the end of the movement's grant. -/
  | release (v : Visit κ)
  deriving DecidableEq, Repr

inductive Status where
  | recovered | pending | unknown | closed | lost
  deriving DecidableEq, Repr

def Status.code : Status → UInt64
  | .recovered => 1
  | .pending => 2
  | .unknown => 3
  | .closed => 4
  | .lost => 5

/-- The reply to a proposed grant: the authority status, the exclusion test of open duties, and
the ledger's test of recorded grants. -/
structure Reply where
  authority : Status
  free : Bool
  unheld : Bool
  deriving DecidableEq, Repr

def Reply.granted (r : Reply) : Bool := r.authority == .recovered && r.free && r.unheld

variable {κ : Type}

def Transition : Event κ → Prop
  | .service _ => True
  | _ => False

def IsCondition : Event κ → Prop
  | .condition _ => True
  | _ => False

def IsReconcile : Event κ → Prop
  | .reconcile _ => True
  | _ => False

/-- An event of the record that names the movement: issued-movement evidence, a report, a
position determination, a responsibility, a contradiction, a control-transfer decision, or a
resolution.  Requests and the ledger's records do not name it. -/
def Names (v : Visit κ) : Event κ → Prop
  | .move e => e.visit = v
  | .note w _ => w = v
  | .located w => w = v
  | .responsible w _ => w = v
  | .contradiction w => w = v
  | .transfer w _ _ => w = v
  | .resolved w => w = v
  | _ => False

/-- An issued-movement event or a report about the movement. -/
def Observes (v : Visit κ) : Event κ → Prop
  | .move e => e.visit = v
  | .note w _ => w = v
  | _ => False

/-- A control-transfer decision about the movement. -/
def TransferOf (v : Visit κ) : Event κ → Prop
  | .transfer w _ _ => w = v
  | _ => False

/-- An effective control transfer of the movement. -/
def EffectiveOf (v : Visit κ) : Event κ → Prop
  | .transfer w _ .effective => w = v
  | _ => False

/-- A proposal, a withheld endorsement, a withdrawal, an instruction, or a cancellation: a
fact that the tower's own transmissions and coordination record, which no observation
reports. -/
def TowerFact (f : Fact) : Prop :=
  f = .proposed ∨ f = .withheld ∨ f = .withdrawn ∨ f = .issued ∨ f = .cancel

def Opens (v : Visit κ) (e : Event κ) : Prop :=
  e = .move ⟨v, .issued⟩ ∨ e = .move ⟨v, .entered⟩

/-- The evidence of the issued-movement model, in order. -/
def moves : List (Event κ) → List (Issued.Event κ) :=
  List.filterMap fun
    | .move e => some e
    | _ => none

/-! Service. -/

/-- The latest transition is a restoration. -/
def ServiceOn (h : List (Event κ)) : Prop :=
  ∃ b a, h = b ++ .service .restored :: a ∧ ∀ e ∈ a, ¬ Transition e

/-- The latest transition is a loss of service. -/
def Lost (h : List (Event κ)) : Prop :=
  ∃ b a, h = b ++ .service .lost :: a ∧ ∀ e ∈ a, ¬ Transition e

/-! Duties and occupancy. -/

/-- `seg` is a stretch of `rest` with no transition, during which tower service operates.
`start` holds the events before `rest`. -/
def Stretch (start rest seg : List (Event κ)) : Prop :=
  ∃ r₁ r₂, rest = r₁ ++ seg ++ r₂ ∧ (∀ e ∈ seg, ¬ Transition e) ∧ ServiceOn (start ++ r₁)

/-- The duty that `x` opened is released in `rest`: within one stretch of tower service, an
observed clear and then a completion report, or, for an issue of a movement never observed to
enter, a cancellation, the crew's acknowledgment, a verified stop short, and a stop report. -/
def Released (h before : List (Event κ)) (v : Visit κ) (x : Event κ) (rest : List (Event κ)) :
    Prop :=
  ∃ seg, Stretch (before ++ [x]) rest seg ∧
    (Issued.Cleared v (moves seg) ∨
      (x = .move ⟨v, .issued⟩ ∧ Event.move ⟨v, .entered⟩ ∉ h ∧ Issued.StoppedShort v (moves seg)))

/-- The latest issue or entry of the movement opened a duty that no release followed. -/
def Obligated (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ before x rest, h = before ++ x :: rest ∧ Opens v x ∧ (∀ y ∈ rest, ¬ Opens v y) ∧
    ¬ Released h before v x rest

/-- An observed entry of the movement with no observed clear after it. -/
def Occupying (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b a, h = b ++ .move ⟨v, .entered⟩ :: a ∧ Event.move ⟨v, .clear⟩ ∉ a

/-- The exclusion test fails: a movement on the physical runway has an open duty. -/
def Occupied (h : List (Event κ)) (r : Runway) : Prop :=
  ∃ v : Visit κ, v.runway = r ∧ Obligated h v

/-! Control of a movement. -/

/-- The latest control-transfer decision about the movement is uncertain. -/
def Uncertain (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b p a, h = b ++ .transfer v p .uncertain :: a ∧ ∀ e ∈ a, ¬ TransferOf v e

/-- Position `p` controls the movement: the latest control-transfer decision about it is not
uncertain, and either the latest effective transfer names `p`, or there is none and `p` is the
issuing position. -/
def Controls (h : List (Event κ)) (v : Visit κ) (p : Position) : Prop :=
  ¬ Uncertain h v ∧
    ((∃ b a, h = b ++ .transfer v p .effective :: a ∧ ∀ e ∈ a, ¬ EffectiveOf v e) ∨
      ((∀ e ∈ h, ¬ EffectiveOf v e) ∧ p = v.movement.issuer))

/-! Position evidence and responsibility. -/

/-- A position determination of the movement in the current period, with no later condition
change and no later issued-movement event or report about the movement. -/
def Located (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b a, h = b ++ .located v :: a ∧ ServiceOn b ∧
    ∀ e ∈ a, ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ Observes v e

/-- The position that controlled the movement took responsibility for it in the current period,
with no later condition change and no later control-transfer decision about it. -/
def Responsible (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b p a, h = b ++ .responsible v p :: a ∧ ServiceOn b ∧ Controls b v p ∧
    ∀ e ∈ a, ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ TransferOf v e

/-! Contradictions. -/

/-- Contradictory evidence about the movement, or a responsibility taken by a position that
does not control it. -/
def Contradicts (b : List (Event κ)) (v : Visit κ) : Event κ → Prop
  | .contradiction w => w = v
  | .responsible w p => w = v ∧ ¬ Controls b v p
  | _ => False

/-- Fresh positive evidence on the record `a` after a resolution, with `b` the events up to and
including the resolution: a position determination of the movement and a responsibility taken by
the position that controls it. -/
def Settles (b a : List (Event κ)) (v : Visit κ) : Prop :=
  Event.located v ∈ a ∧ ∃ a₁ p a₂, a = a₁ ++ .responsible v p :: a₂ ∧ Controls (b ++ a₁) v p

/-- The record `a` after the events `pre` holds a resolution of the movement's contradictions
and fresh positive evidence after it. -/
def ResolvedIn (pre a : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ a₁ a₂, a = a₁ ++ .resolved v :: a₂ ∧ Settles (pre ++ a₁ ++ [.resolved v]) a₂ v

/-- A contradiction about the movement that no resolution followed by fresh positive evidence
settled. -/
def Conflicted (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b x a, h = b ++ x :: a ∧ Contradicts b v x ∧ ¬ ResolvedIn (b ++ [x]) a v

/-- Some movement is conflicted or its control is uncertain. -/
def Disputed (h : List (Event κ)) : Prop :=
  ∃ v, Conflicted h v ∨ Uncertain h v

/-! The grant ledger. -/

/-- The ledger recorded a grant for the movement and no release after it. -/
def ActiveGrant (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ b a, h = b ++ .grant v :: a ∧ Event.release v ∉ a

/-- The ledger holds a grant on the physical runway. -/
def Held (h : List (Event κ)) (r : Runway) : Prop :=
  ∃ v : Visit κ, v.runway = r ∧ ActiveGrant h v

/-! Relevance and reconciliation. -/

/-- Some event names the movement. -/
def Seen (h : List (Event κ)) (v : Visit κ) : Prop :=
  ∃ e ∈ h, Names v e

/-- A movement is relevant when it has an open duty, when any event of the record named it, or
when the ledger holds a grant for it.  The event that opened a duty names its movement, so the
first case is part of the second.  No event retires a named movement; the ledger's release ends
the relevance of a movement that only the ledger knew. -/
def Relevant (h : List (Event κ)) (v : Visit κ) : Prop :=
  Obligated h v ∨ Seen h v ∨ ActiveGrant h v

/-- The movement has fresh position evidence, a responsibility taken by the position that
controls it, and no unresolved contradiction. -/
def Ready (b : List (Event κ)) (v : Visit κ) : Prop :=
  Located b v ∧ Responsible b v ∧ ¬ Conflicted b v

/-- A reconciliation with this list succeeds after the events `b`: service operates, the list
names every relevant movement, and every listed movement is ready. -/
def Qualifies (b : List (Event κ)) (m : List (Visit κ)) : Prop :=
  ServiceOn b ∧ (∀ v, Relevant b v → v ∈ m) ∧ ∀ v ∈ m, Ready b v

/-- The movement is known to a reconciliation with the list `m`, with `since` the events after
it: the list names it or the tower issued an instruction for it since. -/
def Known (m : List (Visit κ)) (since : List (Event κ)) (v : Visit κ) : Prop :=
  v ∈ m ∨ Event.move ⟨v, .issued⟩ ∈ since

/-- An event after a reconciliation with the list `m` that invalidates the evidence on which the
reconciliation relied, with `pre` the events before the event and `since` the events between
the reconciliation and the event: a transition, a condition change, a later reconciliation,
contradictory evidence, a control-transfer decision, a report about any movement, a
responsibility taken by a position that does not control the movement or for a movement unknown
to the reconciliation, or a sighting of a movement unknown to the reconciliation, which is an
issued-movement observation, a position determination, or a resolution that names it.  A fact of the tower's own transmissions, a scan,
a proposed grant, and the ledger's records invalidate nothing. -/
def Invalidates (pre since : List (Event κ)) (m : List (Visit κ)) : Event κ → Prop
  | .service _ => True
  | .condition _ => True
  | .reconcile _ => True
  | .contradiction _ => True
  | .transfer _ _ _ => True
  | .note _ _ => True
  | .responsible v p => ¬ Controls pre v p ∨ ¬ Known m since v
  | .move x => ¬ TowerFact x.fact ∧ ¬ Known m since x.visit
  | .located v => ¬ Known m since v
  | .resolved v => ¬ Known m since v
  | .scan => False
  | .request _ => False
  | .grant _ => False
  | .release _ => False

/-- The latest reconciliation succeeded, and no later event invalidated it. -/
def Recovered (h : List (Event κ)) : Prop :=
  ∃ b m a, h = b ++ .reconcile m :: a ∧ Qualifies b m ∧
    ∀ a₁ e a₂, a = a₁ ++ e :: a₂ → ¬ Invalidates (b ++ .reconcile m :: a₁) a₁ m e

/-- The specification's authority status. -/
def Holds (h : List (Event κ)) : Status → Prop
  | .recovered => Recovered h
  | .pending => ServiceOn h ∧ ¬ Recovered h ∧ ¬ Disputed h
  | .unknown => ServiceOn h ∧ ¬ Recovered h ∧ Disputed h
  | .closed => ¬ ServiceOn h ∧ ¬ Lost h
  | .lost => Lost h

/-- A proposed grant for the movement passes: the recovered authority, the exclusion test of
open duties on its runway, and the ledger's test of grants on its runway. -/
def Grant (h : List (Event κ)) (v : Visit κ) : Prop :=
  Recovered h ∧ ¬ Occupied h v.runway ∧ ¬ Held h v.runway

/-- The number of requests in a history, which indexes the next reply. -/
def requests (h : List (Event κ)) : Nat :=
  (h.filter fun | .request _ => true | _ => false).length

/-! Input conditions. -/

/-- The host records a grant in the ledger only directly after a proposed grant for the same
movement that passed.  The condition holds of every prefix of a history that meets it. -/
def GrantsFollow (h : List (Event κ)) : Prop :=
  ∀ b v a, h = b ++ .grant v :: a → ∃ b', b = b' ++ [.request v] ∧ Grant b' v

/-- In addition, the host records a grant directly after every proposed grant that passed.  A
host meets it when it proposes to this model only grants that the shared authority already
passed and acts on every proposed grant that passes. -/
def GrantsRecorded (h : List (Event κ)) : Prop :=
  GrantsFollow h ∧ ∀ b v a, h = b ++ .request v :: a → Grant b v → ∃ a', a = .grant v :: a'

/-- The record contains every movement of the supplied traffic: some event names each. -/
def RecordComplete (traffic : List (Visit κ)) (h : List (Event κ)) : Prop :=
  ∀ v ∈ traffic, ∃ e ∈ h, Names v e

/-! Decision procedures for the tests. -/

/-- The movement that an event names. -/
def Event.named? : Event κ → Option (Visit κ)
  | .move e => some e.visit
  | .note w _ => some w
  | .located w => some w
  | .responsible w _ => some w
  | .contradiction w => some w
  | .transfer w _ _ => some w
  | .resolved w => some w
  | _ => none

/-- Every movement that the history names. -/
def named (h : List (Event κ)) : List (Visit κ) := h.filterMap Event.named?

/-- Every movement for which the ledger recorded a grant. -/
def granted (h : List (Event κ)) : List (Visit κ) :=
  h.filterMap fun | .grant v => some v | _ => none

theorem names_iff {v : Visit κ} {e : Event κ} : Names v e ↔ e.named? = some v := by
  cases e <;> simp [Names, Event.named?]

theorem names_named {h : List (Event κ)} {v : Visit κ} {e : Event κ} (mem : e ∈ h)
    (names : Names v e) : v ∈ named h :=
  List.mem_filterMap.mpr ⟨e, mem, names_iff.mp names⟩

theorem opens_names {v : Visit κ} {e : Event κ} (o : Opens v e) : Names v e := by
  rcases o with rfl | rfl <;> rfl

theorem contradicts_names {b : List (Event κ)} {v : Visit κ} {e : Event κ}
    (c : Contradicts b v e) : Names v e := by
  cases e <;> simp_all [Contradicts, Names]

theorem obligated_named {h : List (Event κ)} {v : Visit κ} (o : Obligated h v) :
    v ∈ named h := by
  obtain ⟨b, x, rest, rfl, op, _⟩ := o
  exact names_named (by simp) (opens_names op)

theorem seen_named {h : List (Event κ)} {v : Visit κ} (u : Seen h v) : v ∈ named h := by
  obtain ⟨e, mem, n⟩ := u
  exact names_named mem n

theorem conflicted_named {h : List (Event κ)} {v : Visit κ} (c : Conflicted h v) :
    v ∈ named h := by
  obtain ⟨b, x, a, rfl, con, _⟩ := c
  exact names_named (by simp) (contradicts_names con)

theorem uncertain_named {h : List (Event κ)} {v : Visit κ} (u : Uncertain h v) :
    v ∈ named h := by
  obtain ⟨b, p, a, rfl, _⟩ := u
  exact names_named (e := .transfer v p .uncertain) (by simp) rfl

theorem active_granted {h : List (Event κ)} {v : Visit κ} (g : ActiveGrant h v) :
    v ∈ granted h := by
  obtain ⟨b, a, rfl, _⟩ := g
  exact List.mem_filterMap.mpr ⟨.grant v, by simp, rfl⟩

theorem relevant_named {h : List (Event κ)} {v : Visit κ} (r : Relevant h v) :
    v ∈ named h ++ granted h := by
  rcases r with o | u | g
  · exact List.mem_append_left _ (obligated_named o)
  · exact List.mem_append_left _ (seen_named u)
  · exact List.mem_append_right _ (active_granted g)

/-- Every way to write a list as `l₁ ++ l₂`. -/
def cuts {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: t => ([], a :: t) :: (cuts t).map fun c => (a :: c.1, c.2)

theorem mem_cuts {α : Type} {l : List α} {c : List α × List α} :
    c ∈ cuts l ↔ l = c.1 ++ c.2 := by
  induction l generalizing c with
  | nil =>
    obtain ⟨x, y⟩ := c
    simp only [cuts, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      rfl
    · intro eq
      exact List.append_eq_nil_iff.mp eq.symm
  | cons a t ih =>
    obtain ⟨x, y⟩ := c
    simp only [cuts, List.mem_cons, List.mem_map]
    constructor
    · rintro (eq | ⟨⟨x', y'⟩, mem, eq⟩)
      · cases eq
        rfl
      · cases eq
        simp [ih.mp mem]
    · intro eq
      cases x with
      | nil =>
        simp only [List.nil_append] at eq
        exact .inl (by rw [eq])
      | cons b x =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, eq⟩ := eq
        exact .inr ⟨(x, y), ih.mpr eq, rfl⟩

theorem exists_split_iff {α : Type} {h : List α} {P : List α → α → List α → Prop} :
    (∃ b x a, h = b ++ x :: a ∧ P b x a) ↔ ∃ s ∈ Issued.splits h, P s.1 s.2.1 s.2.2 := by
  constructor
  · rintro ⟨b, x, a, eq, p⟩
    exact ⟨(b, x, a), Issued.mem_splits.mpr eq, p⟩
  · rintro ⟨⟨b, x, a⟩, mem, p⟩
    exact ⟨b, x, a, Issued.mem_splits.mp mem, p⟩

theorem exists_split_at_iff {α : Type} {h : List α} {c : α} {P : List α → List α → Prop} :
    (∃ b a, h = b ++ c :: a ∧ P b a) ↔ ∃ s ∈ Issued.splits h, s.2.1 = c ∧ P s.1 s.2.2 := by
  constructor
  · rintro ⟨b, a, eq, p⟩
    exact ⟨(b, c, a), Issued.mem_splits.mpr eq, rfl, p⟩
  · rintro ⟨⟨b, x, a⟩, mem, rfl, p⟩
    exact ⟨b, a, Issued.mem_splits.mp mem, p⟩

/-- A split at an event of a family indexed by `β`. -/
theorem exists_split_of_iff {α β : Type} {h : List α} {f : β → α} {P : List α → β → List α → Prop} :
    (∃ b y a, h = b ++ f y :: a ∧ P b y a) ↔
      ∃ s ∈ Issued.splits h, ∃ y, s.2.1 = f y ∧ P s.1 y s.2.2 := by
  constructor
  · rintro ⟨b, y, a, eq, p⟩
    exact ⟨(b, f y, a), Issued.mem_splits.mpr eq, y, rfl, p⟩
  · rintro ⟨⟨b, x, a⟩, mem, y, rfl, p⟩
    exact ⟨b, y, a, Issued.mem_splits.mp mem, p⟩

theorem forall_split_iff {α : Type} {a : List α} {P : List α → α → Prop} :
    (∀ a₁ e a₂, a = a₁ ++ e :: a₂ → P a₁ e) ↔ ∀ s ∈ Issued.splits a, P s.1 s.2.1 := by
  constructor
  · rintro all ⟨a₁, e, a₂⟩ mem
    exact all a₁ e a₂ (Issued.mem_splits.mp mem)
  · intro all a₁ e a₂ eq
    exact all (a₁, e, a₂) (Issued.mem_splits.mpr eq)

theorem exists_stretch_iff {start rest : List (Event κ)} {P : List (Event κ) → Prop} :
    (∃ seg, Stretch start rest seg ∧ P seg) ↔
      ∃ c ∈ cuts rest, ∃ d ∈ cuts c.2, (∀ e ∈ d.1, ¬ Transition e) ∧ ServiceOn (start ++ c.1) ∧
        P d.1 := by
  constructor
  · rintro ⟨seg, ⟨r₁, r₂, eq, tf, on⟩, p⟩
    refine ⟨(r₁, seg ++ r₂), mem_cuts.mpr (by rw [eq, List.append_assoc]), (seg, r₂),
      mem_cuts.mpr rfl, tf, on, p⟩
  · rintro ⟨⟨r₁, rest'⟩, c, ⟨seg, r₂⟩, d, tf, on, p⟩
    rw [mem_cuts] at c d
    refine ⟨seg, ⟨r₁, r₂, ?_, tf, on⟩, p⟩
    rw [c, d, List.append_assoc]

theorem occupied_iff {h : List (Event κ)} {r : Runway} :
    Occupied h r ↔ ∃ v ∈ named h, v.runway = r ∧ Obligated h v :=
  ⟨fun ⟨v, run, o⟩ => ⟨v, obligated_named o, run, o⟩, fun ⟨v, _, run, o⟩ => ⟨v, run, o⟩⟩

theorem held_iff {h : List (Event κ)} {r : Runway} :
    Held h r ↔ ∃ v ∈ granted h, v.runway = r ∧ ActiveGrant h v :=
  ⟨fun ⟨v, run, g⟩ => ⟨v, active_granted g, run, g⟩, fun ⟨v, _, run, g⟩ => ⟨v, run, g⟩⟩

theorem disputed_iff {h : List (Event κ)} :
    Disputed h ↔ ∃ v ∈ named h, Conflicted h v ∨ Uncertain h v :=
  ⟨fun ⟨v, d⟩ => ⟨v, d.elim conflicted_named uncertain_named, d⟩, fun ⟨v, _, d⟩ => ⟨v, d⟩⟩

theorem qualifies_iff {b : List (Event κ)} {m : List (Visit κ)} :
    Qualifies b m ↔ ServiceOn b ∧ (∀ v ∈ named b ++ granted b, Relevant b v → v ∈ m) ∧
      ∀ v ∈ m, Ready b v := by
  unfold Qualifies
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun all v _ r => all v r, fun all v r => all v (relevant_named r) r⟩

/-- An existential over the parameter of an event family, decided through a selector. -/
theorem exists_sel_iff {α β : Type} {f : β → α} {g : α → Option β}
    (hg : ∀ x y, g x = some y ↔ x = f y) {x : α} {P : β → Prop} :
    (∃ y, x = f y ∧ P y) ↔ ∃ y ∈ (g x).toList, P y := by
  constructor
  · rintro ⟨y, rfl, p⟩
    exact ⟨y, by simp [(hg (f y) y).mpr rfl], p⟩
  · rintro ⟨y, mem, p⟩
    exact ⟨y, (hg x y).mp (by simpa using mem), p⟩

instance (e : Event κ) : Decidable (Transition e) := by
  cases e <;> unfold Transition <;> infer_instance

instance (e : Event κ) : Decidable (IsCondition e) := by
  cases e <;> unfold IsCondition <;> infer_instance

instance (e : Event κ) : Decidable (IsReconcile e) := by
  cases e <;> unfold IsReconcile <;> infer_instance

instance (f : Fact) : Decidable (TowerFact f) := by
  unfold TowerFact
  infer_instance

/-- The list of a reconciliation. -/
def Event.reconcile? : Event κ → Option (List (Visit κ))
  | .reconcile m => some m
  | _ => none

theorem reconcile?_iff (x : Event κ) (m : List (Visit κ)) :
    x.reconcile? = some m ↔ x = .reconcile m := by
  cases x <;> simp [Event.reconcile?]

variable [DecidableEq κ]

/-- The position of an uncertain control-transfer decision about the movement. -/
def Event.uncertainFor? (v : Visit κ) : Event κ → Option Position
  | .transfer w p .uncertain => if w = v then some p else none
  | _ => none

/-- The position that takes responsibility for the movement. -/
def Event.responsibleFor? (v : Visit κ) : Event κ → Option Position
  | .responsible w p => if w = v then some p else none
  | _ => none

theorem uncertainFor?_iff (v : Visit κ) (x : Event κ) (p : Position) :
    x.uncertainFor? v = some p ↔ x = .transfer v p .uncertain := by
  cases x with
  | transfer w q d =>
    cases d <;> by_cases same : w = v <;> simp [Event.uncertainFor?, same, eq_comm] <;>
      exact fun e => absurd e.symm same
  | _ => simp [Event.uncertainFor?]

theorem responsibleFor?_iff (v : Visit κ) (x : Event κ) (p : Position) :
    x.responsibleFor? v = some p ↔ x = .responsible v p := by
  cases x with
  | responsible w q =>
    by_cases same : w = v <;> simp [Event.responsibleFor?, same, eq_comm] <;>
      exact fun e => absurd e.symm same
  | _ => simp [Event.responsibleFor?]

instance (v : Visit κ) (e : Event κ) : Decidable (Names v e) :=
  decidable_of_iff _ names_iff.symm

instance (v : Visit κ) (e : Event κ) : Decidable (Observes v e) := by
  cases e <;> unfold Observes <;> infer_instance

instance (v : Visit κ) (e : Event κ) : Decidable (TransferOf v e) := by
  cases e <;> unfold TransferOf <;> infer_instance

instance (v : Visit κ) (e : Event κ) : Decidable (EffectiveOf v e) := by
  cases e with
  | transfer w p d => cases d <;> unfold EffectiveOf <;> infer_instance
  | _ => unfold EffectiveOf; infer_instance

instance (v : Visit κ) (e : Event κ) : Decidable (Opens v e) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (h : List (Event κ)) : Decidable (ServiceOn h) :=
  decidable_of_iff _ exists_split_at_iff.symm

instance (h : List (Event κ)) : Decidable (Lost h) :=
  decidable_of_iff _ exists_split_at_iff.symm

instance (h before : List (Event κ)) (v : Visit κ) (x : Event κ) (rest : List (Event κ)) :
    Decidable (Released h before v x rest) :=
  decidable_of_iff _ exists_stretch_iff.symm

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Obligated h v) :=
  decidable_of_iff _ exists_split_iff.symm

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Occupying h v) :=
  decidable_of_iff _ exists_split_at_iff.symm

instance (h : List (Event κ)) (r : Runway) : Decidable (Occupied h r) :=
  decidable_of_iff _ occupied_iff.symm

theorem uncertain_iff {h : List (Event κ)} {v : Visit κ} :
    Uncertain h v ↔ ∃ s ∈ Issued.splits h, ∃ p ∈ (s.2.1.uncertainFor? v).toList,
      ∀ e ∈ s.2.2, ¬ TransferOf v e := by
  unfold Uncertain
  rw [exists_split_of_iff (f := fun p => Event.transfer v p .uncertain)
    (P := fun _ _ a => ∀ e ∈ a, ¬ TransferOf v e)]
  exact exists_congr fun s => and_congr_right fun _ => exists_sel_iff (uncertainFor?_iff v)

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Uncertain h v) :=
  decidable_of_iff _ uncertain_iff.symm

instance (h : List (Event κ)) (v : Visit κ) (p : Position) : Decidable (Controls h v p) := by
  unfold Controls
  exact @instDecidableAnd _ _ _ (@instDecidableOr _ _
    (decidable_of_iff _ exists_split_at_iff.symm) _)

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Located h v) :=
  decidable_of_iff _ exists_split_at_iff.symm

theorem responsible_iff {h : List (Event κ)} {v : Visit κ} :
    Responsible h v ↔ ∃ s ∈ Issued.splits h, ∃ p ∈ (s.2.1.responsibleFor? v).toList,
      ServiceOn s.1 ∧ Controls s.1 v p ∧
        ∀ e ∈ s.2.2, ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ TransferOf v e := by
  unfold Responsible
  rw [exists_split_of_iff (f := fun p => Event.responsible v p)
    (P := fun b p a => ServiceOn b ∧ Controls b v p ∧
      ∀ e ∈ a, ¬ Transition e ∧ ¬ IsCondition e ∧ ¬ TransferOf v e)]
  exact exists_congr fun s => and_congr_right fun _ => exists_sel_iff (responsibleFor?_iff v)

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Responsible h v) :=
  decidable_of_iff _ responsible_iff.symm

instance (b : List (Event κ)) (v : Visit κ) (e : Event κ) : Decidable (Contradicts b v e) := by
  cases e <;> unfold Contradicts <;> infer_instance

theorem settles_iff {b a : List (Event κ)} {v : Visit κ} :
    Settles b a v ↔ Event.located v ∈ a ∧ ∃ s ∈ Issued.splits a,
      ∃ p ∈ (s.2.1.responsibleFor? v).toList, Controls (b ++ s.1) v p := by
  unfold Settles
  rw [exists_split_of_iff (f := fun p => Event.responsible v p)
    (P := fun a₁ p _ => Controls (b ++ a₁) v p)]
  exact and_congr_right fun _ =>
    exists_congr fun s => and_congr_right fun _ => exists_sel_iff (responsibleFor?_iff v)

instance (b a : List (Event κ)) (v : Visit κ) : Decidable (Settles b a v) :=
  decidable_of_iff _ settles_iff.symm

instance (pre a : List (Event κ)) (v : Visit κ) : Decidable (ResolvedIn pre a v) :=
  decidable_of_iff _ exists_split_at_iff.symm

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Conflicted h v) :=
  decidable_of_iff _ exists_split_iff.symm

instance (h : List (Event κ)) : Decidable (Disputed h) :=
  decidable_of_iff _ disputed_iff.symm

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Seen h v) :=
  inferInstanceAs (Decidable (∃ e ∈ h, Names v e))

instance (h : List (Event κ)) (v : Visit κ) : Decidable (ActiveGrant h v) :=
  decidable_of_iff _ exists_split_at_iff.symm

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Relevant h v) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (b : List (Event κ)) (v : Visit κ) : Decidable (Ready b v) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (b : List (Event κ)) (m : List (Visit κ)) : Decidable (Qualifies b m) :=
  decidable_of_iff _ qualifies_iff.symm

instance (m : List (Visit κ)) (since : List (Event κ)) (v : Visit κ) :
    Decidable (Known m since v) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (pre since : List (Event κ)) (m : List (Visit κ)) (e : Event κ) :
    Decidable (Invalidates pre since m e) := by
  cases e <;> unfold Invalidates <;> infer_instance

omit [DecidableEq κ] in
theorem recovered_iff {h : List (Event κ)} :
    Recovered h ↔ ∃ s ∈ Issued.splits h, ∃ m ∈ s.2.1.reconcile?.toList, Qualifies s.1 m ∧
      ∀ t ∈ Issued.splits s.2.2, ¬ Invalidates (s.1 ++ .reconcile m :: t.1) t.1 m t.2.1 := by
  unfold Recovered
  rw [exists_split_of_iff (f := fun m => Event.reconcile m)
    (P := fun b m a => Qualifies b m ∧
      ∀ a₁ e a₂, a = a₁ ++ e :: a₂ → ¬ Invalidates (b ++ .reconcile m :: a₁) a₁ m e)]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [exists_sel_iff reconcile?_iff]
  exact exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ =>
    forall_split_iff (P := fun a₁ e => ¬ Invalidates (s.1 ++ .reconcile m :: a₁) a₁ m e)

instance (h : List (Event κ)) : Decidable (Recovered h) :=
  decidable_of_iff _ recovered_iff.symm

instance (h : List (Event κ)) : (st : Status) → Decidable (Holds h st)
  | .recovered => inferInstanceAs (Decidable (Recovered h))
  | .pending => inferInstanceAs (Decidable (ServiceOn h ∧ ¬ Recovered h ∧ ¬ Disputed h))
  | .unknown => inferInstanceAs (Decidable (ServiceOn h ∧ ¬ Recovered h ∧ Disputed h))
  | .closed => inferInstanceAs (Decidable (¬ ServiceOn h ∧ ¬ Lost h))
  | .lost => inferInstanceAs (Decidable (Lost h))

instance (h : List (Event κ)) (r : Runway) : Decidable (Held h r) :=
  decidable_of_iff _ held_iff.symm

instance (h : List (Event κ)) (v : Visit κ) : Decidable (Grant h v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The movement of a ledger grant. -/
def Event.grant? : Event κ → Option (Visit κ)
  | .grant v => some v
  | _ => none

omit [DecidableEq κ] in
theorem exists_snoc_iff {α : Type} {b : List α} {x : α} {P : List α → Prop} :
    (∃ b', b = b' ++ [x] ∧ P b') ↔ b.getLast? = some x ∧ P b.dropLast := by
  constructor
  · rintro ⟨b', rfl, p⟩
    simp [p]
  · rintro ⟨last, p⟩
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨ys, rfl, by simpa using p⟩

/-- The movement of a proposed grant. -/
def Event.request? : Event κ → Option (Visit κ)
  | .request v => some v
  | _ => none

omit [DecidableEq κ] in
theorem grantsRecorded_iff {h : List (Event κ)} :
    GrantsRecorded h ↔ (∀ s ∈ Issued.splits h, ∀ v ∈ s.2.1.grant?.toList,
      s.1.getLast? = some (.request v) ∧ Grant s.1.dropLast v) ∧
      ∀ s ∈ Issued.splits h, ∀ v ∈ s.2.1.request?.toList, Grant s.1 v →
        s.2.2.head? = some (.grant v) := by
  refine and_congr ⟨fun g s mem v vm => ?_, fun g b v a eq => ?_⟩
    ⟨fun g s mem v vm gr => ?_, fun g b v a eq gr => ?_⟩
  · obtain ⟨b, x, a⟩ := s
    cases x <;> simp [Event.grant?] at vm
    subst vm
    exact exists_snoc_iff.mp (g b _ a (Issued.mem_splits.mp mem))
  · exact exists_snoc_iff.mpr
      (g (b, .grant v, a) (Issued.mem_splits.mpr eq) v (by simp [Event.grant?]))
  · obtain ⟨b, x, a⟩ := s
    cases x <;> simp [Event.request?] at vm
    subst vm
    obtain ⟨a', rfl⟩ := g b _ a (Issued.mem_splits.mp mem) gr
    rfl
  · have := g (b, .request v, a) (Issued.mem_splits.mpr eq) v (by simp [Event.request?]) gr
    cases a with
    | nil => cases this
    | cons y a' =>
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨a', by rw [this]⟩

instance (h : List (Event κ)) : Decidable (GrantsRecorded h) :=
  decidable_of_iff _ grantsRecorded_iff.symm

end Demos.ATC.Tower
