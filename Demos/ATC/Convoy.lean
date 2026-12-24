module

public import Demos.ATC.IssuedSpec

@[expose] public section

/-! Vehicles, equipment, and personnel on runways, and the members of a convoy, under
[JO 7110.65BB Change 3](https://www.faa.gov/air_traffic/publications/atpubs/atc_html/index.html)
3-7-2(d), (e), and (f), 3-1-5(a) and (b), and 10-1-6(a), stated over the complete chronological
record of each member visit.  The model assesses records for research.  It issues no instruction,
and no result authorizes one.

A member visit is one presence of one participant at one point on one physical runway.  Its
binding (`Binding`) is immutable: the issued-movement visit of the project's earlier model, whose
key the host never reuses, and whether the participant's route crossed another runway before this
one.  A return to a runway is a new visit.  An instruction to a group is recorded once for each
addressed visit, so following traffic has only the authority recorded on its own visit.  The
host records a closure or reopening of a runway in the record of every visit on that runway when
it occurs, starts the record of a later visit with the runway's closure if it is in force, and
records a fact about a participant only in that participant's visit.  An emergency site or access
route on a runway is a participant of its own, with a visit whose record alone holds the site's
activation and closure.  Its activation requires positive evidence of vehicles, equipment, or
personnel on that runway.  An emergency alert without that evidence is an emergency call, and the
host lists the roster as incomplete while evidence of occupancy is missing.  An entry without an
instruction belongs to a visit whose issuer is the position responsible for the participant.

The record of a visit holds three kinds of fact.  Observations are what the host saw, heard, or
determined: transmissions addressed to the participant, positions, the runway's status, the
agreements in force (`loa`, `rsaLoa`), and the host's determinations of the previous crossing and
of intersecting coverage (`prior`, `cover`, `restrict`).  Proposals are recorded and change
nothing.  Reconciliations are the two reports of the project's release
paths, a completion report and a stop report, which count only after the matching evidence.

The criteria, each a predicate on the record of one visit:

* Known occupancy (3-1-5(b), `Occupies`): an observed entry onto the runway with no later
  verified observation that the participant is clear of it, whatever authorized the entry, or an
  active emergency site or access route on the runway, which only an explicit closure ends.
* Project duty (`Unresolved`): the duty of the earlier issued-movement model, `Issued.Open`,
  over the projected facts.  A crossing instruction for this runway transmitted to the
  participant, or an observed entry, opens it.  It closes after a verified clear observation
  followed by the completion report, or, when the participant has not entered, after an
  acknowledged cancellation, a verified stop short, and the stop report.  A stop transmission, an
  emergency call, another vehicle's response, or a leader's completion is not evidence of this
  member clearing.
* Authorization at an entry (3-7-2(d), (e), (f), `Authorized`): a crossing instruction for this
  runway, transmitted after the participant crossed its previous runway when it had one, with no
  later cancellation, stop transmission, or clear observation; an authorization to conduct
  runway operations on this runway until its explicit end; a closure of this runway together with
  a letter of agreement that covers operations on it; or the host's determination that the
  participant's current work authorization on a named intersecting runway covers this crossing,
  until a restriction, the end of that work, or a newer determination.  An entry without any of
  these is a conflict (`Conflict`), and no later fact authorizes it.  A crossing instruction
  transmitted before the previous runway was crossed is premature and authorizes nothing.
* Runway safety area (3-1-5(a)): presence in the safety area of this runway is permitted while a
  letter of agreement covers that area and two-way communication holds.  Permitted presence is
  not occupancy of the runway.  An entry into the area without both is a conflict of its own
  (`AreaConflict`), which no later fact permits.
* Project unresolved-member criterion (`Outstanding`): an open project duty, an active
  authorization to be on the runway (runway operations, a closure with its agreement, or
  intersecting coverage), or unpermitted presence in the safety area at present.  An entry's
  occupancy implies the participant's open duty, so known occupancy outside the criterion comes
  only from emergency sites, and the criterion adds duties, authorizations, and safety-area
  presence without occupancy.  A conflicting grant needs both a free runway and no outstanding
  participant.

A runway is open unless the record holds its explicit closure, a crossing instruction is transit and
never an authorization for runway operations, and a closure, a letter of agreement, an instruction,
an authorization, or its end that names another runway has no effect on this visit.  A stop
transmission is an instruction to stop movement.  It suspends the crossing instruction: the
instruction's authority ends, and only a later crossing instruction that is not premature, which
opens the project duty again, restores transit authority.  A stop transmission is no evidence of
release from any outstanding authorization, of a safe entry, or of a completed movement.  An
authorization for runway operations, a closure with its agreement, and intersecting coverage end
only by their explicit end, reopening, restriction, or the end of the covering work, and remain
barriers to a conflicting grant until then.  Emergency handling grants no exception: a responding
vehicle needs its own authority, and an emergency site stays active until its explicit closure.  The
duties of 10-1-6(b), to monitor responding vehicles when workload permits and to furnish
available information when needed, lie outside these criteria, as do access routes off the runways,
arrival timing, the issuance of crossings, controller assignments, departures, and emergency
discretion.

The host supplies each visit's facts in the order of the events and establishes that the record
is complete up to its last fact, so the absence of a fact from a complete record means that the
event did not occur.  When the host cannot establish completeness, it supplies each possible
completion as a separate history or withholds endorsement.  Every order that a criterion requires
is strict.  On an observed exact tie the host places first the event that the criterion requires
to come later: an entry before a simultaneous instruction, a crossing instruction before the
simultaneous record of the previous crossing, and a report before a simultaneous clear
observation.  These orders deny the required precedence and can establish a premature
instruction or a conflict.  A shared reported second can leave the order unresolved.
The host evaluates each unresolved order as a separate possible history.  When separate histories,
or the two bindings of an unknown route, give different results for a finding, the host reports
the finding as unknown, as
`Findings.combine` does in the project's earlier work, and endorses nothing.

The caller assumptions of the issued-movement model apply to its facts: a clear observation shows
that the participant passed onto the runway and then left it entirely; the acknowledgment answers
that cancellation; each report concerns this visit and goes from the issuing position to the other
controller; and each instruction or entry stands for a distinct transmission or observation, since a
repeated one opens a resolved duty again.  The host records `prior` only after the visit of the
previous runway shows a completed crossing (`Crossed`), `cover r` only while the participant's work
authorization on runway `r`, which intersects this runway at the visit's point, is current,
`workEnd r` in this visit when that work ends, and `restrict` when a restriction applies.  When the
record does not establish whether the route crossed another runway first, the host evaluates both
bindings.

A record is malformed when it holds a clear observation while the participant is not on the
runway, which would release the project duty without an entry.  The host supplies the roster of
relevant participants for a runway, emergency sites among them, and states whether it is
complete.  A listed participant's known occupancy or outstanding condition counts even when its
record is malformed, and otherwise an incomplete roster or a malformed record makes a verdict
unknown, never free or allowed. -/

namespace Demos.ATC.Convoy

/-- One fact of the record of a member visit.  Runway arguments name the runway that the
instruction, authorization, closure, or agreement names.

* `cross r`: a crossing instruction for runway `r` transmitted to this participant, alone or
  in a group.
* `readback`: the member's readback.
* `cancel`, `acknowledge`: a cancellation of the crossing instruction, and the member's
  acknowledgment of it.
* `stopCall`: an instruction to this participant to stop movement.  It ends the authority of the
  crossing instruction in force, which only a later instruction that is not premature restores,
  and releases nothing.
* `emergencyCall`: an emergency call or alert, including one without evidence of occupancy.
* `work r`, `workEnd r`: an authorization to conduct runway operations on `r`, and its explicit
  end.  The end of work on another runway ends coverage by that work.
* `cover r`, `restrict`: the host's determination that the member's current work authorization
  on runway `r`, which intersects this runway, covers crossing this runway, and a restriction that
  withdraws it.
* `closed r`, `reopened r`: a closure of runway `r` and its end.
* `loa r`: a letter of agreement that covers this member's operations on closed runway `r`.
* `rsaLoa r`: a letter of agreement that permits operations in the safety area of runway `r`.
* `radio`, `radioLost`: two-way communication with the member established, and lost.
* `prior`: the host's record that the member crossed the runway before this one on its route.
* `proposed`: a proposal about this member.
* `entered`, `clear`: an observed entry onto the runway, and a verified observation that the
  member is clear of it.
* `stopShort`: a verified stop short of the runway.
* `rsaEnter`, `rsaExit`: the member observed entering and leaving the safety area.
* `siteActive`, `siteClosed`: positive evidence of the vehicles, equipment, or personnel of an
  emergency site or access route on the runway, and the site's explicit closure.
* `completionReport`, `stopReport`: the reports of the two release paths. -/
inductive Fact where
  | cross (r : Runway) | readback | cancel | acknowledge | stopCall | emergencyCall
  | work (r : Runway) | workEnd (r : Runway) | cover (r : Runway) | restrict
  | closed (r : Runway) | reopened (r : Runway) | loa (r : Runway) | rsaLoa (r : Runway)
  | radio | radioLost | prior | proposed
  | entered | clear | stopShort | rsaEnter | rsaExit | siteActive | siteClosed
  | completionReport | stopReport
  deriving DecidableEq, Repr

variable {κ : Type}

/-- The immutable binding of a member visit. -/
structure Binding (κ : Type) where
  visit : Issued.Visit κ
  predecessor : Bool
  deriving DecidableEq, Repr

def Binding.runway (b : Binding κ) : Runway := b.visit.runway

/-- The fact of the issued-movement model that a fact supplies, if any. -/
def issuedFact (r0 : Runway) : Fact → Option Issued.Fact
  | .cross r => if r = r0 then some .issued else none
  | .proposed => some .proposed
  | .entered => some .entered
  | .clear => some .clear
  | .completionReport => some .completionReport
  | .cancel => some .cancel
  | .acknowledge => some .acknowledge
  | .stopShort => some .stopShort
  | .stopReport => some .stopReport
  | _ => none

/-- The record of the visit as events of the issued-movement model. -/
def project (b : Binding κ) (fs : List Fact) : List (Issued.Event κ) :=
  fs.filterMap fun f => (issuedFact b.runway f).map fun g => ⟨b.visit, g⟩

/-! ## Occurrences in a record -/

/-- `x` occurs where the facts before it satisfy `P`. -/
def Occurs (x : Fact) (P : List Fact → Prop) (fs : List Fact) : Prop :=
  ∃ u w, fs = u ++ x :: w ∧ P u

/-- Some fact that `start` accepts, given the facts before it, has no later fact that `stop`
accepts. -/
def Live (start : List Fact → Fact → Prop) (stop : Fact → Prop) (fs : List Fact) : Prop :=
  ∃ u x w, fs = u ++ x :: w ∧ start u x ∧ ∀ y ∈ w, ¬stop y

/-! ## Criteria of one visit -/

def Occupied (fs : List Fact) : Prop := Live (fun _ x => x = .entered) (· = .clear) fs

def Site (fs : List Fact) : Prop := Live (fun _ x => x = .siteActive) (· = .siteClosed) fs

def InSafetyArea (fs : List Fact) : Prop := Live (fun _ x => x = .rsaEnter) (· = .rsaExit) fs

def Radio (fs : List Fact) : Prop := Live (fun _ x => x = .radio) (· = .radioLost) fs

def Working (r0 : Runway) (fs : List Fact) : Prop :=
  Live (fun _ x => x = .work r0) (· = .workEnd r0) fs

def Fact.isCover : Fact → Bool
  | .cover _ => true
  | _ => false

/-- The latest coverage determination names runway `r`, with no later restriction and no later end
of the work on `r`. -/
def CoveredBy (r : Runway) (fs : List Fact) : Prop :=
  Live (fun _ x => x = .cover r) (fun y => y = .restrict ∨ y = .workEnd r ∨ y.isCover = true) fs

def Covered (fs : List Fact) : Prop := ∃ r, CoveredBy r fs

/-- The runways that the coverage facts of a record name. -/
def coverRunways (fs : List Fact) : List Runway :=
  fs.filterMap fun | .cover r => some r | _ => none

def Closed (r0 : Runway) (fs : List Fact) : Prop :=
  Live (fun _ x => x = .closed r0) (· = .reopened r0) fs

/-- A crossing instruction for this runway, transmitted after the previous runway was crossed
when the route had one, with no later cancellation, stop transmission, or clear observation,
whether or not that observation completed a crossing. -/
def Transit (r0 : Runway) (p : Bool) (fs : List Fact) : Prop :=
  Live (fun u x => x = .cross r0 ∧ (p = false ∨ .prior ∈ u))
    (fun y => y = .cancel ∨ y = .stopCall ∨ y = .clear) fs

def Agreement (r0 : Runway) (fs : List Fact) : Prop := .loa r0 ∈ fs

def AreaAgreement (r0 : Runway) (fs : List Fact) : Prop := .rsaLoa r0 ∈ fs

def Authorized (r0 : Runway) (p : Bool) (fs : List Fact) : Prop :=
  Transit r0 p fs ∨ Working r0 fs ∨ (Closed r0 fs ∧ Agreement r0 fs) ∨ Covered fs

/-- An entry at a time when nothing authorized it. -/
def Conflict (r0 : Runway) (p : Bool) (fs : List Fact) : Prop :=
  Occurs .entered (fun u => ¬Authorized r0 p u) fs

/-- A crossing instruction for this runway received before the previous runway was crossed. -/
def Premature (r0 : Runway) (p : Bool) (fs : List Fact) : Prop :=
  Occurs (.cross r0) (fun u => p = true ∧ .prior ∉ u) fs

/-- A clear observation while the participant was on the runway: a completed crossing. -/
def Crossed (fs : List Fact) : Prop := Occurs .clear Occupied fs

/-- A clear observation while the participant was not on the runway. -/
def Malformed (fs : List Fact) : Prop := Occurs .clear (fun u => ¬Occupied u) fs

/-- Presence in the safety area without both its agreement and two-way communication. -/
def AreaUnpermitted (r0 : Runway) (fs : List Fact) : Prop :=
  InSafetyArea fs ∧ ¬(AreaAgreement r0 fs ∧ Radio fs)

/-- An entry into the safety area at a time when its agreement or two-way communication was
missing. -/
def AreaConflict (r0 : Runway) (fs : List Fact) : Prop :=
  Occurs .rsaEnter (fun u => ¬(AreaAgreement r0 u ∧ Radio u)) fs

/-- The project's open duty of the visit. -/
def Unresolved [DecidableEq κ] (b : Binding κ) (fs : List Fact) : Prop :=
  Issued.Open (project b fs) b.visit

/-- Known occupancy of the runway by the participant (3-1-5(b)). -/
def Occupies (fs : List Fact) : Prop := Occupied fs ∨ Site fs

/-- The project unresolved-member criterion: an open duty, an active authorization to be on the
runway, or unpermitted presence in the safety area at present. -/
def Outstanding [DecidableEq κ] (b : Binding κ) (fs : List Fact) : Prop :=
  Unresolved b fs ∨ Working b.runway fs ∨ (Closed b.runway fs ∧ Agreement b.runway fs) ∨
    Covered fs ∨ AreaUnpermitted b.runway fs

/-! ## Rosters -/

/-- The participants that the host lists for a runway, each with its binding and record, and
whether the host states the list complete. -/
structure Roster (κ : Type) where
  members : List (Binding κ × List Fact)
  complete : Bool

inductive Verdict where
  | free | occupied | unknown
  deriving DecidableEq, Repr

inductive Grant where
  | allowed | blocked | unknown
  deriving DecidableEq, Repr

/-- A listed participant of runway `r` satisfies `P`. -/
def Shows (r : Runway) (ro : Roster κ) (P : Binding κ → List Fact → Prop) : Prop :=
  ∃ m ∈ ro.members, m.1.runway = r ∧ P m.1 m.2

/-- The roster is incomplete, or a listed participant of runway `r` has a malformed record. -/
def Doubtful (r : Runway) (ro : Roster κ) : Prop :=
  ro.complete = false ∨ ∃ m ∈ ro.members, m.1.runway = r ∧ Malformed m.2

/-- The universal criterion of known occupancy (3-1-5(b)): occupied when a listed participant
of the runway occupies it, whether or not its record is malformed, unknown when no listed
participant does and the roster is incomplete or a listed record malformed, and free
otherwise. -/
def Occupancy (r : Runway) (ro : Roster κ) : Verdict → Prop
  | .occupied => Shows r ro fun _ fs => Occupies fs
  | .unknown => ¬Shows r ro (fun _ fs => Occupies fs) ∧ Doubtful r ro
  | .free => ¬Shows r ro (fun _ fs => Occupies fs) ∧ ¬Doubtful r ro

/-- The project unresolved-member criterion on runway `r`: blocked when a listed participant of
the runway is outstanding, unknown when none is and the roster is incomplete or a listed record
malformed, and allowed otherwise. -/
def Permits [DecidableEq κ] (r : Runway) (ro : Roster κ) : Grant → Prop
  | .blocked => Shows r ro Outstanding
  | .unknown => ¬Shows r ro Outstanding ∧ Doubtful r ro
  | .allowed => ¬Shows r ro Outstanding ∧ ¬Doubtful r ro

/-! ## Several visits in one stream -/

structure Input (κ : Type) where
  key : κ
  fact : Fact
  deriving DecidableEq, Repr

/-- The record of the visit with key `k`, in order. -/
def facts [DecidableEq κ] (k : κ) (h : List (Input κ)) : List Fact :=
  h.filterMap fun i => if i.key = k then some i.fact else none

/-- An instruction to a group, recorded for each addressed visit. -/
def group (ks : List κ) (f : Fact) : List (Input κ) := ks.map fun k => ⟨k, f⟩

/-! ## Decision procedures

These instances decide the criteria through every split `before ++ x :: rest` of a record,
independently of the monitor, so that the kernel can evaluate them on test records. -/

theorem occurs_iff_splits {x : Fact} {P : List Fact → Prop} {fs : List Fact} :
    Occurs x P fs ↔ ∃ s ∈ Issued.splits fs, s.2.1 = x ∧ P s.1 := by
  constructor
  · rintro ⟨u, w, eq, p⟩
    exact ⟨(u, x, w), Issued.mem_splits.mpr eq, rfl, p⟩
  · rintro ⟨⟨u, y, w⟩, mem, rfl, p⟩
    exact ⟨u, w, Issued.mem_splits.mp mem, p⟩

theorem live_iff_splits {start : List Fact → Fact → Prop} {stop : Fact → Prop}
    {fs : List Fact} :
    Live start stop fs ↔ ∃ s ∈ Issued.splits fs, start s.1 s.2.1 ∧ ∀ y ∈ s.2.2, ¬stop y := by
  constructor
  · rintro ⟨u, x, w, eq, st, sp⟩
    exact ⟨(u, x, w), Issued.mem_splits.mpr eq, st, sp⟩
  · rintro ⟨⟨u, x, w⟩, mem, st, sp⟩
    exact ⟨u, x, w, Issued.mem_splits.mp mem, st, sp⟩

instance (x : Fact) (P : List Fact → Prop) [DecidablePred P] (fs : List Fact) :
    Decidable (Occurs x P fs) :=
  decidable_of_iff _ occurs_iff_splits.symm

instance (start : List Fact → Fact → Prop) (stop : Fact → Prop)
    [∀ u x, Decidable (start u x)] [DecidablePred stop] (fs : List Fact) :
    Decidable (Live start stop fs) :=
  decidable_of_iff _ live_iff_splits.symm

instance (fs : List Fact) : Decidable (Occupied fs) := inferInstanceAs (Decidable (Live _ _ _))
instance (fs : List Fact) : Decidable (Site fs) := inferInstanceAs (Decidable (Live _ _ _))
instance (fs : List Fact) : Decidable (InSafetyArea fs) :=
  inferInstanceAs (Decidable (Live _ _ _))
instance (fs : List Fact) : Decidable (Radio fs) := inferInstanceAs (Decidable (Live _ _ _))
instance (r0 : Runway) (fs : List Fact) : Decidable (Working r0 fs) :=
  inferInstanceAs (Decidable (Live _ _ _))
instance (r : Runway) (fs : List Fact) : Decidable (CoveredBy r fs) :=
  inferInstanceAs (Decidable (Live _ _ _))

theorem covered_iff_named {fs : List Fact} :
    Covered fs ↔ ∃ r ∈ coverRunways fs, CoveredBy r fs := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨u, x, w, rfl, rfl, _⟩ := h
    exact ⟨r, by simp [coverRunways], u, _, w, rfl, rfl, by assumption⟩
  · rintro ⟨r, _, h⟩
    exact ⟨r, h⟩

instance (fs : List Fact) : Decidable (Covered fs) :=
  decidable_of_iff _ covered_iff_named.symm
instance (r0 : Runway) (fs : List Fact) : Decidable (Closed r0 fs) :=
  inferInstanceAs (Decidable (Live _ _ _))
instance (r0 : Runway) (p : Bool) (fs : List Fact) : Decidable (Transit r0 p fs) :=
  inferInstanceAs (Decidable (Live _ _ _))
instance (r0 : Runway) (fs : List Fact) : Decidable (Agreement r0 fs) :=
  inferInstanceAs (Decidable (_ ∈ _))
instance (r0 : Runway) (fs : List Fact) : Decidable (AreaAgreement r0 fs) :=
  inferInstanceAs (Decidable (_ ∈ _))
instance (r0 : Runway) (p : Bool) (fs : List Fact) : Decidable (Authorized r0 p fs) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _) ∨ _))
instance (r0 : Runway) (p : Bool) (fs : List Fact) : Decidable (Conflict r0 p fs) :=
  inferInstanceAs (Decidable (Occurs _ _ _))
instance (r0 : Runway) (p : Bool) (fs : List Fact) : Decidable (Premature r0 p fs) :=
  inferInstanceAs (Decidable (Occurs _ _ _))
instance (fs : List Fact) : Decidable (Crossed fs) := inferInstanceAs (Decidable (Occurs _ _ _))
instance (fs : List Fact) : Decidable (Malformed fs) := inferInstanceAs (Decidable (Occurs _ _ _))
instance (r0 : Runway) (fs : List Fact) : Decidable (AreaUnpermitted r0 fs) :=
  inferInstanceAs (Decidable (_ ∧ ¬(_ ∧ _)))
instance [DecidableEq κ] (b : Binding κ) (fs : List Fact) : Decidable (Unresolved b fs) :=
  inferInstanceAs (Decidable (Issued.Open _ _))
instance (fs : List Fact) : Decidable (Occupies fs) := inferInstanceAs (Decidable (_ ∨ _))
instance (r0 : Runway) (fs : List Fact) : Decidable (AreaConflict r0 fs) :=
  inferInstanceAs (Decidable (Occurs _ _ _))
instance [DecidableEq κ] (b : Binding κ) (fs : List Fact) : Decidable (Outstanding b fs) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ (_ ∧ _) ∨ _ ∨ _))

instance (r : Runway) (ro : Roster κ) (P : Binding κ → List Fact → Prop)
    [∀ b fs, Decidable (P b fs)] : Decidable (Shows r ro P) :=
  inferInstanceAs (Decidable (∃ m ∈ ro.members, _))

instance (r : Runway) (ro : Roster κ) : Decidable (Doubtful r ro) :=
  inferInstanceAs (Decidable (_ ∨ ∃ m ∈ ro.members, _))

instance (r : Runway) (ro : Roster κ) : (v : Verdict) → Decidable (Occupancy r ro v)
  | .occupied => inferInstanceAs (Decidable (Shows r ro fun _ fs => Occupies fs))
  | .unknown => inferInstanceAs (Decidable (¬Shows r ro (fun _ fs => Occupies fs) ∧
      Doubtful r ro))
  | .free => inferInstanceAs (Decidable (¬Shows r ro (fun _ fs => Occupies fs) ∧
      ¬Doubtful r ro))

instance [DecidableEq κ] (r : Runway) (ro : Roster κ) : (g : Grant) → Decidable (Permits r ro g)
  | .blocked => inferInstanceAs (Decidable (Shows r ro Outstanding))
  | .unknown => inferInstanceAs (Decidable (¬Shows r ro Outstanding ∧ Doubtful r ro))
  | .allowed => inferInstanceAs (Decidable (¬Shows r ro Outstanding ∧ ¬Doubtful r ro))

/-- The verdicts that the specification gives, decided through the splits of each record. -/
def occupancy (r : Runway) (ro : Roster κ) : Verdict :=
  if Occupancy r ro .occupied then .occupied else if Occupancy r ro .unknown then .unknown
  else .free

def permits [DecidableEq κ] (r : Runway) (ro : Roster κ) : Grant :=
  if Permits r ro .blocked then .blocked else if Permits r ro .unknown then .unknown
  else .allowed

end Demos.ATC.Convoy
