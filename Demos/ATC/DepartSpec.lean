module

public import Demos.ATC.IssuedSpec

@[expose] public section

/-! Takeoff authority and runway occupancy of departure visits over a chronological list of
records.  A visit is one attempt to depart: a physical runway, an aircraft, and an operation key.
A record is either a proposal, which asks the checker about an act and changes nothing, or an
observation of an act that occurred, which counts whatever the checker answered.

The selected criteria of FAA Order JO 7110.65BB Change 3, chapter 3, section 9, are these.

* 3-9-4: a line up and wait instruction authorizes entry onto the runway and never a takeoff
  roll.  `InPosition` states the condition of 3-9-4(c)(1)(a), an aircraft holding in position or
  taxiing to line up and wait until it has exited the runway or starts its takeoff roll.  The
  condition starts with a line up and wait instruction for the visit.  An aircraft on the runway
  without one, such as after a direct takeoff clearance that was canceled, has `Occupied` and not
  `InPosition`.  The note after 3-9-4(b) on 90 seconds without additional instructions is
  guidance, and nothing here depends on time.
* 3-9-10: a takeoff clearance may follow a line up and wait instruction or come directly.  The
  clearance in force is the takeoff authority that a roll needs.  The project rules below add
  that the visit is not spent and that no conflicting instruction is outstanding.
* 3-9-5: the clearance may rely on prescribed separation that exists or on reasonable assurance
  that it will exist when the aircraft starts its takeoff roll.
* 3-9-6: the aircraft does not begin its takeoff roll until prescribed separation exists.  At the
  roll, assurance does not count.
* 3-9-11: a cancellation of a previously issued takeoff clearance needs circumstances that
  require it and the reason told to the pilot.  After the start of the roll it also needs a
  safety purpose, so a cancellation solely for traffic management fails.  The project reads
  "previously issued" as the clearance in force, which the first project rule below ends, so a
  cancellation recorded after a rejected takeoff or an exit fails the test `outstanding`.
  The caller supplies an independent judgment of necessity in every case, including a conflict.

The project adds these conservative rules.

* A cancellation, a rejected takeoff, and an exit each end a takeoff clearance.  A cancellation
  also ends the authority to enter.  A takeoff roll leaves the clearance in force, so that 3-9-11
  can cancel it.
* Conflicting instructions: a proposal of a line up and wait instruction while a takeoff
  clearance is in force fails the test `conflict`.  An observed line up and wait instruction
  over a clearance in force is recorded and leaves that clearance in force, with the duty to
  cancel it under 3-9-11.  Until a cancellation, a rejected takeoff, or an exit ends the
  clearance, `Conflict` holds: a proposal of a new takeoff clearance fails `conflict`, and no
  roll has takeoff authority.  Every observed cancellation ends the clearance and the conflict,
  since a cancellation transmission withdraws takeoff authority, and its findings report whether
  it met 3-9-11.  After the cancellation a new takeoff clearance can restore takeoff authority.
* A cancellation never frees the runway and supplies no evidence of an exit, of a roll, or of
  leaving the line up and wait position.
* An observed entry, roll, or rejected takeoff records occupancy whether or not it was
  authorized.  Only an observed exit ends occupancy.  A rejected takeoff ends takeoff authority
  and leaves the runway occupied.
* A roll, a rejected takeoff, or an exit spends the visit.  A spent visit has no authority to
  enter or to roll, and a proposal of a line up and wait instruction or a takeoff clearance for
  it fails.  A later attempt uses a new operation key after reconciliation.

The caller establishes the following facts.

* Order: the list holds the records in the order in which the events occurred.
* Completeness and integrity: every transmission and observed movement of the visit appears
  once, with its true act, and no record is altered.
* Identity: the visit of each record names the physical runway, the aircraft, and the operation
  key of the attempt that the record describes.  Each attempt has a fresh key.
* Sources: transmissions come from the controller responsible for the runway, entries, rolls,
  and exits from observation of the aircraft, and rejected takeoffs from a report or an
  observation.  An exit means the aircraft is clear of the runway.  For an aircraft on the
  surface, clear has the meaning of the FAA glossary.  For an aircraft that took off, the caller
  records the exit once the aircraft has passed the runway end.  Until the caller records that
  exit, a departed aircraft keeps its clearance in force and the runway occupied.  For the
  separation of a following departure, 3-9-6(a) accepts an aircraft that has "departed and
  crossed the runway end or turned to avert any conflict".  That turn is a question for the
  separate spacing module and releases no occupancy.
* Judgments: the fields of `Judgment` hold for the time of the record.  Separation distances,
  wake intervals, the issuance clauses of line up and wait, guards shared by several visits of a
  runway, and other authorities belong to other modules. -/

namespace Demos.ATC.Depart

/-- One departure attempt: the physical runway, the aircraft, and a fresh operation key. -/
abbrev Visit := Departure

/-- The act of a record.  For an observation it is what occurred.  For a proposal it is the
transmission or movement that the checker is asked about. -/
inductive Act where
  /-- A line up and wait instruction (3-9-4). -/
  | lineUp
  /-- A takeoff clearance (3-9-10). -/
  | clear
  /-- A cancellation of a takeoff clearance (3-9-11). -/
  | cancel
  /-- The aircraft enters the runway. -/
  | enter
  /-- The aircraft starts its takeoff roll. -/
  | roll
  /-- The crew rejects the takeoff. -/
  | reject
  /-- The aircraft is clear of the runway. -/
  | exit
  deriving DecidableEq, Repr, Inhabited

inductive Mode where
  /-- A question to the checker.  It changes no state. -/
  | propose
  /-- A transmission or movement that occurred, whatever the checker answered. -/
  | observe
  deriving DecidableEq, Repr

/-- External judgments for the time of a record.  `separated`: the separation that 3-9-6
prescribes exists.  `assured`: reasonable assurance exists that it will exist when the aircraft
starts its takeoff roll.  `reason`: the cancellation tells the pilot its reason.  `need`:
circumstances require the cancellation.  `safety`: the cancellation serves safety.  A
cancellation solely for traffic management or an EDCT has `safety = false`.  Each test reads
only the fields that concern its act. -/
structure Judgment where
  separated : Bool
  assured : Bool
  reason : Bool
  need : Bool
  safety : Bool
  deriving DecidableEq, Repr, Inhabited

structure Record where
  visit : Visit
  mode : Mode
  act : Act
  judgment : Judgment
  deriving DecidableEq, Repr

/-- `r` is an observation of `v` whose act is among `acts`. -/
def Seen (v : Visit) (acts : List Act) (r : Record) : Prop :=
  r.visit = v ∧ r.mode = .observe ∧ r.act ∈ acts

/-- Some element of `h` satisfies `start`, and no later element satisfies `stop`. -/
def Since {α : Type} (h : List α) (start stop : α → Prop) : Prop :=
  ∃ before x rest, h = before ++ x :: rest ∧ start x ∧ ∀ y ∈ rest, ¬ stop y

/-- A takeoff clearance is in force: one was transmitted, with no later cancellation, rejected
takeoff, or exit.  A later line up and wait instruction leaves it in force. -/
def ClearanceActive (h : List Record) (v : Visit) : Prop :=
  Since h (Seen v [.clear]) (Seen v [.cancel, .reject, .exit])

/-- Conflicting instructions: a line up and wait instruction was transmitted while a takeoff
clearance was in force, with no later cancellation, rejected takeoff, or exit.  The clearance
stays in force and its cancellation under 3-9-11 is due. -/
def Conflict (h : List Record) (v : Visit) : Prop :=
  ∃ before x rest, h = before ++ x :: rest ∧ (Seen v [.lineUp] x ∧ ClearanceActive before v) ∧
    ∀ y ∈ rest, ¬ Seen v [.cancel, .reject, .exit] y

/-- A line up and wait instruction or a takeoff clearance was transmitted, with no later
cancellation. -/
def Instructed (h : List Record) (v : Visit) : Prop :=
  Since h (Seen v [.lineUp, .clear]) (Seen v [.cancel])

/-- 3-9-4(c)(1)(a): the aircraft is holding in position or taxiing to line up and wait.  A line
up and wait instruction was transmitted, with no later roll, rejected takeoff, or exit.  An entry
without such an instruction does not start the condition. -/
def InPosition (h : List Record) (v : Visit) : Prop :=
  Since h (Seen v [.lineUp]) (Seen v [.roll, .reject, .exit])

/-- The aircraft occupies the runway: an entry, a roll, or a rejected takeoff was observed, with
no later exit. -/
def Occupied (h : List Record) (v : Visit) : Prop :=
  Since h (Seen v [.enter, .roll, .reject]) (Seen v [.exit])

/-- The aircraft has started a takeoff roll: a roll or a rejected takeoff was observed. -/
def Started (h : List Record) (v : Visit) : Prop :=
  ∃ r ∈ h, Seen v [.roll, .reject] r

/-- A roll, a rejected takeoff, or an exit was observed. -/
def Spent (h : List Record) (v : Visit) : Prop :=
  ∃ r ∈ h, Seen v [.roll, .reject, .exit] r

/-- Current takeoff authority for a roll of this visit. -/
def RollAuthority (h : List Record) (v : Visit) : Prop :=
  ClearanceActive h v ∧ ¬ Spent h v ∧ ¬ Conflict h v

/-- Current authority to enter the runway. -/
def EntryAuthority (h : List Record) (v : Visit) : Prop :=
  Instructed h v ∧ ¬ Spent h v

/-- The separate tests of a record. -/
inductive Test where
  /-- The visit is not spent (project rule for line up and wait and takeoff clearances). -/
  | fresh
  /-- 3-9-5 for a takeoff clearance, 3-9-6 for a roll. -/
  | separation
  /-- 3-9-11: a takeoff clearance is in force to cancel, as `ClearanceActive` states. -/
  | outstanding
  /-- 3-9-11: the pilot is told the reason. -/
  | reason
  /-- 3-9-11.  The controller judges that circumstances require cancellation. -/
  | need
  /-- 3-9-11: after the start of the roll, the cancellation serves safety. -/
  | safety
  /-- Authority to enter the runway. -/
  | entry
  /-- Current takeoff authority for a roll, `RollAuthority`. -/
  | authority
  /-- No conflicting instruction (project rule): for a line up and wait instruction, no takeoff
  clearance in force; for a takeoff clearance or a roll, no `Conflict`.  For a roll this condition
  is part of `authority`, and the separate test names the cause. -/
  | conflict
  deriving DecidableEq, Repr

def Test.all : List Test :=
  [.fresh, .separation, .outstanding, .reason, .need, .safety, .entry, .authority, .conflict]

/-- The tests that concern each act. -/
def Applies : Act → Test → Prop
  | .lineUp, t => t = .fresh ∨ t = .conflict
  | .clear, t => t = .fresh ∨ t = .separation ∨ t = .conflict
  | .cancel, t => t = .outstanding ∨ t = .reason ∨ t = .need ∨ t = .safety
  | .enter, t => t = .entry
  | .roll, t => t = .authority ∨ t = .conflict ∨ t = .separation
  | .reject, _ => False
  | .exit, _ => False

/-- The test `t` of the act `a` with the judgment `j` is met after the history `h`.  A test that
does not concern the act is met. -/
def Meets (h : List Record) (v : Visit) (j : Judgment) : Act → Test → Prop
  | .lineUp, .fresh => ¬ Spent h v
  | .lineUp, .conflict => ¬ ClearanceActive h v
  | .clear, .fresh => ¬ Spent h v
  | .clear, .conflict => ¬ Conflict h v
  | .clear, .separation => j.separated = true ∨ j.assured = true
  | .cancel, .outstanding => ClearanceActive h v
  | .cancel, .reason => j.reason = true
  | .cancel, .need => j.need = true
  | .cancel, .safety => Started h v → j.safety = true
  | .enter, .entry => EntryAuthority h v
  | .roll, .authority => RollAuthority h v
  | .roll, .conflict => ¬ Conflict h v
  | .roll, .separation => j.separated = true
  | _, _ => True

/-- Every test of the act is met. -/
def Permitted (h : List Record) (v : Visit) (a : Act) (j : Judgment) : Prop :=
  ∀ t, Meets h v j a t

theorem Test.mem_all (t : Test) : t ∈ Test.all := by
  cases t <;> simp [Test.all]

theorem since_iff_splits {α : Type} {h : List α} {start stop : α → Prop} :
    Since h start stop ↔
      ∃ s ∈ Issued.splits h, start s.2.1 ∧ ∀ y ∈ s.2.2, ¬ stop y := by
  constructor
  · rintro ⟨b, x, r, eq, rest⟩
    exact ⟨(b, x, r), Issued.mem_splits.mpr eq, rest⟩
  · rintro ⟨⟨b, x, r⟩, mem, rest⟩
    exact ⟨b, x, r, Issued.mem_splits.mp mem, rest⟩

theorem permitted_iff_all {h : List Record} {v : Visit} {a : Act} {j : Judgment} :
    Permitted h v a j ↔ ∀ t ∈ Test.all, Meets h v j a t :=
  ⟨fun p t _ => p t, fun p t => p t (Test.mem_all t)⟩

instance (v : Visit) (acts : List Act) (r : Record) : Decidable (Seen v acts r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance {α : Type} (h : List α) (start stop : α → Prop) [DecidablePred start]
    [DecidablePred stop] : Decidable (Since h start stop) :=
  decidable_of_iff _ since_iff_splits.symm

instance (h : List Record) (v : Visit) : Decidable (ClearanceActive h v) :=
  inferInstanceAs (Decidable (Since _ _ _))

instance (h : List Record) (v : Visit) : Decidable (Instructed h v) :=
  inferInstanceAs (Decidable (Since _ _ _))

instance (h : List Record) (v : Visit) : Decidable (InPosition h v) :=
  inferInstanceAs (Decidable (Since _ _ _))

instance (h : List Record) (v : Visit) : Decidable (Occupied h v) :=
  inferInstanceAs (Decidable (Since _ _ _))

instance (h : List Record) (v : Visit) : Decidable (Started h v) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

instance (h : List Record) (v : Visit) : Decidable (Spent h v) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

theorem conflict_iff_splits {h : List Record} {v : Visit} :
    Conflict h v ↔ ∃ s ∈ Issued.splits h, (Seen v [.lineUp] s.2.1 ∧ ClearanceActive s.1 v) ∧
      ∀ y ∈ s.2.2, ¬ Seen v [.cancel, .reject, .exit] y := by
  constructor
  · rintro ⟨b, x, r, eq, rest⟩
    exact ⟨(b, x, r), Issued.mem_splits.mpr eq, rest⟩
  · rintro ⟨⟨b, x, r⟩, mem, rest⟩
    exact ⟨b, x, r, Issued.mem_splits.mp mem, rest⟩

instance (h : List Record) (v : Visit) : Decidable (Conflict h v) :=
  decidable_of_iff _ conflict_iff_splits.symm

instance (a : Act) (t : Test) : Decidable (Applies a t) := by
  cases a <;> unfold Applies <;> infer_instance

instance (h : List Record) (v : Visit) : Decidable (RollAuthority h v) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (h : List Record) (v : Visit) : Decidable (EntryAuthority h v) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (h : List Record) (v : Visit) (j : Judgment) (a : Act) (t : Test) :
    Decidable (Meets h v j a t) := by
  cases a <;> cases t <;> unfold Meets <;> infer_instance

instance (h : List Record) (v : Visit) (a : Act) (j : Judgment) :
    Decidable (Permitted h v a j) :=
  decidable_of_iff _ permitted_iff_all.symm

end Demos.ATC.Depart
