module

public import Demos.ATC.RadarWakeSpec

@[expose] public section

/-! The establishment fact of a radar substitution for one selected departure encounter, derived
from a history of distance reports and liftoff markers.  Paragraph 3-9-6(e) requires radar
separation at or before the follower becomes airborne, and the timing finding of
`Demos/ATC/RadarWakeSpec.lean` takes that establishment as a fact.  This module states an evidence
policy of the project for that fact: it judges recorded samples of the distance between the two
aircraft and claims nothing about the spacing at any other moment.  The applicability of the radar
method, its authorization, and the currency of each report are facts that the host supplies.
Other separation duties, base radar minima, and the continuing validity of a report remain
separate duties of the host, which no definition here takes as an input.

The encounter fixes the clause, the leader and the follower, each an aircraft on one visit, their
categories, whether the radar method applies, its authorization, and whether the record of samples
is complete through the current check.  The history lists distance reports and liftoff markers,
oldest first.  A liftoff marker names an aircraft and a visit and may carry a report taken at that
liftoff.  The samples of the encounter (`Sample`) are the reports, standalone or carried by a
marker, that name the encounter's leader and follower with their visits and lie at or before the
first liftoff marker of the follower on its visit, that marker's own report included.  When the
history holds no such marker, every report with those identities is a sample.  Reports of another
pair or another visit and reports after that marker are not samples, and markers of other aircraft
or visits end nothing.

A sample's currency fact carries the host's guarantee: yes when the sample is a valid current
establishment observation for this check, while any other value supplies no positive evidence.  A
report whose currency is no or unknown, such as an obsolete reading, stays a sample whose evidence
is missing: on a nonempty cell it rules out no, and the fact is then unknown unless some sample
contradicts itself or reaches the minimum.  A realization (`Realizes`) chooses an actual distance
in milli-NM for each sample independently: between the sample's bounds when it is current, and any
nonnegative distance otherwise.  When the record is incomplete, a realization may also hold one
sample that the record lacks.  The established fact (`Established`) is

* no when the cell of Table 5-5-1 is empty and the record is complete, and unknown when the cell is
  empty and the record is incomplete: the policy counts a sample on an empty cell as no and an
  incomplete record without a meeting sample as unknown, and the substitution's cell finding
  fails on an empty cell in both cases;
* conflict when a sample's currency is in conflict or a current sample's bounds hold no distance;
* yes when in every realization some sample reaches the cell's minimum;
* no when in no realization does any sample reach it;
* unknown otherwise, when some realizations reach it and others do not.

The airborne fact (`Airborne`) is yes when the history holds a liftoff marker of the follower on
its visit and no otherwise.

The trusted inputs, which no check of the model establishes, are these.

1. The host supplies the identities of aircraft and visits.  A report names the two aircraft whose
   distance it bounds, the leader first, and a liftoff marker names the aircraft that lifted off.
2. The history lists the events in the order in which they occurred and ends at the current check,
   and a report carried by a liftoff marker was taken at that liftoff.
3. When the history holds no liftoff marker of the follower on its visit, the host holds external
   confirmation that the follower stayed on the ground through the check.  Without it the host
   does not use this procedure.
4. A sample whose currency is yes is a valid current establishment observation for this check, and
   its bounds bound the distance at the sample's time, rounded outward to milli-NM.  The host marks
   an obsolete reading with a currency other than yes.  For the `distance` calls of this procedure,
   these bounds at the sample's time take the place of trusted input 3 of
   `Demos/ATC/RadarWakeSpec.lean`, which describes bounds at the time of a check; its trusted
   input 1, which binds the categories to the two aircraft, applies unchanged.
5. The completeness flag is true only when the history holds every distance observation of the
   pair, obsolete ones included, through the current check, or through the follower's liftoff when
   it has lifted off. -/

namespace Demos.ATC.RadarHistory

open Demos.ATC (WakeClass)
open Demos.ATC.RadarWake

/-- An aircraft on one visit. -/
structure Ident where
  aircraft : UInt64
  visit : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- A distance report for the ordered pair of `leader` and `follower`: the fact of its currency
and its bounds in milli-NM. -/
structure Report where
  leader : Ident
  follower : Ident
  current : Fact
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr, Inhabited

inductive Event where
  | report (r : Report)
  /-- The liftoff of the aircraft `who` on its visit, with the report taken at the liftoff, if
  any. -/
  | liftoff (who : Ident) (taken : Option Report)
  deriving DecidableEq, Repr, Inhabited

/-- The selected encounter and the facts that the host fixes for it. -/
structure Encounter where
  clause : Clause
  leader : Ident
  follower : Ident
  leaderClass : WakeClass
  followerClass : WakeClass
  method : Fact
  authorized : Fact
  complete : Bool
  deriving DecidableEq, Repr

/-! ## Samples -/

/-- The liftoff marker of the aircraft and visit `f`. -/
def LiftoffOf (f : Ident) : Event → Prop
  | .liftoff who _ => who = f
  | .report _ => False

/-- The event at index `i` of `h` is the report `r` or a liftoff marker that carries it. -/
def ReportAt (h : List Event) (i : Nat) (r : Report) : Prop :=
  h[i]? = some (.report r) ∨ ∃ who, h[i]? = some (.liftoff who (some r))

/-- No event before index `i` of `h` is a liftoff marker of the follower. -/
def Through (e : Encounter) (h : List Event) (i : Nat) : Prop :=
  ∀ j < i, ∀ x, h[j]? = some x → ¬ LiftoffOf e.follower x

/-- The report `r` at index `i` of `h` is a sample of the encounter. -/
def Sample (e : Encounter) (h : List Event) (i : Nat) (r : Report) : Prop :=
  ReportAt h i r ∧ Through e h i ∧ r.leader = e.leader ∧ r.follower = e.follower

/-- The history holds a liftoff marker of the follower on its visit. -/
def Lifted (e : Encounter) (h : List Event) : Prop := ∃ x ∈ h, LiftoffOf e.follower x

/-! ## Realizations -/

/-- The actual distance `d` of the sample `r`: nonnegative, and between the bounds when the
sample is current. -/
def Fits (r : Report) (d : Rat) : Prop := 0 ≤ d ∧ (r.current = .yes → Within r.lo r.hi d)

/-- A sample that contradicts itself: its currency is in conflict, or it is current and its bounds
hold no distance. -/
def Contradicts (r : Report) : Prop :=
  r.current = .conflict ∨ (r.current = .yes ∧ ∀ d, ¬ Within r.lo r.hi d)

/-- A realization of the samples: the actual distance `ρ i` of the sample at each index `i`, and
`x`, a sample that the record lacks, which only an incomplete record admits. -/
def Realizes (e : Encounter) (h : List Event) (ρ : Nat → Rat) (x : Option Rat) : Prop :=
  (∀ i r, Sample e h i r → Fits r (ρ i)) ∧ (e.complete = true → x = none) ∧
    ∀ d, x = some d → 0 ≤ d

/-- In the realization, a sample reaches the minimum `m` in milli-NM. -/
def Establishes (e : Encounter) (h : List Event) (m : Nat) (ρ : Nat → Rat) (x : Option Rat) :
    Prop :=
  (∃ i r, Sample e h i r ∧ (m : Rat) ≤ ρ i) ∨ ∃ d, x = some d ∧ (m : Rat) ≤ d

open Classical in
/-- The established fact of the policy. -/
noncomputable def Established (e : Encounter) (h : List Event) : Fact :=
  if Blank .directlyBehind e.leaderClass e.followerClass then
    (if e.complete then .no else .unknown)
  else if ∃ i r, Sample e h i r ∧ Contradicts r then .conflict
  else if ∀ m, Table551 e.leaderClass e.followerClass m →
      ∀ ρ x, Realizes e h ρ x → Establishes e h m ρ x then .yes
  else if ∀ m, Table551 e.leaderClass e.followerClass m →
      ∀ ρ x, Realizes e h ρ x → ¬ Establishes e h m ρ x then .no
  else .unknown

open Classical in
/-- The airborne fact of the policy. -/
noncomputable def Airborne (e : Encounter) (h : List Event) : Fact :=
  if Lifted e h then .yes else .no

/-- The conditions on the encounter and its samples under which the substitution is met: the
clause admits a substitution, the method applies and is authorized, the pair has a cell of Table
5-5-1, no sample contradicts itself, and some current sample's bounds lie at or above the cell's
minimum. -/
def Positive (e : Encounter) (h : List Event) : Prop :=
  Substitutable e.clause ∧ e.method = .yes ∧ e.authorized = .yes ∧
    ∃ m, Table551 e.leaderClass e.followerClass m ∧
      (∀ i r, Sample e h i r → ¬ Contradicts r) ∧
      ∃ i r, Sample e h i r ∧ r.current = .yes ∧ AllMeet m r.lo r.hi

/-! ## Witness realizations -/

/-- The report at index `i` of `h`, standalone or carried by a liftoff marker. -/
def reportAt (h : List Event) (i : Nat) : Option Report :=
  match h[i]? with
  | some (.report r) => some r
  | some (.liftoff _ r) => r
  | none => none

/-- The realization at the lower ends: each current report at its lower bound and every other
report at 0. -/
def low (h : List Event) (i : Nat) : Rat :=
  match reportAt h i with
  | some r => if r.current = .yes then (r.lo.toNat : Rat) else 0
  | none => 0

/-- The realization at the upper ends: each current report at its upper bound and every other
report at the minimum `m`. -/
def high (h : List Event) (m : Nat) (i : Nat) : Rat :=
  match reportAt h i with
  | some r => if r.current = .yes then (r.hi.toNat : Rat) else (m : Rat)
  | none => 0

/-- The sample that an incomplete record lacks in the upper realization: one at the minimum `m`. -/
def missingAt (e : Encounter) (m : Nat) : Option Rat := if e.complete then none else some (m : Rat)

end Demos.ATC.RadarHistory
