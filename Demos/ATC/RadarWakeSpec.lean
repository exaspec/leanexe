module

public import Demos.ATC.Wake

@[expose] public section

/-! Radar wake minima for terminal runway comparisons, a project model for simulation.  It
follows FAA JO 7110.65BB Change 3 (the dated July 9 edition, pages 329 and 330), the printed
Tables 5-5-1 and 5-5-2, paragraphs 3-9-6(e) and (n) and 3-9-7(a)(4), and Notice 7110.806 of
September 14, 2026.  The notice reletters the subparagraphs of 5-5-4, so the model names the
tables by their numbers and not by the letters of the paragraph.  The categories are the nine
wake categories A through I of `Demos.ATC.WakeClass`.  Distances count thousandths of a nautical
mile (milli-NM), so 3.5 NM is 3500.

The model checks only the requirements stated here, apart from time intervals and from
same-runway spacing.  Each assessment is separate.

* The two tables (`Table551` directly behind, `Table552` on approach) give the added minimum of
  an ordered pair of a leader and a follower.  An empty cell (`Blank`) is the explicit absence of
  an added minimum for that table.  It proves neither adequate radar separation nor anything that
  replaces a required interval.
* The distance test compares a minimum with the host's current bounds on the distance between
  the two aircraft, over every rational distance between the bounds.
* The NOWGT test requires 10 NM between the two aircraft of one ordered pair when the NOWGT
  indication is displayed on either.  For a displayed aircraft, the pairs ahead of it and behind
  it are separate pairs, which the host checks independently.
* The on-approach test tells whether Table 5-5-2 applies to an aircraft approaching behind
  another on the same runway or on parallels less than 2500 feet apart: only when the leader is
  over its landing threshold.  Table 5-5-1 applies independently when the follower is directly
  behind, which the host establishes.
* The radar substitution for a departure interval of 3-9-6(f), (g), or (h) has five findings,
  each reported separately: the clause, the cell of Table 5-5-1, the applicability of the radar
  method, its authorization for the operation, and separation established no later than the
  follower became airborne.  No substitution exists for 3-9-6(i) through (m), 3-9-7, 3-9-8, or
  3-9-9.
* The parallel procedure for a category I aircraft following a category E aircraft concerns only
  the 2500-foot condition.  For parallel departures with a centerline gap from 700 feet inclusive
  to under 2500 feet, the controller issues the caution, issues instructions to establish lateral
  separation as specified, and issues none that would let the follower pass behind.  The
  procedure removes no table cell and no other duty.  Below 700 feet the runways count as a
  single runway.
* The notification finding applies when a hold for a required wake interval is necessary under
  3-9-6(n) or 3-9-7(a)(4).  Only a specific hold-for-wake notification to the affected aircraft
  on that visit satisfies it.  A generic traffic advisory, advice to another aircraft or on
  another visit, and a later observation of a met interval do not.  No FAA deadline is modeled.

Every fact of the host is one of four values (`Fact`): unknown, yes, no, or conflict.  An unknown
fact on which a result depends never decides it: the result is then missing evidence or unknown,
and a conflict on such a fact makes it inconsistent.  A fact on which the result does not depend,
such as the currency of a distance against an empty cell, leaves it unchanged, except in the
on-approach test, where a conflict on any of its facts, or a report of both the same runway and a
parallel runway, makes the result inconsistent.

The trusted inputs, which no check of the model establishes, are these.

1. The host binds every input to one ordered pair of a leader and a follower, and their
   categories to the two aircraft.
2. The host supplies the applicable procedure and table, radar authorization, whether a movement
   is a departure or arrival of the given kind, whether the follower is directly behind within
   the limits of the section, the terrain and aircraft facts that apply, and which reports and
   observations are current.  The centerline gap of parallel runways is in whole feet rounded
   down, which decides both 700 feet and 2500 feet exactly; when the gap is not known, the host
   reports the parallel fact as unknown.
3. Distance bounds are bounds on the distance between the two aircraft at the time of the check,
   rounded outward to milli-NM: the lower bound down, the upper bound up.  A distance that is not
   current is reported as not current, never as a bound.  For Table 5-5-2 the check is one at
   which the on-approach test applies, and the bounds are taken at that check.
4. For a substitution, the timing fact is yes when separation of at least the minimum of the
   Table 5-5-1 cell was established no later than the follower became airborne, no when the
   follower became airborne, or has not, without it, and unknown otherwise; the airborne fact
   tells whether the follower has become airborne.
5. For a hold, the host establishes that the hold is necessary for a required wake interval when
   the need arises, and later observed spacing does not change that fact.  It supplies whether the
   opportunity to communicate with the affected aircraft is still open, whether the record of
   communications is complete, and the kind, aircraft, and visit of each communication recorded at
   the check; a communication after the check belongs to a later assessment.
6. The fidelity of the information is outside the model: it compares the supplied facts and
   bounds, and that they describe the traffic is a separate assumption. -/

namespace Demos.ATC.RadarWake

open Demos.ATC (WakeClass)

/-! ## The tables, stated as relations -/

/-- The printed Table 5-5-1, aircraft directly behind: the leader `l`, the follower `f`, and the
added minimum `m` in milli-NM.  Each disjunct is one row, and a pair that no row lists has an
empty cell. -/
def Table551 (l f : WakeClass) (m : Nat) : Prop :=
  (l = .A ∧ (f = .B ∧ m = 5000 ∨ f = .C ∧ m = 6000 ∨ f = .D ∧ m = 6000 ∨ f = .E ∧ m = 7000 ∨
    f = .F ∧ m = 7000 ∨ f = .G ∧ m = 7000 ∨ f = .H ∧ m = 8000 ∨ f = .I ∧ m = 8000)) ∨
  (l = .B ∧ (f = .B ∧ m = 3000 ∨ f = .C ∧ m = 4000 ∨ f = .D ∧ m = 4000 ∨ f = .E ∧ m = 5000 ∨
    f = .F ∧ m = 5000 ∨ f = .G ∧ m = 5000 ∨ f = .H ∧ m = 5000 ∨ f = .I ∧ m = 5000)) ∨
  (l = .C ∧ (f = .E ∧ m = 3500 ∨ f = .F ∧ m = 3500 ∨ f = .G ∧ m = 3500 ∨ f = .H ∧ m = 5000 ∨
    f = .I ∧ m = 5000)) ∨
  (l = .D ∧ (f = .B ∧ m = 3000 ∨ f = .C ∧ m = 4000 ∨ f = .D ∧ m = 4000 ∨ f = .E ∧ m = 5000 ∨
    f = .F ∧ m = 5000 ∨ f = .G ∧ m = 5000 ∨ f = .H ∧ m = 5000 ∨ f = .I ∧ m = 5000)) ∨
  (l = .E ∧ f = .I ∧ m = 4000)

/-- The printed Table 5-5-2, aircraft on approach, stated in full. -/
def Table552 (l f : WakeClass) (m : Nat) : Prop :=
  (l = .A ∧ (f = .B ∧ m = 5000 ∨ f = .C ∧ m = 6000 ∨ f = .D ∧ m = 6000 ∨ f = .E ∧ m = 7000 ∨
    f = .F ∧ m = 7000 ∨ f = .G ∧ m = 7000 ∨ f = .H ∧ m = 8000 ∨ f = .I ∧ m = 8000)) ∨
  (l = .B ∧ (f = .B ∧ m = 3000 ∨ f = .C ∧ m = 4000 ∨ f = .D ∧ m = 4000 ∨ f = .E ∧ m = 5000 ∨
    f = .F ∧ m = 5000 ∨ f = .G ∧ m = 5000 ∨ f = .H ∧ m = 5000 ∨ f = .I ∧ m = 6000)) ∨
  (l = .C ∧ (f = .E ∧ m = 3500 ∨ f = .F ∧ m = 3500 ∨ f = .G ∧ m = 3500 ∨ f = .H ∧ m = 5000 ∨
    f = .I ∧ m = 6000)) ∨
  (l = .D ∧ (f = .B ∧ m = 3000 ∨ f = .C ∧ m = 4000 ∨ f = .D ∧ m = 4000 ∨ f = .E ∧ m = 5000 ∨
    f = .F ∧ m = 5000 ∨ f = .G ∧ m = 5000 ∨ f = .H ∧ m = 6000 ∨ f = .I ∧ m = 6000)) ∨
  (l = .E ∧ f = .I ∧ m = 4000) ∨
  (l = .F ∧ f = .I ∧ m = 4000)

/-- The two tables. -/
inductive Table where
  | directlyBehind
  | onApproach
  deriving DecidableEq, Repr, Inhabited

def Minimum : Table → WakeClass → WakeClass → Nat → Prop
  | .directlyBehind => Table551
  | .onApproach => Table552

/-- An empty cell: the table adds no minimum for the pair. -/
def Blank (t : Table) (l f : WakeClass) : Prop := ∀ m, ¬ Minimum t l f m

/-! ## Inputs and results -/

/-- A fact of the host: no report, a report of yes, a report of no, or reports of both. -/
inductive Fact where
  | unknown
  | yes
  | no
  | conflict
  deriving DecidableEq, Repr, Inhabited

/-- The outcome of a distance test. -/
inductive Distance where
  /-- Every distance between the bounds meets the minimum. -/
  | meets
  /-- Every distance between the bounds falls short of it. -/
  | short
  /-- The bounds straddle the minimum. -/
  | straddle
  /-- The evidence that the test needs is missing: no current distance, or a fact unknown. -/
  | missing
  /-- The evidence contradicts itself: reversed bounds, or a fact in conflict. -/
  | inconsistent
  /-- No requirement applies: an empty cell, or no NOWGT indication on either aircraft. -/
  | none
  deriving DecidableEq, Repr, Inhabited

/-- The outcome of the on-approach test for Table 5-5-2. -/
inductive Applicability where
  | applies
  | notApplicable
  /-- Everything else applies, but the leader is not over its landing threshold at the check. -/
  | notAtThreshold
  | unknown
  | inconsistent
  deriving DecidableEq, Repr, Inhabited

/-- The grade of a finding. -/
inductive Grade where
  | met
  | failed
  | pending
  | unknown
  | inconsistent
  | outOfScope
  deriving DecidableEq, Repr, Inhabited

/-- The clause of a time interval for which a radar substitution is proposed. -/
inductive Clause where
  | f396
  | g396
  | h396
  | i396
  | j396
  | k396
  | l396
  | m396
  | s397
  | s398
  | s399
  deriving DecidableEq, Repr, Inhabited

/-- The centerline gap of parallel runways: below 700 feet, from 700 to under 2500 feet, and
2500 feet or more. -/
inductive Geometry where
  | single
  | procedure
  | wide
  deriving DecidableEq, Repr, Inhabited

/-- The kind of an observed communication. -/
inductive Kind where
  | holdForWake
  | trafficAdvisory
  | other
  deriving DecidableEq, Repr, Inhabited

/-! ## Distances -/

/-- The rational distance `d`, in milli-NM, lies between the bounds. -/
def Within (lo hi : UInt64) (d : Rat) : Prop := (lo.toNat : Rat) ≤ d ∧ d ≤ (hi.toNat : Rat)

/-- Every distance between the bounds meets the minimum `r` in milli-NM, and some distance lies
between them. -/
def AllMeet (r : Nat) (lo hi : UInt64) : Prop :=
  lo ≤ hi ∧ ∀ d, Within lo hi d → (r : Rat) ≤ d

/-- Every distance between the bounds falls short of `r`, and some distance lies between them. -/
def AllShort (r : Nat) (lo hi : UInt64) : Prop :=
  lo ≤ hi ∧ ∀ d, Within lo hi d → d < (r : Rat)

/-- Some distance between the bounds meets `r` and another falls short of it. -/
def Straddles (r : Nat) (lo hi : UInt64) : Prop :=
  (∃ d, Within lo hi d ∧ (r : Rat) ≤ d) ∧ (∃ d, Within lo hi d ∧ d < (r : Rat))

/-- 10 NM, the NOWGT requirement, in milli-NM. -/
def nowgtMinimum : UInt64 := 10000

/-- The NOWGT indication on one of the two aircraft. -/
def Displayed (leader follower : Fact) : Prop := leader = .yes ∨ follower = .yes

/-! ## Substitution and the parallel procedure -/

/-- The clauses whose departure interval a radar minimum may replace: 3-9-6(f), (g), and (h). -/
def Substitutable (c : Clause) : Prop := c = .f396 ∨ c = .g396 ∨ c = .h396

/-- The cells in which Table 5-5-2 differs from Table 5-5-1. -/
def Changed (l f : WakeClass) : Prop :=
  l = .B ∧ f = .I ∨ l = .C ∧ f = .I ∨ l = .D ∧ f = .H ∨ l = .D ∧ f = .I ∨ l = .F ∧ f = .I

/-! ## The on-approach geometry -/

/-- The geometry of Table 5-5-2: the same runway, or parallels less than 2500 feet apart. -/
def NearRunway (same parallel : Fact) (gap : UInt64) : Prop :=
  same = .yes ∨ (parallel = .yes ∧ gap.toNat < 2500)

/-- A known fact excludes the geometry: not the same runway, and not parallels less than 2500
feet apart. -/
def FarRunway (same parallel : Fact) (gap : UInt64) : Prop :=
  same = .no ∧ (parallel = .no ∨ (parallel = .yes ∧ 2500 ≤ gap.toNat))

/-- No fact of the on-approach test is in conflict, and the host does not report both the same
runway and a parallel runway. -/
def Settled (behind same parallel over : Fact) : Prop :=
  behind ≠ .conflict ∧ same ≠ .conflict ∧ parallel ≠ .conflict ∧ over ≠ .conflict ∧
    ¬ (same = .yes ∧ parallel = .yes)

/-! ## Notifications -/

/-- An observed communication: its kind and the aircraft and visit that it addresses. -/
structure Note where
  kind : Kind
  aircraft : UInt64
  visit : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- A specific hold-for-wake notification to the aircraft `a` on the visit `v`. -/
def Specific (a v : UInt64) (n : Note) : Prop :=
  n.kind = .holdForWake ∧ n.aircraft = a ∧ n.visit = v

/-- The observations at the check hold a specific hold-for-wake notification to `a` on `v`. -/
def Notified (a v : UInt64) (obs : List Note) : Prop := ∃ n ∈ obs, Specific a v n

instance (a v : UInt64) (n : Note) : Decidable (Specific a v n) := by
  unfold Specific; infer_instance

instance (a v : UInt64) (obs : List Note) : Decidable (Notified a v obs) := by
  unfold Notified; infer_instance

end Demos.ATC.RadarWake
