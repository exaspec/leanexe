module

public import Demos.ATC.Spec

@[expose] public section

/-! The physical crossing condition at the runway holding position marking, over interval clocks.

## Rule

3-7-2(g)(1) of FAA Order JO 7110.65BB Change 3, with 3-10-10, requires in ordinary departure
operations that an aircraft or vehicle crossing the runway behind a departure wait at the runway
holding position markings until the controller visually observes the departure in a turn, or the
departure has passed the point where the crossing aircraft or vehicle is located, regardless of
altitude.  `Demos.ATC.FAA.DepartureCondition` states the same two alternatives over an ordered
history.  The restricted low approach exception is outside this test.  This test decides the
physical condition of one observed entry over the marking, authorized or not.  It decides neither
the issue of an instruction nor any authority, and the crossing model's stronger policy, which
requires passage before an instruction, is unchanged.

## Records

The caller identifies the designated departure operation, the physical runway by its airport and
strip words, the named point, and the observed entry over the marking with its time interval.
The record holds any number of trusted reports of two kinds: a controller's visual observation of
an operation in a turn, and the passage of an operation at a point.  A turn counts when it names
the designated operation on the designated physical runway, and a passage when it also names the
designated point.  Reports of other operations, of another physical runway, or of the
designated operation at another point count for nothing.  No appearance of the aircraft,
clearance, radio report of an intention to turn, altitude, speed, or start of the departure is a
report of either kind.

Every time is a closed interval of words, `lo` to `hi` inclusive, on one clock.  The intervals
are independent: each report's true time lies in its own interval, and the entry's in its own.
Each report is a separate observation, also when its words repeat another report's, so two
reports of one passage with disjoint intervals read as two passages.  Only an inverted interval
makes the clocks contradictory.

## Answers

An assignment of times, `World`, chooses a time for the entry, a time and a tie order for each
supplied report, and whether an additional observation that is missing from the record preceded
the entry.  The last is possible only when the caller does not accept the record as complete.  A
report precedes the entry when its time is earlier, or when the two times are equal and the
assignment's tie order puts the report first: equal timestamps prove neither order.  The
answer is

* inconsistent when no assignment exists, which happens exactly when some supplied interval,
  the entry's or any report's, related or not, is inverted;
* met when every assignment has a matching report, or the missing observation, before the entry;
* failed when the record is complete and no assignment has a matching report before the entry;
* unknown otherwise, when some assignment has a matching report before the entry and some has
  none.

The missing observation is a Boolean of the assignment, not a time, so the answer assumes no room
on the clock before the entry: a missing report at time 0 could still precede an entry at time 0.

For the crossing model, `history` projects, newest first by the start of their intervals, the
reports whose intervals end before the entry's begins, and `possibleHistory`, in the same order,
the reports whose intervals begin no later than the entry's ends.  In a consistent record, every
report of the first history precedes the entry in every assignment, and every report of the
second in some assignment.  A consistent record is met exactly when
`Demos.ATC.FAA.DepartureCondition` holds on the first, and failed exactly when it is complete and
the condition fails on the second.  When the caller supplies exact times with no tie between a
matching report and the entry, the condition has the same value on the two, and the answer is
the ordinary before over the ordered history.

## Host assumptions

The host sends only reports for the considered period, with their true times in their intervals,
and accepts the record as complete only when every matching report of that period is present.
Late reports may arrive, and the host evaluates the test again on the new record.  The host keeps
every report and folds the test over them at each review, so the answer depends only on the
record and not on the time of viewing.  Operation keys identify departures, and the words of the
runway and point name them exactly. -/

namespace Demos.ATC.Marking

/-- A closed interval of clock words. -/
structure Interval where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

def Interval.Contains (i : Interval) (t : UInt64) : Prop := i.lo ≤ t ∧ t ≤ i.hi

/-- The two kinds of trusted report. -/
inductive Sighting where
  /-- The controller visually observed the operation in a turn. -/
  | turn
  /-- The operation passed the point. -/
  | passage
  deriving DecidableEq, Repr

structure Report where
  sighting : Sighting
  operation : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  time : Interval
  deriving DecidableEq, Repr

/-- The designated departure operation, the physical runway, the named point, and the observed
entry over the marking. -/
structure Query where
  operation : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  entry : Interval
  deriving DecidableEq, Repr

/-- The report concerns the designated departure on the physical runway, and a passage the named
point. -/
def Report.Qualifies (q : Query) (r : Report) : Prop :=
  r.operation = q.operation ∧ r.airport = q.airport ∧ r.strip = q.strip ∧
    (r.sighting = .turn ∨ r.point = q.point)

instance (q : Query) (r : Report) : Decidable (r.Qualifies q) := by
  unfold Report.Qualifies
  infer_instance

/-- An assignment: the entry's time, a time and a tie order for the report at each index of the
record, and whether a missing observation preceded the entry. -/
structure World where
  entry : UInt64
  time : Nat → UInt64
  first : Nat → Bool
  missing : Bool

/-- Every time lies in its interval, and a complete record has no missing observation. -/
def Admissible (q : Query) (l : List Report) (complete : Bool) (w : World) : Prop :=
  q.entry.Contains w.entry ∧ (∀ k (hk : k < l.length), l[k].time.Contains (w.time k)) ∧
    (complete = true → w.missing = false)

/-- The report at index `k` precedes the entry. -/
def Precedes (w : World) (k : Nat) : Prop :=
  w.time k < w.entry ∨ (w.time k = w.entry ∧ w.first k = true)

/-- The condition holds in the assignment: a missing observation, or a matching report, precedes
the entry. -/
def Holds (q : Query) (l : List Report) (w : World) : Prop :=
  w.missing = true ∨ ∃ k, ∃ hk : k < l.length, l[k].Qualifies q ∧ Precedes w k

inductive Status where
  | met | failed | unknown | inconsistent
  deriving DecidableEq, Repr

/-- The answer of the specification. -/
def Answers (q : Query) (l : List Report) (complete : Bool) : Status → Prop
  | .met => (∃ w, Admissible q l complete w) ∧ ∀ w, Admissible q l complete w → Holds q l w
  | .failed => complete = true ∧ (∃ w, Admissible q l complete w) ∧
      ∀ w, Admissible q l complete w → ¬ Holds q l w
  | .unknown => (∃ w, Admissible q l complete w ∧ Holds q l w) ∧
      ∃ w, Admissible q l complete w ∧ ¬ Holds q l w
  | .inconsistent => ¬ ∃ w, Admissible q l complete w

/-! The crossing model. -/

/-- The physical runway of an airport word and a strip word. -/
def runwayOf (airport strip : UInt64) : Runway := ⟨⟨airport.toNat⟩, ⟨strip.toNat⟩⟩

/-- The plan's designated departure and crossing point are the query's. -/
def Matches (q : Query) (p : Plan) : Prop :=
  p.behind.runway = runwayOf q.airport q.strip ∧ p.behind.operation = ⟨q.operation.toNat⟩ ∧
    p.crossing.point = ⟨runwayOf q.airport q.strip, ⟨q.point.toNat⟩⟩

/-- The crossing model's event of a report, with the plan's aircraft for its operation. -/
def project (p : Plan) (r : Report) : Event :=
  match r.sighting with
  | .turn =>
    .observed (.observedTurn ⟨runwayOf r.airport r.strip, p.behind.aircraft, ⟨r.operation.toNat⟩⟩)
  | .passage =>
    .observed (.passed ⟨runwayOf r.airport r.strip, p.behind.aircraft, ⟨r.operation.toNat⟩⟩
      ⟨runwayOf r.airport r.strip, ⟨r.point.toNat⟩⟩)

/-- Insert a report before the first report that is not later than it. -/
def insertNewest (r : Report) : List Report → List Report
  | [] => [r]
  | x :: xs => if x.time.lo ≤ r.time.lo then r :: x :: xs else x :: insertNewest r xs

/-- The reports, newest first by the start of their intervals. -/
def newestFirst (l : List Report) : List Report := l.foldr insertNewest []

/-- The history surely before the marking: the reports whose intervals end before the entry's
begins, projected, newest first. -/
def history (p : Plan) (q : Query) (l : List Report) : History :=
  (newestFirst (l.filter fun r => decide (r.time.hi < q.entry.lo))).map (project p)

/-- The history possibly before the marking: the reports whose intervals begin no later than the
entry's ends, projected, newest first. -/
def possibleHistory (p : Plan) (q : Query) (l : List Report) : History :=
  (newestFirst (l.filter fun r => decide (r.time.lo ≤ q.entry.hi))).map (project p)

/-- Every interval is a single time. -/
def Exact (q : Query) (l : List Report) : Prop :=
  q.entry.lo = q.entry.hi ∧ ∀ r ∈ l, r.time.lo = r.time.hi

/-- No matching report has the entry's time. -/
def Separated (q : Query) (l : List Report) : Prop :=
  ∀ r ∈ l, r.Qualifies q → r.time.lo ≠ q.entry.lo

end Demos.ATC.Marking
