module

public import Demos.ATC.Routing

@[expose] public section

/-! Progress of one aircraft over directed taxi segments against the route in force.  The caller
supplies reviewed records in time order: each sighting names the physical directed segment that
the aircraft traversed, with its source, its time, whether the segment was closed, and the grant
in force over the segment's runway when the aircraft entered it.  Revisions, completion reports,
and gaps in coverage are records of their own.  This module states the input representation and
an independent specification of the progress that the records establish.  Airport geometry, the
closure table, and the runway's authority are external inputs. -/

namespace Demos.ATC.Routing

/-- The vertex where a step ends. -/
def Step.target : Step → Vertex
  | .taxi w => w
  | .cross w _ => w

/-- The physical directed segment that a step follows from the vertex `v`. -/
def Step.segment (v : Vertex) : Step → Segment
  | .taxi w => ⟨v, w, none⟩
  | .cross w c => ⟨v, w, some c.point⟩

/-- The vertex where the steps from `v` end. -/
def endpoint : Vertex → List Step → Vertex
  | v, [] => v
  | _, s :: rest => endpoint s.target rest

/-- The physical directed segments of the steps from `v`, in order. -/
def segments : Vertex → List Step → List Segment
  | _, [] => []
  | v, s :: rest => s.segment v :: segments s.target rest

/-- `Walk g u es w`: each segment of `es` belongs to `g` and leaves the vertex where the previous
one ends, the first leaves `u`, and the last ends at `w`. -/
inductive Walk (g : Graph) : Vertex → List Segment → Vertex → Prop
  | nil {v : Vertex} : Walk g v [] v
  | cons {e : Segment} {es : List Segment} {w : Vertex} :
    e ∈ g.segments → Walk g e.target es w → Walk g e.source (e :: es) w

end Demos.ATC.Routing

namespace Demos.ATC.Taxi

open Routing

/-- The key of one crossing visit: the aircraft, the number of the route revision, and the
position of the crossing among the crossings of that revision's route, from 0. -/
structure Key where
  aircraft : Aircraft
  revision : Nat
  ordinal : Nat
  deriving DecidableEq, Repr

/-- The grant in force over a physical runway, as the caller read it from the runway's single
authority: none, a departure reservation, or a crossing grant that names one visit and one
point. -/
inductive Grant where
  | vacant
  | reservation (departure : Departure)
  | crossing (key : Key) (point : Point)
  deriving DecidableEq, Repr

/-- The origin of a record, such as a sensor or a controller's visual observation. -/
structure Source where
  key : Nat
  deriving DecidableEq, Repr

/-- A reviewed observation that `aircraft` traversed the physical directed segment `edge`, ending
at its target at `time`.  `closed` states whether the closure table closed the segment, and
`grant` is the grant over the runway of a crossing segment when the aircraft entered it.  The
grant of a plain segment has no effect. -/
structure Sighting where
  aircraft : Aircraft
  edge : Segment
  closed : Bool
  grant : Grant
  source : Source
  time : Nat
  deriving DecidableEq, Repr

/-- A route issued to `aircraft` at `time` with the number `number`, from `start` to `goal`.
`authorized` is the reviewed fact that the controlling position issued it and the pilot read it
back. -/
structure Revision where
  aircraft : Aircraft
  number : Nat
  start : Vertex
  steps : List Step
  goal : Vertex
  authorized : Bool
  time : Nat
  deriving DecidableEq, Repr

/-- One reviewed record.  `reported key time` is the completion report of the crossing visit
`key`.  `gap source time` records a loss of coverage. -/
inductive Record where
  | moved (s : Sighting)
  | revised (r : Revision)
  | reported (key : Key) (time : Nat)
  | gap (source : Source) (time : Nat)
  deriving DecidableEq, Repr

/-- The first failed check of a sighting that starts at the present vertex, in this order: no step
remains, the target vertex, plain against crossing, the runway with its airport and strip, the
crossing point, a closed segment, a completion report due, and the crossing grant. -/
inductive Reason where
  | beyond | target | label | runway | point | closed | reportDue | grant
  deriving DecidableEq, Repr

/-- Why the records stop establishing progress: a gap, a record of another aircraft, a record
earlier than the one before it, a sighting that does not start at the present vertex, which
implies a missing sighting, or an authorized new revision whose route cannot take effect. -/
inductive Cause where
  | gap | aircraft | order | discontinuity | unvalidated
  deriving DecidableEq, Repr

/-- `deviated k r` and `unknown k x` name the record at position `k`, from 0. -/
inductive Status where
  | tracking
  | deviated (index : Nat) (reason : Reason)
  | unknown (index : Nat) (cause : Cause)
  deriving DecidableEq, Repr

/-- The airport, its graph, the aircraft, and the vertex where the aircraft holds before its first
route. -/
structure Config where
  airport : Airport
  graph : Graph
  aircraft : Aircraft
  origin : Vertex

/-- A route in force: the number of its revision, its start, its steps, and its goal. -/
structure Leg where
  number : Nat
  start : Vertex
  steps : List Step
  goal : Vertex
  deriving DecidableEq, Repr

/-- Before the first route the aircraft holds at `v`, under revision 0. -/
def Leg.hold (v : Vertex) : Leg := ⟨0, v, [], v⟩

def Revision.leg (r : Revision) : Leg := ⟨r.number, r.start, r.steps, r.goal⟩

/-- The physical segments of the leg, in order. -/
def Leg.segments (l : Leg) : List Segment := Routing.segments l.start l.steps

/-- The vertex after the first `n` steps. -/
def Leg.vertexAt (l : Leg) (n : Nat) : Vertex := endpoint l.start (l.steps.take n)

/-- The number of crossings among the first `n` steps. -/
def Leg.crossings (l : Leg) (n : Nat) : Nat := ((l.steps.take n).filterMap Step.crossing).length

/-- The key that a crossing after the first `n` steps of the leg needs. -/
def Leg.key (c : Config) (l : Leg) (n : Nat) : Key := ⟨c.aircraft, l.number, l.crossings n⟩

/-! ## Specification -/

/-- The sighting `s` continues the route when it traverses the expected segment, the segment is
open, and a crossing has no completion report due and is under the grant of `key` at the
segment's point. -/
def Continues (expected : Option Segment) (key : Key) (due : Option Key) (s : Sighting) : Prop :=
  expected = some s.edge ∧ s.closed = false ∧
    ∀ p, s.edge.crosses = some p → due = none ∧ s.grant = .crossing key p

/-- The sighting `s`, which starts at the source of the expected segment if there is one, departs
from the route for the reason `r`: the checks before `r` in the order of `Reason` pass and the
check of `r` fails. -/
def Departs (expected : Option Segment) (key : Key) (due : Option Key) (s : Sighting) :
    Reason → Prop
  | .beyond => expected = none
  | .target => ∃ e, expected = some e ∧ s.edge.source = e.source ∧ s.edge.target ≠ e.target
  | .label => ∃ e, expected = some e ∧ s.edge.source = e.source ∧ s.edge.target = e.target ∧
      (s.edge.crosses = none ∧ e.crosses ≠ none ∨ s.edge.crosses ≠ none ∧ e.crosses = none)
  | .runway => ∃ e p q, expected = some e ∧ s.edge = ⟨e.source, e.target, some p⟩ ∧
      e.crosses = some q ∧ p.runway ≠ q.runway
  | .point => ∃ e p q, expected = some e ∧ s.edge = ⟨e.source, e.target, some p⟩ ∧
      e.crosses = some q ∧ p.runway = q.runway ∧ p.intersection ≠ q.intersection
  | .closed => expected = some s.edge ∧ s.closed = true
  | .reportDue => expected = some s.edge ∧ s.closed = false ∧ s.edge.crosses ≠ none ∧
      due ≠ none
  | .grant => ∃ p, expected = some s.edge ∧ s.closed = false ∧ s.edge.crosses = some p ∧
      due = none ∧ s.grant ≠ .crossing key p

/-- The revision is authorized and newer than the leg `l`. -/
def Issued (l : Leg) (r : Revision) : Prop := r.authorized = true ∧ l.number < r.number

/-- The revision starts at `v` and is a route of the graph, which belongs to the airport. -/
def Fits (c : Config) (v : Vertex) (r : Revision) : Prop :=
  r.start = v ∧ c.graph.airport = c.airport.name ∧
    ∃ reqs, Route c.airport c.graph r.start r.steps r.goal reqs

/-- A revision takes effect after the leg `l` at the vertex `v` when it is authorized, newer than
`l`, starts at `v`, and is a route of the graph, which belongs to the airport. -/
def Admits (c : Config) (l : Leg) (v : Vertex) (r : Revision) : Prop := Issued l r ∧ Fits c v r

/-- One record of progress after `n` steps of the leg `l`, with the completion report of `due`
outstanding and the last record at time `t`.  A sighting that continues the route takes a step,
and a crossing makes its key due.  An admitted revision starts its leg at step 0 and leaves the
due report outstanding.  A revision that is unauthorized or not newer than `l` changes nothing.
A completion report of the aircraft discharges the due key that it names, and any other report
of the aircraft changes nothing. -/
inductive Next (c : Config) (l : Leg) (n : Nat) (due : Option Key) (t : Nat) :
    Record → Leg → Nat → Option Key → Nat → Prop
  | moved (s : Sighting) : s.aircraft = c.aircraft → t ≤ s.time →
    Continues l.segments[n]? (l.key c n) due s →
    Next c l n due t (.moved s) l (n + 1)
      (if s.edge.crosses = none then due else some (l.key c n)) s.time
  | revised (r : Revision) : r.aircraft = c.aircraft → t ≤ r.time →
    Admits c l (l.vertexAt n) r → Next c l n due t (.revised r) r.leg 0 due r.time
  | ignored (r : Revision) : r.aircraft = c.aircraft → t ≤ r.time → ¬ Issued l r →
    Next c l n due t (.revised r) l n due r.time
  | reported (key : Key) (time : Nat) : key.aircraft = c.aircraft → t ≤ time →
    Next c l n due t (.reported key time) l n (if due = some key then none else due) time

/-- `Tracks c rs l n due t`: from the hold at the origin, every record of `rs` is progress, and
the records end after `n` steps of the leg `l`, with `due` outstanding, at time `t`. -/
inductive Tracks (c : Config) : List Record → Leg → Nat → Option Key → Nat → Prop
  | start : Tracks c [] (.hold c.origin) 0 none 0
  | next {rs : List Record} {l l' : Leg} {n n' : Nat} {due due' : Option Key} {t t' : Nat}
    {x : Record} :
    Tracks c rs l n due t → Next c l n due t x l' n' due' t' → Tracks c (rs ++ [x]) l' n' due' t'

/-- The record `x`, after `n` steps of the leg `l` and a last record at time `t`, is no evidence
of progress for the cause `y`: a gap, a record of another aircraft, a record of the aircraft
earlier than `t`, a sighting in time order that does not start at the present vertex, or an
authorized revision newer than `l`, in time order, that does not start at the present vertex or
is no route of the graph. -/
def Faulty (c : Config) (l : Leg) (n t : Nat) : Record → Cause → Prop
  | .gap _ _, y => y = .gap
  | .moved s, .aircraft => s.aircraft ≠ c.aircraft
  | .moved s, .order => s.aircraft = c.aircraft ∧ s.time < t
  | .moved s, .discontinuity => s.aircraft = c.aircraft ∧ t ≤ s.time ∧
      s.edge.source ≠ l.vertexAt n
  | .revised r, .aircraft => r.aircraft ≠ c.aircraft
  | .revised r, .order => r.aircraft = c.aircraft ∧ r.time < t
  | .revised r, .unvalidated => r.aircraft = c.aircraft ∧ t ≤ r.time ∧ Issued l r ∧
      ¬ Fits c (l.vertexAt n) r
  | .reported key _, .aircraft => key.aircraft ≠ c.aircraft
  | .reported key time, .order => key.aircraft = c.aircraft ∧ time < t
  | _, _ => False

/-- The status that the records establish.  `tracking`: every record is progress.  `deviated k
r`: the records before position `k` are progress, and the record at `k` is a sighting of the
aircraft in time order that starts at the present vertex and departs from the route for the
reason `r`.  `unknown k y`: the records before `k` are progress, and the record at `k` is faulty
for the cause `y`. -/
def Judged (c : Config) (rs : List Record) : Status → Prop
  | .tracking => ∃ l n due t, Tracks c rs l n due t
  | .deviated k r => ∃ l n due t s, Tracks c (rs.take k) l n due t ∧ rs[k]? = some (.moved s) ∧
      s.aircraft = c.aircraft ∧ t ≤ s.time ∧ s.edge.source = l.vertexAt n ∧
      Departs l.segments[n]? (l.key c n) due s r
  | .unknown k y => ∃ l n due t x, Tracks c (rs.take k) l n due t ∧ rs[k]? = some x ∧
      Faulty c l n t x y

/-- The segments of the sightings, in order. -/
def edges (rs : List Record) : List Segment :=
  rs.filterMap fun | .moved s => some s.edge | _ => none

/-- The grants of the crossing sightings, in order. -/
def crossingGrants (rs : List Record) : List Grant :=
  rs.filterMap fun | .moved s => if s.edge.crosses = none then none else some s.grant | _ => none

/-- The grant for each crossing requirement of the leg's route, in order: the visit with its
position among the crossings, at the requirement's point. -/
def Leg.grants (c : Config) (l : Leg) (reqs : List Requirement) : List Grant :=
  reqs.mapIdx fun i q => .crossing ⟨c.aircraft, l.number, i⟩ q.crossing.point

end Demos.ATC.Taxi
