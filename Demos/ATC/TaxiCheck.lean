module

public import Demos.ATC.Taxi

@[expose] public section

/-! The executable monitor of taxi progress.  `judge` checks one sighting against the expected
segment, the key that a crossing needs, whether a completion report is due, the closure, and the
grant, and returns the first failed check.  `step` processes one record, and `run` processes
records oldest first from the hold at the origin.  A status other than `tracking` is final. -/

namespace Demos.ATC.Taxi

open Routing

/-- The first failed check of the observed segment `edge`, which starts at the present vertex,
against the expected segment, in the order of `Reason`, or `none` when the sighting continues the
route.  `due` states that a completion report is outstanding. -/
def judge (expected : Option Segment) (key : Key) (due : Bool) (edge : Segment) (closed : Bool)
    (grant : Grant) : Option Reason :=
  match expected with
  | none => some .beyond
  | some e =>
    if edge.target ≠ e.target then some .target
    else
      match edge.crosses with
      | none =>
        match e.crosses with
        | none => if closed then some .closed else none
        | some _ => some .label
      | some p =>
        match e.crosses with
        | none => some .label
        | some q =>
          if p.runway ≠ q.runway then some .runway
          else if p.intersection ≠ q.intersection then some .point
          else if closed then some .closed
          else if due then some .reportDue
          else if grant ≠ .crossing key q then some .grant
          else none

/-- The monitor's state: the leg in force, the steps taken, the present vertex, the crossings
taken, the outstanding completion report, the time of the last record, the number of records,
and the status. -/
structure Monitor where
  leg : Leg
  taken : Nat
  present : Vertex
  crossed : Nat
  due : Option Key
  clock : Nat
  count : Nat
  status : Status
  deriving DecidableEq, Repr

def initial (c : Config) : Monitor := ⟨.hold c.origin, 0, c.origin, 0, none, 0, 0, .tracking⟩

def Monitor.expected (m : Monitor) : Option Segment :=
  m.leg.steps[m.taken]?.map (Step.segment m.present)

def Monitor.key (c : Config) (m : Monitor) : Key := ⟨c.aircraft, m.leg.number, m.crossed⟩

/-- A record of another aircraft or a record earlier than the last one. -/
def fault (c : Config) (clock : Nat) (aircraft : Aircraft) (time : Nat) : Option Cause :=
  if aircraft ≠ c.aircraft then some .aircraft else if time < clock then some .order else none

def issued (m : Monitor) (r : Revision) : Bool := r.authorized && decide (m.leg.number < r.number)

def fits (c : Config) (m : Monitor) (r : Revision) : Bool :=
  decide (r.start = m.present) && (validate c.airport c.graph r.start r.steps r.goal).isSome

def observe (c : Config) (m : Monitor) (s : Sighting) : Monitor :=
  match judge m.expected (m.key c) m.due.isSome s.edge s.closed s.grant with
  | some r => { m with status := .deviated m.count r }
  | none =>
    if s.edge.crosses = none then
      { m with taken := m.taken + 1, present := s.edge.target, clock := s.time }
    else
      { m with taken := m.taken + 1, present := s.edge.target, crossed := m.crossed + 1,
               due := some (m.key c), clock := s.time }

def advance (c : Config) (m : Monitor) : Record → Monitor
  | .moved s =>
    match fault c m.clock s.aircraft s.time with
    | some y => { m with status := .unknown m.count y }
    | none =>
      if s.edge.source ≠ m.present then { m with status := .unknown m.count .discontinuity }
      else observe c m s
  | .revised r =>
    match fault c m.clock r.aircraft r.time with
    | some y => { m with status := .unknown m.count y }
    | none =>
      if issued m r then
        if fits c m r then { m with leg := r.leg, taken := 0, crossed := 0, clock := r.time }
        else { m with status := .unknown m.count .unvalidated }
      else { m with clock := r.time }
  | .reported key time =>
    match fault c m.clock key.aircraft time with
    | some y => { m with status := .unknown m.count y }
    | none => { m with due := if m.due = some key then none else m.due, clock := time }
  | .gap _ _ => { m with status := .unknown m.count .gap }

def step (c : Config) (m : Monitor) (x : Record) : Monitor :=
  match m.status with
  | .tracking => { advance c m x with count := m.count + 1 }
  | _ => { m with count := m.count + 1 }

def run (c : Config) (rs : List Record) : Monitor := rs.foldl (step c) (initial c)

/-- The leg of a route revision is complete: every step is taken and no record has failed. -/
def Monitor.complete (m : Monitor) : Bool :=
  m.status == .tracking && m.leg.number != 0 && m.taken == m.leg.steps.length

end Demos.ATC.Taxi
