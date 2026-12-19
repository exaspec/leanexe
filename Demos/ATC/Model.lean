module

public import LeanExe.Base

@[expose] public section

/-! Identities and events for one coordinated crossing of an active runway.
The airport supplies the table of active crossing points and controller assignments.
A plan fixes the participants for one episode. Event order is logical time. -/

namespace Demos.ATC

inductive Kind where
  | airport | runway | intersection | aircraft | position | operation

/-- Keys belong to distinct domains. The host assigns fresh operation keys even
for successive departures of the same aircraft. -/
structure Id (kind : Kind) where
  key : Nat
  deriving DecidableEq, Repr

abbrev Aircraft := Id .aircraft
abbrev Position := Id .position

/-- One physical runway, shared by both directions. -/
structure Runway where
  airport : Id .airport
  strip : Id .runway
  deriving DecidableEq, Repr

structure Point where
  runway : Runway
  intersection : Id .intersection
  deriving DecidableEq, Repr

structure Assignment where
  point : Point
  localControl : Position
  issuingControl : Position
  deriving DecidableEq, Repr

structure Airport where
  name : Id .airport
  active : List Assignment
  deriving Repr

structure Departure where
  runway : Runway
  aircraft : Aircraft
  operation : Id .operation
  deriving DecidableEq, Repr

structure Crossing where
  point : Point
  aircraft : Aircraft
  issuer : Position
  deriving DecidableEq, Repr

structure Plan where
  crossing : Crossing
  localControl : Position
  behind : Departure
  deriving DecidableEq, Repr

def Plan.assignment (p : Plan) : Assignment :=
  ⟨p.crossing.point, p.localControl, p.crossing.issuer⟩

/-- The supported profile uses two positions, a distinct crossing aircraft and
one designated departure on the active runway. -/
def Plan.Valid (p : Plan) (a : Airport) : Prop :=
  p.crossing.point.runway.airport = a.name ∧ p.assignment ∈ a.active ∧
  p.localControl ≠ p.crossing.issuer ∧ p.behind.runway = p.crossing.point.runway ∧
  p.crossing.aircraft ≠ p.behind.aircraft

instance (p : Plan) (a : Airport) : Decidable (p.Valid a) := by
  unfold Plan.Valid
  infer_instance

/-- Observations are supplied by a trusted adapter. A verbal approval records
the word CROSS, runway, point, parties and the resolved operation binding.
An unresolved binding, loss of coverage or an external conflicting instruction
must produce a gap. Withdrawal and supersession are scoped to this episode. -/
inductive Observation where
  | verbalCross (terms : Plan)
  | withdraw
  | passed (departure : Departure) (point : Point)
  | observedTurn (departure : Departure)
  | holdShort (aircraft : Aircraft) (runway : Runway)
  | readback (aircraft : Aircraft) (runway : Runway)
  | clear (crossing : Crossing)
  | gap
  deriving DecidableEq, Repr

/-- A crossing candidate, a completion notice for this plan, or a reservation
for the next departure. A reservation alone never grants takeoff clearance. -/
inductive Action where
  | cross (movement : Crossing) (conditionalOnTraffic : Bool)
  | reportComplete
  | reserveDeparture (departure : Departure)
  deriving DecidableEq, Repr

inductive Event where
  | observed (fact : Observation)
  | committed (action : Action)
  deriving DecidableEq, Repr

/-- Newest event first. A committed crossing is charged as soon as accepted,
even if the aircraft is stationary. -/
abbrev History := List Event

end Demos.ATC
