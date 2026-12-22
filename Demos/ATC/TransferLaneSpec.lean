module

public import Demos.ATC.ApronSpec
public import Demos.ATC.LaneSpec

@[expose] public section

/-! A local transfer scenario for one exclusive one-lane taxi segment that connects a ramp at each
of its ends, composed from the apron model of `Demos/ATC/ApronSpec.lean` and the lane model of
`Demos/ATC/LaneSpec.lean`.  This is a project model for simulation: it makes no claim of fairness
and none about the prevention of accidents.

A movement names one party of the apron model, a participant or the work party as one assessed
group, and a request of the lane model: a positive identity, the end of the segment at which the
party waits on the ramp, and the host's facts on position, vehicle eligibility, priority, the far
exit, and their time.  Its party, identity, and end are fixed.  The request's clearance field is
the host's and counts for nothing: at each proposal the transfer replaces it by entry exactly when
the party is `Ready` on the apron history before the proposal, and by none otherwise.  `Ready`
holds when the party is present on the ramp, its entry onto the ramp is not unresolved, it still
has the evidence that its entry onto the ramp would need, it is not on the movement area, and its
entry onto the movement area is authorized, all by the apron model on the same prefix.  The rule
serves this local transfer only.

A history of the transfer interleaves area observations, which are facts of the apron model, with
the events of the segment: closure, reopening, verified exit, sighting, verified clear, and
proposal.  `areaOf` gives its apron history and `laneOf` its lane history, in which each proposal
carries the movements' requests with the replaced clearances (`derive`).  The criteria of each model
then apply unchanged to its own history: a decision is checked again at every proposal, also for
a movement that waits from an earlier one; an area observation, among them an entry without
authority and a loss or a restoration of evidence, changes neither the segment's state nor its
holder; and only a lane event changes the segment.  A movement that leaves the segment past its
own end keeps it, as in the lane model, until its verified exit at the far end, also when its
party does not return.  When its party enters the segment again, it needs no new grant; the apron
history records whether that entry onto the movement area had its evidence, and no decision checks
it.  The model has no tow or escorted movement: a movement names one party, so another party that
accompanies it on the segment, such as a towing tug or an escort, is outside a grant, and the lane
host's duty (8) excludes its entry.

The trusted inputs, which no check of the model establishes, are those of the apron model and the
duties of the lane model's host, unchanged, and these:

1. A transfer history covers one visit of the apron model: it starts at the start of the visit,
   when the segment enters service, closed, and holds every area observation that the apron
   model's host reports and every event of the segment, each once and in the order in which it
   happened.  A later visit needs a new transfer history, in which the segment enters service
   again.
2. Each movement has a positive identity that no other movement has, and its party and end are
   the same at every proposal that lists it.  A movement waits from its request until its grant
   or its withdrawal by the host, which withdraws it at the latest when its party leaves the ramp
   at the movement's end, and a party has at most one waiting movement.  The queue of a proposal
   holds every waiting movement once and no other movement, in the priority order.
3. The apron model's ramp stands for the ramps at both ends, and its movement area includes the
   segment: a party that enters the segment from a ramp enters the movement area, and one that
   leaves it past an end enters the ramp at that end.  A party with a waiting movement that the
   apron history shows on the ramp is on the ramp at the movement's end.
4. The host establishes which observations refer to the segment: an exit is verified and names
   the movement whose party left past that end, every person or vehicle on the segment outside a
   grant is sighted before the next proposal, also when the apron history records its entry onto
   the movement area, a departure from the segment outside a grant is no exit, and a clear
   verifies that no person or vehicle outside a grant remains on the segment.
5. The host assesses the position, the vehicle's eligibility, the priority, and the far exit of
   each request, with their time, and supplies the clock of each proposal. -/

namespace Demos.ATC.TransferLane

/-- A queued movement: the apron party that moves and its lane request, whose clearance field the
transfer replaces. -/
structure Movement where
  party : Apron.Party
  request : Lane.Request
  deriving DecidableEq, Repr, Inhabited

/-- An event of the transfer: an area observation, an event of the segment, or a proposal with
its queue of movements. -/
inductive Event where
  | area (f : Apron.Fact)
  | close
  | reopen
  | exit (id : UInt64) (side : Lane.End)
  | sight
  | clear
  | propose (c : Lane.Clock) (q : List Movement)
  deriving DecidableEq, Repr

/-- The apron history of a transfer history, newest first. -/
def areaOf : List Event → List Apron.Fact
  | [] => []
  | .area f :: h => f :: areaOf h
  | _ :: h => areaOf h

/-- The area evidence for a transfer of the party `p` after the apron history `h`. -/
structure Ready (a : Apron.Airport) (h : List Apron.Fact) (p : Apron.Party) : Prop where
  onRamp : Apron.Present h p .ramp
  resolved : ¬ Apron.Unresolved a h p .ramp
  rampEvidence : Apron.Authorized a h p .ramp
  offMovement : ¬ Apron.Present h p .movement
  movementEntry : Apron.Authorized a h p .movement

open Classical in
/-- The lane request of `m` with its clearance replaced: entry when the party is `Ready` after the
apron history `h`, and none otherwise. -/
noncomputable def derive (a : Apron.Airport) (h : List Apron.Fact) (m : Movement) :
    Lane.Request :=
  { m.request with clearance := if Ready a h m.party then .entry else .none }

/-- The lane history of a transfer history, newest first: the events of the segment, with each
proposal's requests derived on the apron history before it. -/
noncomputable def laneOf (a : Apron.Airport) : List Event → List Lane.Event
  | [] => []
  | .area _ :: h => laneOf a h
  | .close :: h => .close :: laneOf a h
  | .reopen :: h => .reopen :: laneOf a h
  | .exit i s :: h => .exit i s :: laneOf a h
  | .sight :: h => .sight :: laneOf a h
  | .clear :: h => .clear :: laneOf a h
  | .propose c q :: h => .propose c (q.map (derive a (areaOf h))) :: laneOf a h

/-- `m` qualifies for the segment at `c` after the apron history `h`: its party is `Ready`, and
its request has an identity and fresh facts of a determined position, an eligible vehicle, a
place in the priority order, and a free far exit. -/
structure Qualifies (a : Apron.Airport) (h : List Apron.Fact) (c : Lane.Clock) (m : Movement) :
    Prop where
  ready : Ready a h m.party
  identified : m.request.id ≠ 0
  located : m.request.located = true
  vehicle : m.request.vehicle = true
  ranked : m.request.ranked = true
  exit : m.request.exit = .free
  fresh : m.request.Fresh c

/-- `m` is the first movement of the queue `q` that qualifies. -/
def FirstQualified (a : Apron.Airport) (h : List Apron.Fact) (c : Lane.Clock) (q : List Movement)
    (m : Movement) : Prop :=
  ∃ pre post, q = pre ++ m :: post ∧ Qualifies a h c m ∧ ∀ y ∈ pre, ¬ Qualifies a h c y

/-- A proposal at `c` with the queue `q` after the transfer history `h` selects `m`: the segment
is free after the lane history, and `m` is the first movement of the queue that qualifies on the
apron history. -/
def Selects (a : Apron.Airport) (h : List Event) (c : Lane.Clock) (q : List Movement)
    (m : Movement) : Prop :=
  Lane.Free (laneOf a h) ∧ FirstQualified a (areaOf h) c q m

/-- The identities of the queue are distinct. -/
def Distinct (q : List Movement) : Prop := (q.map (·.request.id)).Nodup

end Demos.ATC.TransferLane
