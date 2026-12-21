module

public import LeanExe.Base

@[expose] public section

/-! One physical taxiway segment wide enough for one vehicle, entered from either end.  This is a
project model of a lane assignment, not an FAA priority rule.  FAA JO 7110.65BB Change 3,
effective July 9, 2026, paragraphs 3-1-1, 3-1-7, and 3-7-2, require known traffic, position
determination, and appropriate instructions.  The caller establishes the external facts:
upstream authorization, verified exits, observation accuracy, the movement area boundary, vehicle
eligibility, and the priority order.

A request names one movement through the segment from the end where the vehicle waits to the
other end.  Its identity is a positive word that no other request uses.  The caller keeps the
waiting requests in a list in the supplied priority order, and a proposal asks for the segment to
go to the first eligible request of that list.  A history lists the segment's events newest first
and starts when the segment enters service, closed.

The theorems hold for every history and list that the caller supplies.  They describe the physical
segment under these assumptions, which no check of this model establishes: the history holds every
closure, reopening, proposal, verified exit, sighting, and verification of a clear segment since
the segment entered service, in order; the list holds every waiting request once, in the priority
order; the facts of each request held at its time `asOf` and hold for `limit` time units after it;
the clock's `now` is the time of the decision, on a clock that does not run backward; and the
exit evidence `exit id side` names the request of the vehicle that left, with identities that no
two movements share. -/

namespace Demos.ATC.Lane

/-- The two ends of the segment. -/
inductive End where
  | a
  | b
  deriving DecidableEq, Repr, Inhabited

/-- The end opposite `e`. -/
def End.other : End → End
  | .a => .b
  | .b => .a

/-- The upstream authorization that a request holds.  Pushback approval at a gate, or a tug
attached at a gate, authorizes no entry to the movement area. -/
inductive Clearance where
  | none
  | pushback
  | entry
  deriving DecidableEq, Repr, Inhabited

/-- The observed state of the end where a movement would leave the segment. -/
inductive Exit where
  | unknown
  | blocked
  | free
  deriving DecidableEq, Repr, Inhabited

/-- A request to move through the segment from `side` to `side.other`, with the caller's facts as
of the time `asOf`: the upstream authorization, whether the vehicle's position at `side` is
determined, whether the vehicle may use the segment, whether the request has a place in the
priority order, and the state of the far end. -/
structure Request where
  id : UInt64
  side : End
  clearance : Clearance
  located : Bool
  vehicle : Bool
  ranked : Bool
  exit : Exit
  asOf : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The time of a decision and the largest age of facts that it accepts. -/
structure Clock where
  now : UInt64
  limit : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The facts of `x` are no later than the decision and no older than the limit. -/
def Request.Fresh (c : Clock) (x : Request) : Prop :=
  x.asOf.toNat ≤ c.now.toNat ∧ c.now.toNat - x.asOf.toNat ≤ c.limit.toNat

/-- A request that the segment may serve, apart from the segment's own state. -/
structure Eligible (c : Clock) (x : Request) : Prop where
  identified : x.id ≠ 0
  authorized : x.clearance = .entry
  located : x.located = true
  vehicle : x.vehicle = true
  ranked : x.ranked = true
  exit : x.exit = .free
  fresh : x.Fresh c

/-- `x` is the first eligible entry of the list `q`. -/
def First (c : Clock) (q : List Request) (x : Request) : Prop :=
  ∃ pre post, q = pre ++ x :: post ∧ Eligible c x ∧ ∀ y ∈ pre, ¬ Eligible c y

/-- An event of the segment.  `propose c q` asks for the segment to go to the first eligible
request of `q` at `c`.  `exit id side` is verified evidence that the vehicle of request `id` left
the segment past the end `side`: the host attributes the exit to the request, and identities are
never reused.  `sight` is a verified sighting of a vehicle without a grant on the segment, and
`clear` verifies that no such vehicle remains. -/
inductive Event where
  | close
  | reopen
  | propose (c : Clock) (q : List Request)
  | exit (id : UInt64) (side : End)
  | sight
  | clear
  deriving DecidableEq, Repr, Inhabited

/-- `h` holds an `a` with no `b` after it. -/
def Since (a b : Event) (h : List Event) : Prop :=
  ∃ newer older, h = newer ++ a :: older ∧ b ∉ newer

/-- The segment is open: reopened and not closed since. -/
def Opened (h : List Event) : Prop := Since .reopen .close h

/-- A vehicle without a grant was sighted and the segment has not been verified clear since. -/
def Intruded (h : List Event) : Prop := Since .sight .clear h

/-- `e` is the verified exit of `x` at its far end. -/
def Releases (x : Request) (e : Event) : Prop := e = .exit x.id x.side.other

/-- `x` holds the segment after `h`: a proposal granted `x` on an open segment without an
incursion or a holder, with `x` the first eligible request of the proposal's list, and no later
event was the verified exit of `x` at its far end. -/
def Holds : List Event → Request → Prop
  | [], _ => False
  | e :: h, x =>
    (∃ c q, e = .propose c q ∧ (Opened h ∧ ¬ Intruded h ∧ ∀ y, ¬ Holds h y) ∧ First c q x) ∨
      (Holds h x ∧ ¬ Releases x e)

/-- The segment is open, without an incursion, and without a holder. -/
def Free (h : List Event) : Prop := Opened h ∧ ¬ Intruded h ∧ ∀ y, ¬ Holds h y

/-- A proposal `propose c q` after `h` grants the segment to `x`. -/
def Grants (h : List Event) (c : Clock) (q : List Request) (x : Request) : Prop :=
  Free h ∧ First c q x

/-- A proposal of `h` granted the segment to `x`. -/
def Granted (h : List Event) (x : Request) : Prop :=
  ∃ newer c q older, h = newer ++ .propose c q :: older ∧ Grants older c q x

/-- Each grant of `h` names an identity that no earlier grant of `h` named. -/
def Unique (h : List Event) : Prop :=
  ∀ newer c q older x, h = newer ++ .propose c q :: older → Grants older c q x →
    ∀ y, Granted older y → y.id ≠ x.id

end Demos.ATC.Lane
