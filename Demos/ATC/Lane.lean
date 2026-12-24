module

public import Demos.ATC.LaneSpec

@[expose] public section

/-! The executable decision for one segment.  `reason` checks one request, `blocker` checks the
segment, and `pick` is the step of a fold that keeps the first eligible request of the caller's
list.  `step` processes one event, and `run` processes a history, newest first.  The state holds
words and flags of fixed size: the holder's identity, 0 when the segment is free, and its end. -/

namespace Demos.ATC.Lane

/-- The answer of a check: `ok`, or the first failed condition. -/
inductive Reason where
  | ok
  | closed
  | intruded
  | occupied
  | identity
  | clearance
  | position
  | vehicle
  | priority
  | exit
  | stale
  deriving DecidableEq, Repr, Inhabited

/-- The state of the segment. -/
structure State where
  closed : Bool
  holder : UInt64
  side : End
  intruded : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The segment entering service: closed, free, and without an incursion. -/
def initial : State := ⟨true, 0, .a, false⟩

/-- The first failed check of the request `x` at `c`, or `ok`. -/
def reason (c : Clock) (x : Request) : Reason :=
  if x.id = 0 then .identity
  else if x.clearance = .entry then
    if x.located = true then
      if x.vehicle = true then
        if x.ranked = true then
          if x.exit = .free then
            if x.asOf ≤ c.now ∧ c.now - x.asOf ≤ c.limit then .ok else .stale
          else .exit
        else .priority
      else .vehicle
    else .position
  else .clearance

/-- The first failed check of the segment, or `ok`. -/
def blocker (s : State) : Reason :=
  if s.closed = true then .closed
  else if s.intruded = true then .intruded
  else if s.holder = 0 then .ok
  else .occupied

/-- A selected movement: the request's identity, 0 when none, and its entry end. -/
structure Choice where
  id : UInt64
  side : End
  deriving DecidableEq, Repr, Inhabited

def Choice.none : Choice := ⟨0, .a⟩

def Request.choice (x : Request) : Choice := ⟨x.id, x.side⟩

/-- The fold step: keep a selected movement, or select `x` when it is eligible. -/
def pick (c : Clock) (ch : Choice) (x : Request) : Choice :=
  if ch.id = 0 then (if reason c x = .ok then x.choice else ch) else ch

/-- The first eligible request of `q`. -/
def select (c : Clock) (q : List Request) : Choice :=
  q.foldl (pick c) .none

/-- The movement that a proposal of `q` at `c` grants in the state `s`. -/
def decision (s : State) (c : Clock) (q : List Request) : Choice :=
  if blocker s = .ok then select c q else .none

/-- Grant the segment to the selected movement when the segment allows it. -/
def admit (s : State) (ch : Choice) : State :=
  if ch.id = 0 then s
  else if blocker s = .ok then { s with holder := ch.id, side := ch.side }
  else s

/-- Free the segment when `id` names the holder and `side` is the holder's far end. -/
def release (s : State) (id : UInt64) (side : End) : State :=
  if id = s.holder ∧ side = s.side.other then { s with holder := 0 } else s

def step (s : State) : Event → State
  | .close => { s with closed := true }
  | .reopen => { s with closed := false }
  | .propose c q => admit s (select c q)
  | .exit id side => release s id side
  | .sight => { s with intruded := true }
  | .clear => { s with intruded := false }

/-- The state after a history, newest first. -/
def run : List Event → State
  | [] => initial
  | e :: h => step (run h) e

end Demos.ATC.Lane
