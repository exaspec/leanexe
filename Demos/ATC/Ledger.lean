module

public import Demos.ATC.LedgerSpec

@[expose] public section

/-! The ledger's machine.  The state holds one owner for each runway key and two flags for each
visit key: whether the visit has an open duty and whether it was ever granted or observed opening.
Every decision reads a bounded part of it, so a caller that keeps the owners and flags of
arbitrarily many runways and visits can make each call with a fixed number of words:

* `observeSlot`: one visit's flags and one observation,
* `gather`: the worst result so far and one check,
* `Tally.add`: a roster's tally, one listed visit's runway, and its flags,
* `grantReply`: the runway's stored owner, the visit's flags, the tally, and the worst result,
* `releaseReply`: the runway's stored owner, the visit's key and flags, and the worst result.

Both decisions read the owner that the ledger stored and compare it themselves, so no caller's
claim about a prior owner enters a decision.  A caller that keeps the tables passes back the owner
and flags that the previous calls returned, unchanged.

`step` composes these on a state of tables and `run` folds it over a history from the empty
state, with no counter, clock, or other value that could wrap around.  The proofs relate it to the
records of `labels`. -/

namespace Demos.ATC.Ledger

/-- The flags of one visit.  `used` stays set forever. -/
structure Slot where
  opened : Bool := false
  used : Bool := false
  deriving DecidableEq, Repr

/-- A roster's fold: whether the caller stated it complete, and whether a listed visit of the
runway has an open duty. -/
structure Tally where
  complete : Bool
  duty : Bool
  deriving DecidableEq, Repr

variable {ρ κ : Type}

def Tally.start (complete : Bool) : Tally := ⟨complete, false⟩

/-- One listed visit, with its bound runway and its flags, for the tally of runway `r`.  A visit of
another runway changes nothing. -/
def Tally.add [DecidableEq ρ] (r : ρ) (t : Tally) (runway : ρ) (s : Slot) : Tally :=
  if runway = r then { t with duty := t.duty || s.opened } else t

/-- An opening observation opens the duty and uses the visit.  Every other observation leaves the
flags. -/
def observeSlot (s : Slot) (o : Observation) : Slot :=
  if o.opens then ⟨true, true⟩ else s

def grantReply (owner : Option κ) (s : Slot) (t : Tally) (worst : Result) : Reply :=
  if s.used then .reused
  else if !t.complete then .incomplete
  else if worst != .met then .unendorsed worst
  else if owner.isSome then .held
  else if t.duty then .outstanding
  else .granted

def releaseReply [DecidableEq κ] (owner : Option κ) (k : κ) (s : Slot) (worst : Result) : Reply :=
  if !(decide (owner = some k) || s.opened) then .unmatched
  else if worst != .met then .unendorsed worst
  else .reconciled

def grantSlot (s : Slot) : Slot := { s with used := true }

def releaseSlot (s : Slot) : Slot := { s with opened := false }

/-- The owner after a reconciliation of `k`: free when `k` held it, unchanged otherwise. -/
def releaseOwner [DecidableEq κ] (owner : Option κ) (k : κ) : Option κ :=
  if owner = some k then none else owner

structure State (ρ κ : Type) where
  owner : ρ → Option κ
  slot : κ → Slot

def State.empty : State ρ κ := ⟨fun _ => none, fun _ => {}⟩

def put {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

variable [DecidableEq ρ] [DecidableEq κ]

/-- The tally of the roster for runway `r`. -/
def State.tally (bind : κ → Visit ρ) (st : State ρ κ) (r : ρ) (roster : List κ)
    (complete : Bool) : Tally :=
  roster.foldl (fun t j => t.add r (bind j).runway (st.slot j)) (Tally.start complete)

def step (bind : κ → Visit ρ) (st : State ρ κ) : Input ρ κ → State ρ κ × Reply
  | .observe k o => (⟨st.owner, put st.slot k (observeSlot (st.slot k) o)⟩, .recorded)
  | .notice .. => (st, .recorded)
  | .propose k roster complete cs =>
    let r := (bind k).runway
    let reply := grantReply (st.owner r) (st.slot k) (st.tally bind r roster complete) (summary cs)
    if reply = .granted then
      (⟨put st.owner r (some k), put st.slot k (grantSlot (st.slot k))⟩, reply)
    else (st, reply)
  | .reconcile k cs =>
    let r := (bind k).runway
    let reply := releaseReply (st.owner r) k (st.slot k) (summary cs)
    if reply = .reconciled then
      (⟨put st.owner r (releaseOwner (st.owner r) k), put st.slot k (releaseSlot (st.slot k))⟩,
        reply)
    else (st, reply)

def run (bind : κ → Visit ρ) (h : List (Input ρ κ)) : State ρ κ :=
  h.foldl (fun st x => (step bind st x).1) State.empty

/-- The reply to an input after a history. -/
def reply (bind : κ → Visit ρ) (h : List (Input ρ κ)) (x : Input ρ κ) : Reply :=
  (step bind (run bind h) x).2

/-- The replies to every input of a history, in order. -/
def replies (bind : κ → Visit ρ) (h : List (Input ρ κ)) : List Reply :=
  (h.foldl (fun (acc : State ρ κ × List Reply) x =>
    ((step bind acc.1 x).1, acc.2 ++ [(step bind acc.1 x).2])) (State.empty, [])).2

end Demos.ATC.Ledger
