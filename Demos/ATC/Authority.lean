module

public import Demos.ATC.Safety

@[expose] public section

/-! One serialized authority per airport.  Each episode key denotes one
immutable plan.  Both runway directions use the physical strip as key. -/

namespace Demos.ATC.Authority

structure Setup (ι : Type) where
  field : Airport
  plan : ι → Plan

inductive Owner (ι : Type) where
  | crossing (episode : ι)
  | departure (episode : ι) (aircraft : Aircraft) (operation : Id .operation)
  deriving DecidableEq, Repr

inductive Change (ι : Type) where
  | keep
  | grant (strip : Runway) (owner : Owner ι)
  | release (strip : Runway) (owner : Owner ι)
  deriving DecidableEq, Repr

/-- A release records external confirmation that a particular departure
reservation has ended.  The local episode keeps its reservation history. -/
inductive Message where
  | observe (fact : Observation)
  | propose (cmd : Action)
  | releaseDeparture (d : Departure)
  deriving DecidableEq, Repr

structure Request (ι : Type) where
  episode : ι
  message : Message
  deriving DecidableEq, Repr

structure Book (ι : Type) where
  states : ι → State
  slots : Runway → Option (Owner ι)

inductive Reply where
  | ok
  | refused (reason : Decision)
  | conflict
  deriving DecidableEq, Repr

variable {ι : Type}

def empty : Book ι := ⟨fun _ => initial, fun _ => none⟩

def Request.change (q : Request ι) (c : Setup ι) : Change ι :=
  match q.message with
  | .observe _ => .keep
  | .propose (.cross x _) => .grant x.point.runway (.crossing q.episode)
  | .propose .reportComplete =>
    .release (c.plan q.episode).crossing.point.runway (.crossing q.episode)
  | .propose (.reserveDeparture d) =>
    .grant d.runway (.departure q.episode d.aircraft d.operation)
  | .releaseDeparture d =>
    .release d.runway (.departure q.episode d.aircraft d.operation)

def Message.event : Message → Option Event
  | .observe f => some (.observed f)
  | .propose cmd => some (.committed cmd)
  | .releaseDeparture _ => none

def Change.write (slots : Runway → Option (Owner ι)) :
    Change ι → Runway → Option (Owner ι)
  | .keep => slots
  | .grant r u => fun t => if r = t then some u else slots t
  | .release r _ => fun t => if r = t then none else slots t

def localDecision (c : Setup ι) (s : Book ι) (q : Request ι) : Decision :=
  match q.message with
  | .propose cmd => check c.field (c.plan q.episode) (s.states q.episode) cmd
  | _ => .accept

variable [DecidableEq ι]

def Change.enabled (slots : Runway → Option (Owner ι)) : Change ι → Bool
  | .keep => true
  | .grant r _ => decide (slots r = none)
  | .release r u => decide (slots r = some u)

def answer (c : Setup ι) (s : Book ι) (q : Request ι) : Reply :=
  let d := localDecision c s q
  if d ≠ .accept then .refused d
  else if (q.change c).enabled s.slots then .ok else .conflict

def Request.forEpisode (q : Request ι) (e : ι) : Option Event :=
  if q.episode = e then q.message.event else none

def commit (c : Setup ι) (s : Book ι) (q : Request ι) : Book ι :=
  ⟨fun e => match q.forEpisode e with
    | none => s.states e
    | some ev => update (c.plan e) (s.states e) ev,
   (q.change c).write s.slots⟩

def advance (c : Setup ι) (s : Book ι) (q : Request ι) : Book ι :=
  if answer c s q = .ok then commit c s q else s

def execute (c : Setup ι) (qs : List (Request ι)) : Book ι :=
  qs.foldl (advance c) empty

theorem refused_unchanged (c : Setup ι) (s : Book ι) (q : Request ι)
    (h : answer c s q ≠ .ok) : advance c s q = s :=
  ite_eq_right h

def Message.ofInput : Input → Message
  | .observe f => .observe f
  | .propose cmd => .propose cmd

/-- When the strip permits a local input, the shared checker implements the
single-plan step at that episode.  A conflict leaves even the local state alone. -/
theorem local_step (c : Setup ι) (s : Book ι) (e : ι) (i : Input)
    (ok : (Request.change ⟨e, .ofInput i⟩ c).enabled s.slots = true) :
    (advance c s ⟨e, .ofInput i⟩).states e =
      (step c.field (c.plan e) (s.states e) i).1 := by
  simp only [advance, answer, ok, ite_true]
  cases i with
  | observe f =>
    simp [localDecision, Message.ofInput, commit, Request.forEpisode, Message.event, step]
  | propose cmd =>
    by_cases yes : check c.field (c.plan e) (s.states e) cmd = .accept <;>
      simp [localDecision, Message.ofInput, commit, Request.forEpisode, Message.event, step, yes]

end Demos.ATC.Authority
