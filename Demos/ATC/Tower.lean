module

public import Demos.ATC.TowerSpec

@[expose] public section

/-! The incremental checker.  The book keeps the service mode, the recovered flag of the latest
reconciliation, one slot of flags for each movement, the list of movements seen so far, and the
replies.  A slot holds the issued-movement flags of the duty, whose progress toward a release
restarts at every transition, flags for occupancy, sighting, position evidence,
responsibility, control, contradictions, the latest reconciliation, and the ledger, and the
position of the latest effective control transfer.  No step computes a number. -/

namespace Demos.ATC.Tower

open Issued (Visit Fact)

inductive Mode where
  | closed | lost | on
  deriving DecidableEq, Repr

/-- A transition drops any progress toward a release; a release already made stays. -/
def dropProgress (s : Issued.Flags) : Issued.Flags :=
  { s with clear := false, cancelled := false, acknowledged := false, stopped := false }

/-- `duty`: the issued-movement flags.  `occupying`: entered and not observed clear.
`seen`: some event named the movement.
`located` and `responsible`: fresh position evidence and a fresh responsibility of the
controlling position in the current period.  `transferred` and `controller`: an effective
control transfer and the position of the latest.  `uncertain`: the latest control-transfer
decision is uncertain.  `contested`: some contradiction; `judged`: a resolution after the
latest contradiction; `freshLocated` and `freshResponsible`: position evidence and a
responsibility of the controlling position after such a resolution.  `known`: named by the
latest reconciliation or issued an instruction since.  `granted`: the ledger holds a grant. -/
structure Slot where
  duty : Issued.Flags := {}
  occupying : Bool := false
  seen : Bool := false
  located : Bool := false
  responsible : Bool := false
  transferred : Bool := false
  controller : Position := ⟨0⟩
  uncertain : Bool := false
  contested : Bool := false
  judged : Bool := false
  freshLocated : Bool := false
  freshResponsible : Bool := false
  known : Bool := false
  granted : Bool := false
  deriving DecidableEq, Repr

variable {κ : Type} [DecidableEq κ]

/-- The position that controls the movement unless its control is uncertain. -/
def Slot.holder (s : Slot) (v : Visit κ) : Position :=
  if s.transferred then s.controller else v.movement.issuer

def Slot.controls (s : Slot) (v : Visit κ) (p : Position) : Bool :=
  !s.uncertain && p == s.holder v

def Slot.conflicted (s : Slot) : Bool := s.contested && !(s.freshLocated && s.freshResponsible)

def Slot.relevant (s : Slot) : Bool := s.duty.unresolved || s.seen || s.granted

/-- The step of the movement's slot, given whether tower service operates before the event.
While no service operates, only an issue or an entry changes the duty. -/
def Slot.step (on : Bool) (v : Visit κ) (s : Slot) : Event κ → Slot
  | .move e =>
    if e.visit = v then
      { s with
        duty := if on || e.fact == .issued || e.fact == .entered then Issued.next s.duty e.fact
          else s.duty,
        occupying := if e.fact = .entered then true else if e.fact = .clear then false
          else s.occupying,
        seen := true, located := false, known := s.known || e.fact == .issued }
    else s
  | .service _ => { s with duty := dropProgress s.duty, located := false, responsible := false }
  | .condition _ => { s with located := false, responsible := false }
  | .note w _ => if w = v then { s with seen := true, located := false } else s
  | .located w =>
    if w = v then
      { s with seen := true, located := on, freshLocated := s.freshLocated || s.judged }
    else s
  | .responsible w p =>
    if w = v then
      if s.controls v p then
        { s with seen := true, responsible := s.responsible || on,
                 freshResponsible := s.freshResponsible || s.judged }
      else
        { s with seen := true, contested := true, judged := false,
                 freshLocated := false, freshResponsible := false }
    else s
  | .contradiction w =>
    if w = v then
      { s with seen := true, contested := true, judged := false, freshLocated := false,
               freshResponsible := false }
    else s
  | .transfer w p d =>
    if w = v then
      { s with seen := true, responsible := false, uncertain := d == .uncertain,
               transferred := s.transferred || d == .effective,
               controller := if d == .effective then p else s.controller }
    else s
  | .resolved w =>
    if w = v then { s with seen := true, judged := s.judged || s.contested } else s
  | .reconcile m => { s with known := m.contains v }
  | .grant w => if w = v then { s with granted := true } else s
  | .release w => if w = v then { s with granted := false } else s
  | .scan | .request _ => s

structure Book (κ : Type) where
  mode : Mode
  recovered : Bool
  slots : Visit κ → Slot
  seen : List (Visit κ)
  replies : List Reply

def Book.empty : Book κ := ⟨.closed, false, fun _ => {}, [], []⟩

def Book.on (b : Book κ) : Bool := b.mode == .on

/-- Some movement seen is conflicted or its control is uncertain. -/
def Book.disputed (b : Book κ) : Bool :=
  b.seen.any fun v => (b.slots v).conflicted || (b.slots v).uncertain

def Book.authority (b : Book κ) : Status :=
  match b.mode with
  | .closed => .closed
  | .lost => .lost
  | .on => if b.recovered then .recovered else if b.disputed then .unknown else .pending

/-- The exclusion test: no movement on the physical runway has an open duty. -/
def Book.free (b : Book κ) (r : Runway) : Bool :=
  b.seen.all fun v => !(decide (v.runway = r) && (b.slots v).duty.unresolved)

/-- The ledger's test: no movement on the physical runway holds a grant. -/
def Book.unheld (b : Book κ) (r : Runway) : Bool :=
  b.seen.all fun v => !(decide (v.runway = r) && (b.slots v).granted)

def Book.reply (b : Book κ) (v : Visit κ) : Reply :=
  ⟨b.authority, b.free v.runway, b.unheld v.runway⟩

/-- The list names every relevant movement. -/
def Book.covers (b : Book κ) (m : List (Visit κ)) : Bool :=
  b.seen.all fun v => !(b.slots v).relevant || m.contains v

/-- Every listed movement has fresh position evidence, a fresh responsibility of its controlling
position, and no conflict. -/
def Book.ready (b : Book κ) (m : List (Visit κ)) : Bool :=
  m.all fun v => (b.slots v).located && (b.slots v).responsible && !(b.slots v).conflicted

/-- The event invalidates the latest reconciliation's evidence, read on the slots before it. -/
def Book.invalidates (b : Book κ) : Event κ → Bool
  | .move e => !(e.fact == .proposed || e.fact == .withheld || e.fact == .withdrawn ||
      e.fact == .issued || e.fact == .cancel) && !(b.slots e.visit).known
  | .located w => !(b.slots w).known
  | .resolved w => !(b.slots w).known
  | .responsible w p => !((b.slots w).controls w p && (b.slots w).known)
  | .condition _ | .contradiction _ | .transfer _ _ _ | .note _ _ | .service _ | .reconcile _ =>
    true
  | .scan | .request _ | .grant _ | .release _ => false

/-- The movement that an event names, requests, or records in the ledger. -/
def Event.mention? : Event κ → Option (Visit κ)
  | .request v => some v
  | .grant v => some v
  | .release v => some v
  | e => e.named?

def remember (seen : List (Visit κ)) (e : Event κ) : List (Visit κ) :=
  match e.mention? with
  | some v => if seen.contains v then seen else v :: seen
  | none => seen

def Book.step (b : Book κ) (e : Event κ) : Book κ :=
  match e with
  | .service t =>
    { mode := match t with
        | .closed => .closed
        | .lost => .lost
        | .restored => .on,
      recovered := false,
      slots := fun v => (b.slots v).step b.on v e, seen := b.seen, replies := b.replies }
  | .request v => { b with seen := remember b.seen e, replies := b.replies ++ [b.reply v] }
  | .reconcile m =>
    { b with recovered := b.on && b.covers m && b.ready m,
             slots := fun v => (b.slots v).step b.on v e }
  | _ =>
    { b with recovered := b.recovered && !b.invalidates e,
             slots := fun v => (b.slots v).step b.on v e, seen := remember b.seen e }

def run (h : List (Event κ)) : Book κ := h.foldl Book.step Book.empty

/-- A grant: the recovered authority, the exclusion test, and the ledger's test. -/
def Book.grant (b : Book κ) (v : Visit κ) : Bool := (b.reply v).granted

end Demos.ATC.Tower
