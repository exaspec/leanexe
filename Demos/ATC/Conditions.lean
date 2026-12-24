module

public import Demos.ATC.ConditionsSpec

@[expose] public section

/-! The incremental checker.  Each machine keeps a few words per key: a condition its version and
two flags, a row its accepted report and four flags, a notice six flags, an advisory two flags
and its earliest issue time, and a pilot request its stage in the order of 3-3-2 within the
current exchange and three flags.  A version, revision, or time enters only through comparisons
and copies.  The only addition is the pilot stage's increment, which stops at 7. -/

namespace Demos.ATC.Conditions

/-- A condition's version, whether a recovery for it was observed, and whether a change without a
greater version arrived after the change that set it. -/
structure CondState where
  version : UInt64 := 0
  recovered : Bool := true
  disordered : Bool := false
  deriving DecidableEq, Repr

/-- A change takes effect only with a greater version.  Any other change marks the condition
disordered until a greater version arrives. -/
def CondState.change (s : CondState) (v : UInt64) : CondState :=
  if s.version < v then { version := v, recovered := false, disordered := false }
  else { s with disordered := true }

/-- A recovery counts only for the current version. -/
def CondState.recover (s : CondState) (v : UInt64) : CondState :=
  if v = s.version then { s with recovered := true } else s

/-- The accepted report, revision 0 for none.  `forward`: the report named a version above the
condition's on arrival.  `current`: on arrival it was for the condition's version and the
condition had recovered.  `unsettled`: a change of the condition that did not raise its version
came after the latest report that settled the row. -/
structure RowState where
  report : Report := ⟨0, 0, .indeterminate, 0, 0, 0⟩
  conflict : Bool := false
  forward : Bool := false
  current : Bool := false
  unsettled : Bool := false
  deriving DecidableEq, Repr

/-- A fresh revision replaces the report.  The same revision with other contents marks a
conflict.  Any other report, including a retransmission, changes nothing. -/
def RowState.step (s : RowState) (c : CondState) (r : Report) : RowState :=
  if s.report.revision < r.revision then
    { report := r, conflict := false, forward := decide (c.version < r.version),
      current := decide (r.version = c.version) && c.recovered,
      unsettled := s.unsettled && !(decide (r.version = c.version) && c.recovered &&
        !c.disordered) }
  else if r.revision = s.report.revision ∧ s.report.revision ≠ 0 ∧ r.content ≠ s.report.content then
    { s with conflict := true }
  else s

/-- A change of the row's condition that did not raise its version unsettles the row. -/
def RowState.disturb (s : RowState) : RowState := { s with unsettled := true }

def RowState.status (s : RowState) (c : CondState) (t : UInt64) : Status :=
  if c.disordered || s.unsettled then .inconsistent
  else if s.report.revision = 0 then .pending
  else if s.conflict || s.forward || decide (s.report.stop < s.report.start) then .inconsistent
  else if t < s.report.received then .unknown
  else if !(s.current && decide (s.report.version = c.version)) then
    if c.recovered then .pending else .unknown
  else if t < s.report.start ∨ s.report.stop < t then .unknown
  else
    match s.report.outcome with
    | .positive => .met
    | .negative => .failed
    | .indeterminate => .unknown

/-- Each flag after `received` records its step after the receipt.  `notam`: a NOTAM followed an
unsuccessful attempt to reach management after the receipt. -/
structure NoticeState where
  received : Bool := false
  copied : Bool := false
  confirmed : Bool := false
  relayed : Bool := false
  unreachable : Bool := false
  notam : Bool := false
  deriving DecidableEq, Repr

def NoticeState.step (s : NoticeState) : NoticeStep → NoticeState
  | .received => { s with received := true }
  | .copied => { s with copied := s.copied || s.received }
  | .confirmed => { s with confirmed := s.confirmed || s.received }
  | .relayed => { s with relayed := s.relayed || s.received }
  | .unreachable => { s with unreachable := s.unreachable || s.received }
  | .notam => { s with notam := s.notam || s.unreachable }

/-- The outstanding steps of 3-3-1: copy, confirmation, relay, and NOTAM. -/
structure Dues where
  copy : Bool
  confirm : Bool
  relay : Bool
  notam : Bool
  deriving DecidableEq, Repr

def NoticeState.dues {κ : Type} (n : Notice κ) (s : NoticeState) : Dues :=
  ⟨s.received && !s.copied, s.received && !n.authoritative && !n.military && !s.confirmed,
   s.received && !s.relayed, s.unreachable && !s.notam⟩

/-- `issued`: an issue followed the opening.  `earliest`: the earliest such issue time. -/
structure AdvisoryState where
  opened : Bool := false
  issued : Bool := false
  earliest : UInt64 := 0
  deriving DecidableEq, Repr

def AdvisoryState.step (s : AdvisoryState) : AdvisoryStep → AdvisoryState
  | .opened => { s with opened := true }
  | .issued x =>
    if s.opened then
      { s with issued := true,
               earliest := if s.issued && decide (s.earliest ≤ x) then s.earliest else x }
    else s

def AdvisoryState.status (deadline : UInt64) (s : AdvisoryState) (t : UInt64) : AdvisoryStatus :=
  if !s.opened then .closed
  else if s.issued && decide (s.earliest ≤ t) then
    if s.earliest ≤ deadline then .timely else .late
  else if t ≤ deadline then .due
  else .overdue

/-- Step `k` of the order of 3-3-2, from 0. -/
def chainAt (k : UInt64) : PilotStep :=
  if k = 0 then .requested
  else if k = 1 then .informed
  else if k = 2 then .persisted
  else if k = 3 then .denied
  else if k = 4 then .insisted
  else if k = 5 then .judged
  else .advised

/-- `stage`: the number of steps of the order matched in the current exchange, at most 7.
`requested`: the pilot has requested.  `improper` and `ownRisk`: an advisory came while it was
not, or was, permitted. -/
structure PilotState where
  stage : UInt64 := 0
  requested : Bool := false
  improper : Bool := false
  ownRisk : Bool := false
  deriving DecidableEq, Repr

def PilotState.informDue (s : PilotState) : Bool := s.stage = 1
def PilotState.denyDue (s : PilotState) : Bool := s.stage = 3

/-- The current exchange reached the judgment, and the dependency is not disordered. -/
def PilotState.mayAdvise (s : PilotState) (c : CondState) : Bool :=
  !c.disordered && decide (6 ≤ s.stage)

def PilotState.step (s : PilotState) (c : CondState) (e : PilotStep) : PilotState :=
  { stage := if s.stage < 7 ∧ e = chainAt s.stage then s.stage + 1 else s.stage,
    requested := s.requested || decide (e = .requested),
    improper := s.improper || (decide (e = .advised) && !s.mayAdvise c),
    ownRisk := s.ownRisk || (decide (e = .advised) && s.mayAdvise c) }

/-- A change of the request's dependency restarts the exchange.  A request made earlier
stands. -/
def PilotState.restart (s : PilotState) : PilotState :=
  { s with stage := if s.requested then 1 else 0 }

/-- One table per machine, and the answers to the queries in order. -/
structure Book (κ : Type) where
  conditions : κ → CondState
  rows : Row κ → RowState
  notices : Notice κ → NoticeState
  advisories : Advisory κ → AdvisoryState
  pilots : Request κ → PilotState
  answers : List Status

variable {κ : Type} [DecidableEq κ]

def Book.empty : Book κ := ⟨fun _ => {}, fun _ => {}, fun _ => {}, fun _ => {}, fun _ => {}, []⟩

def Book.status (b : Book κ) (ρ : Row κ) (t : UInt64) : Status :=
  (b.rows ρ).status (b.conditions ρ.condition) t

def Book.step (b : Book κ) : Event κ → Book κ
  | .change c v =>
    { b with conditions := fun d => if d = c then (b.conditions c).change v else b.conditions d,
             rows := fun σ => if σ.condition = c ∧ ¬ (b.conditions c).version < v then
               (b.rows σ).disturb else b.rows σ,
             pilots := fun q => if q.condition = c then (b.pilots q).restart else b.pilots q }
  | .recover c v =>
    { b with conditions := fun d => if d = c then (b.conditions c).recover v else b.conditions d }
  | .report ρ r =>
    { b with rows := fun σ =>
        if σ = ρ then (b.rows ρ).step (b.conditions ρ.condition) r else b.rows σ }
  | .query ρ t => { b with answers := b.answers ++ [b.status ρ t] }
  | .notice n s =>
    { b with notices := fun m => if m = n then (b.notices n).step s else b.notices m }
  | .advisory a s =>
    { b with advisories := fun x =>
        if x = a then (b.advisories a).step s else b.advisories x }
  | .pilot p s =>
    { b with pilots := fun q =>
        if q = p then (b.pilots p).step (b.conditions p.condition) s else b.pilots q }

def run (h : List (Event κ)) : Book κ := h.foldl Book.step Book.empty

def Book.mayAdvise (b : Book κ) (p : Request κ) : Bool :=
  (b.pilots p).mayAdvise (b.conditions p.condition)

def Book.decision (b : Book κ) (a : Authorization κ) (t : UInt64) : Decision :=
  if a.required.any fun ρ => b.status ρ t == .failed then .refused
  else if a.required.all fun ρ => b.status ρ t == .met then .eligible
  else .withheld

end Demos.ATC.Conditions
