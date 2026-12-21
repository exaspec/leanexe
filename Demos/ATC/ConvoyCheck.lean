module

public import Demos.ATC.Convoy
public import Demos.ATC.Issued

@[expose] public section

/-! The incremental monitor of one member visit and the fold over a roster.  The state of a
visit is a fixed set of flags, the flags of the issued-movement model among them, so a host
keeps one small state per visit and no list.  `step` takes the visit's binding, its state, and
one fact, and `observe` takes a fact of any visit in a stream and ignores the others.  A roster's
verdicts fold `tally` over one `Summary` per listed visit. -/

namespace Demos.ATC.Convoy

variable {κ : Type}

/-- The runway that a state names when no coverage is in force. -/
def noRunway : Runway := ⟨⟨0⟩, ⟨0⟩⟩

structure Member where
  issued : Issued.Flags := {}
  occupied : Bool := false
  site : Bool := false
  inArea : Bool := false
  radio : Bool := false
  working : Bool := false
  covered : Bool := false
  coverRunway : Runway := noRunway
  closed : Bool := false
  transit : Bool := false
  agreement : Bool := false
  areaAgreement : Bool := false
  prior : Bool := false
  conflict : Bool := false
  premature : Bool := false
  areaConflict : Bool := false
  crossed : Bool := false
  malformed : Bool := false
  deriving DecidableEq, Repr

/-- An entry is authorized by an active crossing instruction, work authorization, closure with
its agreement, or coverage by work on an intersecting runway. -/
def Member.authorized (s : Member) : Bool :=
  s.transit || s.working || (s.closed && s.agreement) || s.covered

/-- The issued-movement flags after one fact. -/
def stepIssued (r0 : Runway) (x : Issued.Flags) : Fact → Issued.Flags
  | .cross r => if r = r0 then Issued.next x .issued else x
  | .proposed => Issued.next x .proposed
  | .entered => Issued.next x .entered
  | .clear => Issued.next x .clear
  | .completionReport => Issued.next x .completionReport
  | .cancel => Issued.next x .cancel
  | .acknowledge => Issued.next x .acknowledge
  | .stopShort => Issued.next x .stopShort
  | .stopReport => Issued.next x .stopReport
  | _ => x

/-- One fact of the visit with binding `b`. -/
def step (b : Binding κ) (s : Member) (f : Fact) : Member :=
  let t := { s with issued := stepIssued b.runway s.issued f }
  match f with
  | .entered => { t with occupied := true, conflict := s.conflict || !s.authorized }
  | .clear =>
    { t with
      occupied := false, transit := false, crossed := s.crossed || s.occupied,
      malformed := s.malformed || !s.occupied }
  | .cross r =>
    if r = b.runway then
      { t with
        transit := s.transit || !b.predecessor || s.prior,
        premature := s.premature || (b.predecessor && !s.prior) }
    else t
  | .cancel => { t with transit := false }
  | .stopCall => { t with transit := false }
  | .prior => { t with prior := true }
  | .work r => if r = b.runway then { t with working := true } else t
  | .workEnd r =>
    let u := if r = b.runway then { t with working := false } else t
    if s.covered = true ∧ r = s.coverRunway then
      { u with covered := false, coverRunway := noRunway }
    else u
  | .cover r => { t with covered := true, coverRunway := r }
  | .restrict => { t with covered := false, coverRunway := noRunway }
  | .closed r => if r = b.runway then { t with closed := true } else t
  | .reopened r => if r = b.runway then { t with closed := false } else t
  | .loa r => if r = b.runway then { t with agreement := true } else t
  | .rsaLoa r => if r = b.runway then { t with areaAgreement := true } else t
  | .radio => { t with radio := true }
  | .radioLost => { t with radio := false }
  | .rsaEnter =>
    { t with inArea := true, areaConflict := s.areaConflict || !(s.areaAgreement && s.radio) }
  | .rsaExit => { t with inArea := false }
  | .siteActive => { t with site := true }
  | .siteClosed => { t with site := false }
  | _ => t

/-- The state after the record `fs` of the visit. -/
def run (b : Binding κ) (fs : List Fact) : Member := fs.foldl (step b) {}

/-- One input of a stream: a fact of this visit is applied, a fact of another visit is not. -/
def observe [DecidableEq κ] (b : Binding κ) (s : Member) (i : Input κ) : Member :=
  if i.key = b.visit.key then step b s i.fact else s

def trace [DecidableEq κ] (b : Binding κ) (h : List (Input κ)) : Member :=
  h.foldl (observe b) {}

/-- What the roster's fold reads of one visit. -/
structure Summary where
  runway : Runway
  malformed : Bool
  occupies : Bool
  outstanding : Bool
  deriving DecidableEq, Repr

def Member.summary (b : Binding κ) (s : Member) : Summary :=
  ⟨b.runway, s.malformed, s.occupied || s.site,
    s.issued.unresolved || s.working || (s.closed && s.agreement) || s.covered ||
      (s.inArea && !(s.areaAgreement && s.radio))⟩

structure Tally where
  occupied : Bool
  blocked : Bool
  doubtful : Bool
  deriving DecidableEq, Repr

/-- An incomplete roster starts doubtful. -/
def Tally.start (complete : Bool) : Tally := ⟨false, false, !complete⟩

/-- One listed visit.  A visit of another runway changes nothing. -/
def tally (r : Runway) (t : Tally) (m : Summary) : Tally :=
  if m.runway = r then
    ⟨t.occupied || m.occupies, t.blocked || m.outstanding, t.doubtful || m.malformed⟩
  else t

def Tally.verdict (t : Tally) : Verdict :=
  if t.occupied then .occupied else if t.doubtful then .unknown else .free

def Tally.grant (t : Tally) : Grant :=
  if t.blocked then .blocked else if t.doubtful then .unknown else .allowed

/-- The tally of a roster, with each listed visit's state computed from its record. -/
def assess (r : Runway) (ro : Roster κ) : Tally :=
  ro.members.foldl (fun t m => tally r t ((run m.1 m.2).summary m.1)) (Tally.start ro.complete)

end Demos.ATC.Convoy
