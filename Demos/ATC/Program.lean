module

public import Demos.ATC.Model

@[expose] public section

/-! The online checker keeps eight flags per plan. It needs no search of
past events. The immutable plan, validated table and state belong together. -/

namespace Demos.ATC

inductive Verdict where
  | accept | reject | undetermined
  deriving DecidableEq, Repr

inductive Decision where
  | accept | outsideProfile | evidenceGap | wrongMovement | conditionalInstruction
  | missingApproval | missingPassage | readbackDue | alreadyIssued | reserved
  | noCrossing | missingCompletion | alreadyReported | crossingOutstanding
  deriving DecidableEq, Repr

def Decision.verdict : Decision → Verdict
  | .accept => .accept
  | .outsideProfile | .evidenceGap | .missingApproval | .missingPassage
  | .missingCompletion => .undetermined
  | _ => .reject

structure State where
  approved : Bool := false
  passed : Bool := false
  readbackDue : Bool := false
  issued : Bool := false
  clear : Bool := false
  reported : Bool := false
  reserved : Bool := false
  gap : Bool := false
  deriving DecidableEq, Repr

def initial : State := {}

def update (p : Plan) (s : State) : Event → State
  | .observed (.verbalCross terms) => { s with approved := decide (terms = p) }
  | .observed .withdraw => { s with approved := false }
  | .observed (.passed d x) =>
    { s with passed := s.passed || decide (d = p.behind ∧ x = p.crossing.point) }
  | .observed (.observedTurn _) => s
  | .observed (.holdShort a r) =>
    { s with readbackDue := s.readbackDue ||
        decide (a = p.crossing.aircraft ∧ r = p.crossing.point.runway) }
  | .observed (.readback a r) =>
    { s with readbackDue := s.readbackDue &&
        !decide (a = p.crossing.aircraft ∧ r = p.crossing.point.runway) }
  | .observed (.clear c) => { s with clear := s.clear || decide (c = p.crossing) }
  | .observed .gap => { s with gap := true }
  | .committed (.cross c cond) =>
    if c = p.crossing ∧ cond = false then { s with issued := true, clear := false } else s
  | .committed .reportComplete => { s with reported := true }
  | .committed (.reserveDeparture _) => { s with reserved := true }

/-- Replay a newest-first history, processing its oldest event first. -/
def replay (p : Plan) (h : History) : State :=
  h.foldr (fun e s => update p s e) initial

/-- A fixed-size decision function on the comparisons made by the adapter. -/
def checkCross (same conditional approved passed due issued reserved : Bool) : Decision :=
  if !same then .wrongMovement
  else if conditional then .conditionalInstruction
  else if issued then .alreadyIssued
  else if reserved then .reserved
  else if due then .readbackDue
  else if !approved then .missingApproval
  else if !passed then .missingPassage
  else .accept

def check (a : Airport) (p : Plan) (s : State) (cmd : Action) : Decision :=
  if ¬ p.Valid a then .outsideProfile
  else if s.gap then .evidenceGap
  else match cmd with
  | .cross c cond => checkCross (decide (c = p.crossing)) cond s.approved s.passed
      s.readbackDue s.issued s.reserved
  | .reportComplete =>
    if !s.issued then .noCrossing
    else if s.reported then .alreadyReported
    else if !s.clear then .missingCompletion
    else .accept
  | .reserveDeparture d =>
    if d.runway ≠ p.crossing.point.runway ∨ d.operation = p.behind.operation then .outsideProfile
    else if s.reserved then .reserved
    else if s.issued && !s.reported then .crossingOutstanding
    else .accept

inductive Input where
  | observe (fact : Observation)
  | propose (cmd : Action)
  deriving Repr

/-- The adapter commits every accepted proposal atomically. An observation is
always recorded, even after a gap. -/
def step (a : Airport) (p : Plan) (s : State) : Input → State × Option Decision
  | .observe fact => (update p s (.observed fact), none)
  | .propose cmd =>
    let answer := check a p s cmd
    (if answer = .accept then update p s (.committed cmd) else s, some answer)

end Demos.ATC
