module

public import Demos.ATC.Model

@[expose] public section

/-! A declarative reference over complete event histories. The FAA predicates
cover selected clauses of JO 7110.65BB Change 3. The policy below adds the
restrictions of this demo. See requirements.md for the interpretation. -/

namespace Demos.ATC

/-- A witness with no intervening event of the specified kind. -/
def Fresh (e : Event) (cancels : Event → Bool) (h : History) : Prop :=
  ∃ newer older, h = newer ++ e :: older ∧ ∀ x ∈ newer, cancels x = false

namespace FAA

def changesApproval : Event → Bool
  | .observed (.verbalCross _) | .observed .withdraw => true
  | _ => false

/-- 3-1-3(a,b). A matching verbal authorization from the local position.
Binding it to the entire plan is a strengthening for this profile. -/
def Coordinated (p : Plan) (h : History) : Prop :=
  Fresh (.observed (.verbalCross p)) changesApproval h

/-- 3-7-1(a) and the crossing location in 3-7-2(a). In this profile the
proposed pilot instruction is unconditional and specifies one crossing. -/
def Explicit (p : Plan) (c : Crossing) (conditional : Bool) : Prop :=
  c = p.crossing ∧ conditional = false

/-- 3-7-2(g)(1), ordinary departures. This applies at the holding position
marking. A visual turn and passage are separate alternatives. -/
def DepartureCondition (p : Plan) (h : History) : Prop :=
  Event.observed (.passed p.behind p.crossing.point) ∈ h ∨
  Event.observed (.observedTurn p.behind) ∈ h

def answers (p : Plan) (e : Event) : Bool :=
  decide (e = .observed (.readback p.crossing.aircraft p.crossing.point.runway))

/-- 2-4-3 and 3-7-2(h). An observation of a correct readback includes the
aircraft identity and runway. An earlier readback cannot answer a new hold. -/
def ReadbackDue (p : Plan) (h : History) : Prop :=
  Fresh (.observed (.holdShort p.crossing.aircraft p.crossing.point.runway)) (answers p) h

/-- 3-1-3(c), for the ground-to-local completion notification. -/
def NotificationDue (p : Plan) (h : History) : Prop :=
  Fresh (.observed (.clear p.crossing))
    (fun e => decide (e = .committed (.cross p.crossing false))) h ∧
  Event.committed (.cross p.crossing false) ∈ h ∧
  Event.committed .reportComplete ∉ h

end FAA

namespace Policy

def Issued (p : Plan) (h : History) : Prop :=
  Event.committed (.cross p.crossing false) ∈ h

def Reserved (h : History) : Prop :=
  ∃ d, Event.committed (.reserveDeparture d) ∈ h

/-- A committed crossing excludes a new departure until completion has
been communicated. The trusted clear observation alone does not release it. -/
def Outstanding (p : Plan) (h : History) : Prop :=
  Issued p h ∧ Event.committed .reportComplete ∉ h

def Supported (a : Airport) (p : Plan) (h : History) : Prop :=
  p.Valid a ∧ Event.observed .gap ∉ h

/-- One crossing per episode. Passage is required *before endorsement*.
This stronger criterion deliberately leaves the turn-only case for review. -/
def Allows (a : Airport) (p : Plan) (h : History) (cmd : Action) : Prop :=
  Supported a p h ∧
  match cmd with
  | .cross c conditional =>
    FAA.Explicit p c conditional ∧ FAA.Coordinated p h ∧
    Event.observed (.passed p.behind p.crossing.point) ∈ h ∧
    ¬ FAA.ReadbackDue p h ∧ ¬ Issued p h ∧ ¬ Reserved h
  | .reportComplete => FAA.NotificationDue p h
  | .reserveDeparture d =>
    d.runway = p.crossing.point.runway ∧ d.operation ≠ p.behind.operation ∧
    ¬ Outstanding p h ∧ ¬ Reserved h

end Policy
end Demos.ATC
