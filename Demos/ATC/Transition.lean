module

public import Demos.ATC.Message

@[expose] public section

namespace Demos.ATC.Stream

def code : Decision → UInt64
  | .accept => 1
  | .outsideProfile => 2
  | .evidenceGap => 3
  | .wrongMovement => 4
  | .conditionalInstruction => 5
  | .missingApproval => 6
  | .missingPassage => 7
  | .readbackDue => 8
  | .alreadyIssued => 9
  | .reserved => 10
  | .noCrossing => 11
  | .missingCompletion => 12
  | .alreadyReported => 13
  | .crossingOutstanding => 14

def reply : Option Decision → UInt64
  | none => 0
  | some d => code d

theorem reply_injective (d e : Option Decision) : reply d = reply e ↔ d = e := by
  cases d <;> cases e <;> repeat' first | rename_i d e; cases d; all_goals cases e | rename_i d; cases d
  all_goals decide

def encode (out : State × Option Decision) : State × UInt64 := (out.1, reply out.2)

def proposal (valid : Bool) (s next : State) (d : Decision) : State × UInt64 :=
  let answer := if !valid then Decision.outsideProfile else if s.gap then .evidenceGap else d
  (if answer = .accept then next else s, code answer)

def offerCross (valid : Bool) (s : State) (same conditional : Bool) : State × UInt64 :=
  let d := checkCross same conditional s.approved s.passed s.readbackDue s.issued s.reserved
  proposal valid s { s with issued := true, clear := false } d

def report (valid : Bool) (s : State) : State × UInt64 :=
  let d :=
    if !s.issued then Decision.noCrossing
    else if s.reported then .alreadyReported
    else if !s.clear then .missingCompletion
    else .accept
  proposal valid s { s with reported := true } d

def reserve (valid : Bool) (s : State) (eligible : Bool) : State × UInt64 :=
  let d :=
    if !eligible then Decision.outsideProfile
    else if s.reserved then .reserved
    else if s.issued && !s.reported then .crossingOutstanding
    else .accept
  proposal valid s { s with reserved := true } d

def advance (site active : UInt64) (p : Fields) (s : State) (op condition : UInt64)
    (w : Fields) : State × UInt64 :=
  if op = 1 then ({ s with approved := w.samePlan p }, 0)
  else if op = 2 then ({ s with approved := false }, 0)
  else if op = 3 then ({ s with passed := s.passed || (w.sameDeparture p && w.samePoint p) }, 0)
  else if op = 4 then (s, 0)
  else if op = 5 then ({ s with readbackDue := s.readbackDue || w.sameHold p }, 0)
  else if op = 6 then ({ s with readbackDue := s.readbackDue && !w.sameHold p }, 0)
  else if op = 7 then ({ s with clear := s.clear || w.sameCrossing p }, 0)
  else if op = 8 ∧ condition ≤ 1 then
    offerCross (p.valid site active) s (w.sameCrossing p) (condition == 1)
  else if op = 9 then report (p.valid site active) s
  else if op = 10 then reserve (p.valid site active) s (w.nextDeparture p)
  else ({ s with gap := true }, 0)

theorem offerCross_eq (a : Airport) (p : Plan) (s : State) (c : Crossing) (b : Bool) :
    offerCross (decide (p.Valid a)) s (decide (c = p.crossing)) b =
      encode (step a p s (.propose (.cross c b))) := by
  simp only [offerCross, proposal, encode, step, check, reply, Bool.not_eq_true',
    decide_eq_false_iff_not, update]
  simp only [accept_ite, checkCross_iff, decide_eq_true_eq]
  grind

theorem report_eq (a : Airport) (p : Plan) (s : State) :
    report (decide (p.Valid a)) s = encode (step a p s (.propose .reportComplete)) := by
  simp only [report, proposal, encode, step, check, reply, Bool.not_eq_true',
    decide_eq_false_iff_not, update]

theorem reserve_eq (a : Airport) (p : Plan) (s : State) (d : Departure) :
    reserve (decide (p.Valid a)) s
      (decide (d.runway = p.crossing.point.runway ∧ d.operation ≠ p.behind.operation)) =
      encode (step a p s (.propose (.reserveDeparture d))) := by
  have eq : ¬(d.runway = p.crossing.point.runway ∧ d.operation ≠ p.behind.operation) ↔
      d.runway ≠ p.crossing.point.runway ∨ d.operation = p.behind.operation := by grind
  simp only [reserve, proposal, encode, step, check, reply, Bool.not_eq_true',
    decide_eq_false_iff_not, eq, update]

theorem advance_eq {a : Airport} {p : Fields} {site active : UInt64}
    (table : p.Table a site active) (s : State) (op condition : UInt64) (w : Fields) :
    advance site active p s op condition w =
      encode (step a p.plan s (decode op condition w)) := by
  have valid : p.valid site active = decide (p.plan.Valid a) :=
    Bool.eq_iff_iff.mpr (by simp [Fields.valid_iff table])
  have next : w.nextDeparture p = decide (w.departure.runway = p.plan.crossing.point.runway ∧
      w.departure.operation ≠ p.plan.behind.operation) :=
    Bool.eq_iff_iff.mpr (by simp [Fields.nextDeparture_iff])
  have same : w.sameCrossing p = decide (w.crossing = p.plan.crossing) :=
    Fields.sameCrossing_eq w p
  unfold advance decode
  simp only [valid, next, Fields.samePlan_eq, same, Fields.sameDeparture_eq,
    Fields.samePoint_eq, Fields.sameHold_eq, offerCross_eq, report_eq, reserve_eq]
  repeat' first | rfl | split
  all_goals simp [encode, step, update, reply, Fields.plan, Fields.crossing, Fields.location]

end Demos.ATC.Stream
