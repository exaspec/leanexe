module

public import Demos.ATC.ReliefSpec

@[expose] public section

/-! The checker of a relief: one step function over the episode record and one over each
question's record, each folded over the history.  Every field of the step function is a formula
over the act and the record before it, the same for every tag. -/

namespace Demos.ATC.Relief

/-- The value `v` after the act `a`: noted when `a` judges the point `p` and the point is open. -/
def noteAt (a : Act) (p : Point) (opened : Bool) (v : Value) : Value :=
  if a.tag == .judge && a.point == p && opened then v.note a.value else v

/-- The irregularity of `a` after the record `e`. -/
def irregularAct (s : Setup) (e : Episode) (a : Act) : Bool :=
  !s.attributed a ||
    (step s .ready a && (e.marks.readied || e.after.attempted)) ||
    (step s .assume a && e.after.attempted) ||
    (step s .release a && (!e.after.attempted || e.after.released)) ||
    (step s .signOn a && (!e.after.released || e.after.signedOn)) ||
    ((step s .signOff a || step s .complete a) && (!e.after.signedOn || e.after.ended)) ||
    ((a.tag == .ask || a.tag == .answer || a.tag == .resolve) &&
      (a.question == 0 || (!e.marks.readied && !e.after.attempted)))

def advanceJudgments (j : Judgments) (a : Act) (attempted : Bool) : Judgments :=
  ⟨noteAt a .atPosition (!attempted) j.atPosition, noteAt a .authorized (!attempted) j.authorized,
    noteAt a .checklist (!attempted) j.checklist, noteAt a .abnormal (!attempted) j.abnormal,
    noteAt a .special (!attempted) j.special, noteAt a .weather (!attempted) j.weather,
    noteAt a .aircraft (!attempted) j.aircraft, noteAt a .vehicles (!attempted) j.vehicles,
    noteAt a .communications (!attempted) j.communications, noteAt a .asde true j.asde,
    noteAt a .assistance true j.assistance, noteAt a .corrections true j.corrections,
    noteAt a .recorded true j.recorded⟩

/-- A briefing of the topic `t`, judged full. -/
def briefs (s : Setup) (a : Act) (t : Topic) : Bool := step s .brief a && a.topic == t && a.value

def advanceMarks (s : Setup) (m : Marks) (a : Act) (attempted : Bool) : Marks :=
  let previewing := !m.readied && !attempted
  let briefing := m.readied && !attempted
  let reviewed := m.reviewed && previewing
  ⟨m.reviewed || (step s .review a || step s .prebrief a && a.value) && previewing,
    m.observed || step s .observe a && reviewed,
    m.listened || step s .listen a && reviewed,
    m.correlated || step s .correlate a && a.value && reviewed,
    m.readied || step s .ready a && !attempted,
    m.abnormal || briefs s a .abnormal && briefing,
    m.special || briefs s a .special && briefing,
    m.weather || briefs s a .weather && briefing,
    m.aircraft || briefs s a .aircraft && briefing,
    m.vehicles || briefs s a .vehicles && briefing,
    m.communications || briefs s a .communications && briefing,
    m.conveyed || step s .convey a && a.value && briefing,
    m.displayed || step s .display a && a.value && !attempted,
    m.relayed || step s .relay a && a.value && !attempted,
    if step s .assessIncoming a && briefing then a.value else m.assessedIncoming,
    if step s .assessOutgoing a && briefing then a.value else m.assessedOutgoing,
    m.asdeBriefed || step s .asde a && briefing⟩

def advanceAfter (s : Setup) (f : After) (a : Act) : After :=
  let released := f.released
  let reviewing := released && !f.signedOn
  let first := step s .release a && f.attempted && !released
  let firstSign := step s .signOn a && released && !f.signedOn
  ⟨f.attempted || step s .assume a,
    released || step s .release a && f.attempted,
    f.noted || first && a.value,
    if first && a.value then a.time else f.releaseTime,
    f.signedOn || step s .signOn a && released,
    f.signMatch || firstSign && f.noted && f.releaseTime == a.time,
    f.ended || (step s .signOff a || step s .complete a) && f.signedOn,
    f.verified || step s .verify a && a.value && reviewing,
    f.equipment || step s .equipment a && a.value && reviewing && f.verified,
    f.advised || step s .advise a && a.value && reviewing,
    f.checked || step s .check a && reviewing && f.advised,
    f.assisted || step s .assist a && a.value && reviewing && f.checked,
    f.notified || step s .notify a && a.value && reviewing && f.checked,
    f.asdeTimely || step s .asde a && a.value && f.attempted && !(f.asdeTimely || f.asdeLate),
    f.asdeLate || step s .asde a && !a.value && f.attempted && !(f.asdeTimely || f.asdeLate)⟩

/-- The episode record after one more act. -/
def advance (s : Setup) (e : Episode) (a : Act) : Episode :=
  let irregular := irregularAct s e a
  ⟨advanceJudgments e.judgments a e.after.attempted,
    advanceMarks s e.marks a e.after.attempted,
    advanceAfter s e.after a,
    e.early || irregular && !e.after.attempted,
    e.late || irregular && e.after.attempted⟩

def blankJudgments : Judgments :=
  ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
    .unknown, .unknown, .unknown, .unknown⟩

def blankMarks : Marks :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false⟩

def blankAfter : After :=
  ⟨false, false, false, 0, false, false, false, false, false, false, false, false, false, false,
    false⟩

/-- The record before any act. -/
def Episode.blank : Episode := ⟨blankJudgments, blankMarks, blankAfter, false, false⟩

/-- The record of the question `q` before any act. -/
def Question.blank (q : UInt64) : Question := ⟨q, .unasked, false, false, .unasked, false⟩

/-- An act about the question of `r`, by any actor. -/
def aboutQuestion (r : Question) (a : Act) : Bool :=
  (a.tag == .ask || a.tag == .answer || a.tag == .resolve) && a.question == r.id

/-- The question record after one more act. -/
def advanceQuestion (s : Setup) (r : Question) (a : Act) : Question :=
  let about := aboutQuestion r a
  let ok := about && s.attributed a
  let stage :=
    if ok && a.tag == .ask then Stage.asked
    else if ok && a.tag == .answer && r.stage == .asked && a.value then Stage.answered
    else if ok && a.tag == .resolve && r.stage == .answered then Stage.resolved
    else r.stage
  let irregular := r.irregular || about &&
    (!s.attributed a || a.tag == .answer && r.stage != .asked ||
      a.tag == .resolve && r.stage != .answered)
  let first := isAttempt s a && !r.attempted
  ⟨r.id, stage, irregular, r.attempted || isAttempt s a, if first then r.stage else r.frozen,
    if first then r.irregular else r.frozenIrregular⟩

/-- The episode record after a history, newest first. -/
def run (s : Setup) : List Act → Episode
  | [] => Episode.blank
  | a :: h => advance s (run s h) a

/-- The record of the question `q` after a history, newest first. -/
def Question.run (s : Setup) (q : UInt64) : List Act → Question
  | [] => Question.blank q
  | a :: h => advanceQuestion s (Question.run s q h) a

/-- The grade of the roster's questions for assumption. -/
def questionsGrade (s : Setup) (roster : List UInt64) (h : List Act) : Grade :=
  roster.foldr (fun q g => (Question.run s q h).standing.worse g) .met

/-- The answer for assumption after `h`. -/
def assumption (s : Setup) (roster : List UInt64) (h : List Act) : Grade :=
  assumptionGrade (run s h) (questionsGrade s roster h)

/-- The answer for the completed relief after `h`. -/
def relief (s : Setup) (roster : List UInt64) (h : List Act) : Grade :=
  reliefGrade (run s h) (questionsGrade s roster h)

end Demos.ATC.Relief
