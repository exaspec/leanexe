module

public import Demos.ATC.ReliefProof

@[expose] public section

/-! Cases of the relief, checked in the kernel on the checker and carried to the specification by
`assumption_met` and `relief_met`.  Specialist 11 is outgoing and specialist 22 incoming; the
roster holds questions 1 and 2.  The scenarios list acts oldest first. -/

namespace Demos.ATC.Relief.Cases

open Demos.ATC.Relief

def crew : Setup := ⟨11, 22⟩

def roster : List UInt64 := [1, 2]

/-- A history, newest first, from acts listed oldest first. -/
def after (acts : List Act) : List Act := acts.reverse

def plain : Act := ⟨.review, 0, 0, .abnormal, .atPosition, false, 0⟩

def inc (t : Tag) : Act := { plain with tag := t, actor := 22 }

def out (t : Tag) : Act := { plain with tag := t, actor := 11 }

def incV (t : Tag) (v : Bool) : Act := { inc t with value := v }

def outV (t : Tag) (v : Bool) : Act := { out t with value := v }

def brief (t : Topic) (full : Bool) : Act := { out .brief with topic := t, value := full }

def judge (p : Point) (v : Bool) : Act := { plain with tag := .judge, point := p, value := v }

def ask (q : UInt64) : Act := { inc .ask with question := q }

def answer (q : UInt64) (complete : Bool) : Act :=
  { out .answer with question := q, value := complete }

def resolve (q : UInt64) : Act := { inc .resolve with question := q }

def release (t : UInt64) : Act := { out .release with value := true, time := t }

def signOn (t : UInt64) : Act := { out .signOn with time := t }

def Finding.all : List Finding :=
  [.location, .checklist, .preview, .briefing, .status, .assessment, .regularBefore, .transfer,
    .verification, .equipment, .advice, .assistance, .corrections, .signing, .asde, .recording,
    .regularAfter]

/-- The grades of every finding after `acts`. -/
def grades (acts : List Act) : List Grade :=
  Finding.all.map fun f => grade f (run crew (after acts))

/-- The answers for assumption and for the completed relief after `acts`. -/
def answers (acts : List Act) : Grade × Grade :=
  (assumption crew roster (after acts), relief crew roster (after acts))

/-- The grade of a question for assumption and its progress after `acts`. -/
def question (q : UInt64) (acts : List Act) : Grade × Grade :=
  ((Question.run crew q (after acts)).standing, (Question.run crew q (after acts)).progress)

/-! ## A complete relief -/

/-- The host's judgments: the relief at the position, the facility's checklist referenced, no
abnormal items or special interests, and weather, aircraft, vehicles, communications, and ASDE
applicable. -/
def settingWith (vehicles : Bool) : List Act :=
  [judge .atPosition true, judge .checklist true, judge .abnormal false, judge .special false,
    judge .weather true, judge .aircraft true, judge .vehicles vehicles,
    judge .communications true, judge .asde true]

def setting : List Act := settingWith true

def preview : List Act :=
  [inc .review, inc .observe, inc .listen, incV .correlate true, inc .ready]

def questions : List Act :=
  [ask 1, answer 1 true, resolve 1, ask 2, answer 2 true, resolve 2]

def briefing : List Act :=
  [brief .weather true, brief .aircraft true, brief .vehicles true, brief .communications true,
    outV .convey true, outV .display true] ++ questions ++
    [incV .asde true, incV .assessIncoming true, outV .assessOutgoing true]

def transfer : List Act := [inc .assume, release 1405]

def review : List Act :=
  [incV .verify true, incV .equipment true, outV .advise true, out .check,
    judge .assistance false, judge .corrections false, signOn 1405, out .signOff,
    judge .recorded true]

def full : List Act := setting ++ preview ++ briefing ++ transfer ++ review

def met17 : List Grade := List.replicate 17 .met

/-- Every finding is met, both answers are met, and the attempt is observed. -/
theorem complete_relief :
    grades full = met17 ∧ answers full = (.met, .met) ∧
    (run crew (after full)).after.attempted = true := by
  decide +kernel

theorem complete_conditions : Completed crew roster (after full) :=
  (relief_met crew roster (after full)).mp (by decide +kernel)

/-- Before the attempt, the answer for assumption is a query: it is met when every precondition
holds.  The answer for the completed relief is unknown, since the host has not judged the need
for assistance and corrections or the recording, and the transfer and review are pending. -/
theorem ready_to_assume :
    answers (setting ++ preview ++ briefing) = (.met, .unknown) ∧
    (grades (setting ++ preview ++ briefing)).drop 7 =
      [.pending, .pending, .pending, .pending, .unknown, .unknown, .pending, .met, .unknown,
        .met] ∧
    (run crew (after (setting ++ preview ++ briefing))).after.attempted = false := by
  decide +kernel

def withdrawn := setting ++ preview ++ briefing ++ [incV .assessIncoming false]

theorem current_assessment :
    answers withdrawn = (.pending, .unknown) ∧
    answers (withdrawn ++ transfer ++ [incV .assessIncoming true] ++ review) = (.failed, .failed) ∧
    answers (withdrawn ++ [incV .assessIncoming true] ++ transfer ++ review) = (.met, .met) ∧
    answers (setting ++ preview ++ briefing ++ [outV .assessOutgoing false] ++ transfer ++ review) =
      (.failed, .failed) ∧
    answers (full ++ [outV .assessOutgoing false]) = (.met, .met) := by
  decide +kernel

/-! ## Questions -/

/-- Question 1 is answered and resolved; question 2 has only an incomplete answer, and the
answer to question 1 does not settle it.  Before the attempt the answer for assumption is
pending. -/
def openQuestion : List Act :=
  setting ++ preview ++
    [brief .weather true, brief .aircraft true, brief .vehicles true, brief .communications true,
      outV .convey true, outV .display true, ask 1, ask 2, answer 1 true, resolve 1,
      answer 2 false, incV .asde true, incV .assessIncoming true, outV .assessOutgoing true]

theorem open_question :
    question 1 openQuestion = (.met, .met) ∧ question 2 openQuestion = (.pending, .pending) ∧
    answers openQuestion = (.pending, .unknown) := by
  decide +kernel

/-- The incoming specialist assumes while question 2 is open, and question 2 is answered and
resolved afterwards, with the rest of the relief complete.  The failure at assumption stays;
question 2's progress shows the late resolution. -/
def lateAnswer : List Act :=
  openQuestion ++ transfer ++ [answer 2 true, resolve 2] ++ review

theorem premature_then_late_answer :
    question 2 (openQuestion ++ [inc .assume]) = (.failed, .pending) ∧
    answers (openQuestion ++ [inc .assume]) = (.failed, .failed) ∧
    question 2 lateAnswer = (.failed, .met) ∧ answers lateAnswer = (.failed, .failed) ∧
    (run crew (after lateAnswer)).after.attempted = true := by
  decide +kernel

/-- A second ask of a resolved question opens it again: the earlier answer does not settle it. -/
theorem reask :
    question 1 (setting ++ preview ++ briefing ++ [ask 1]) = (.pending, .pending) := by
  decide +kernel

/-- After an incomplete answer, the incoming specialist asks question 2 again, which starts a new
attempt at it; a complete answer and a resolution then settle it. -/
theorem repeated_ask :
    question 2 (openQuestion ++ [ask 2, answer 2 true, resolve 2]) = (.met, .met) ∧
    answers (openQuestion ++ [ask 2, answer 2 true, resolve 2] ++ transfer ++ review) =
      (.met, .met) := by
  decide +kernel

/-- An answer to question 2 before any ask of it is irregular: question 2 is inconsistent for
assumption, and so is the answer for assumption, although the later ask, answer, and resolution
complete its stage. -/
def answeredFirst : List Act :=
  setting ++ preview ++
    [brief .weather true, brief .aircraft true, brief .vehicles true, brief .communications true,
      outV .convey true, outV .display true, ask 1, answer 1 true, resolve 1, answer 2 true,
      ask 2, answer 2 true, resolve 2, incV .asde true, incV .assessIncoming true,
      outV .assessOutgoing true]

theorem question_out_of_order :
    question 2 answeredFirst = (.inconsistent, .inconsistent) ∧
    answers (answeredFirst ++ transfer ++ review) = (.inconsistent, .inconsistent) ∧
    (Question.run crew 2 (after answeredFirst)).stage = .resolved := by
  decide +kernel

/-- An answer about the question 0, which no roster holds, is irregular before the attempt. -/
def zeroQuestion : List Act :=
  setting ++ preview ++ [answer 0 true] ++ briefing

/-- After the attempt, an act about the question 0 and an act about a review question by the
wrong specialist are irregular acts of the episode, while a resolution of a review question
without an answer is outside the completed relief. -/
theorem question_zero :
    answers (zeroQuestion ++ transfer ++ review) = (.inconsistent, .inconsistent) ∧
    grade .regularBefore (run crew (after zeroQuestion)) = .inconsistent ∧
    answers (full ++ [ask 0]) = (.met, .inconsistent) ∧
    answers (full ++ [{ ask 7 with actor := 11 }]) = (.met, .inconsistent) ∧
    answers (full ++ [resolve 7]) = (.met, .met) := by
  decide +kernel

/-! ## Briefing coverage -/

/-- The aircraft traffic is briefed without full coverage: pending before the attempt, failed at
it. -/
def partialTraffic : List Act :=
  setting ++ preview ++
    [brief .weather true, brief .aircraft false, brief .vehicles true, brief .communications true,
      outV .convey true, outV .display true] ++ questions ++
    [incV .asde true, incV .assessIncoming true, outV .assessOutgoing true]

theorem incomplete_traffic :
    grade .briefing (run crew (after partialTraffic)) = .pending ∧
    grade .briefing (run crew (after (partialTraffic ++ [inc .assume]))) = .failed ∧
    answers (partialTraffic ++ transfer ++ review) = (.failed, .failed) := by
  decide +kernel

/-- An active vehicle makes vehicle traffic applicable, and the briefing omits it; with no active
vehicle, the host judges vehicle traffic not applicable. -/
def vehicleOmittedWith (vehicles : Bool) : List Act :=
  settingWith vehicles ++ preview ++
    [brief .weather true, brief .aircraft true, brief .communications true, outV .convey true,
      outV .display true] ++ questions ++
    [incV .asde true, incV .assessIncoming true, outV .assessOutgoing true] ++ transfer ++ review

def vehicleOmitted : List Act := vehicleOmittedWith true

theorem vehicle_not_covered :
    grade .briefing (run crew (after vehicleOmitted)) = .failed ∧
    answers vehicleOmitted = (.failed, .failed) ∧
    answers (vehicleOmittedWith false) = (.met, .met) := by
  decide +kernel

/-! ## The preview -/

/-- A pre-position briefing that the host judges an authorized equivalent replaces the review of
the checklist and the status information area; one that it does not judge authorized does not. -/
def alternate (authorized : Bool) : List Act :=
  setting ++
    [incV .prebrief authorized, inc .observe, inc .listen, incV .correlate true, inc .ready] ++
    briefing ++ transfer ++ review

theorem alternate_status_review :
    answers (alternate true) = (.met, .met) ∧
    grade .preview (run crew (after (alternate false))) = .failed ∧
    answers (alternate false) = (.failed, .failed) := by
  decide +kernel

/-- `ready` before listening ends the preview: the later listening and a second `ready` do not
complete it, and the second `ready` is irregular. -/
theorem early_ready :
    grade .preview (run crew (after (setting ++ [inc .review, inc .observe, incV .correlate true,
      inc .ready]))) = .failed ∧
    (grades (setting ++ [inc .review, inc .observe, incV .correlate true, inc .ready,
      inc .listen, inc .ready] ++ briefing)).take 7 =
      [.met, .met, .failed, .met, .met, .met, .inconsistent] := by
  decide +kernel

/-! ## The transfer -/

/-- A release before the attempt is irregular, and the later release completes the transfer. -/
def reversed : List Act :=
  setting ++ preview ++ briefing ++ [release 1405, inc .assume, release 1405] ++ review

theorem reversed_release :
    grade .regularBefore (run crew (after reversed)) = .inconsistent ∧
    grade .transfer (run crew (after reversed)) = .met ∧
    answers reversed = (.inconsistent, .inconsistent) ∧
    grade .transfer (run crew (after (setting ++ preview ++ briefing ++ [release 1405]))) =
      .pending := by
  decide +kernel

/-- A second indication of assumption is irregular after the attempt; the answer for assumption
stays met. -/
theorem duplicate_assumption :
    answers (full ++ [inc .assume]) = (.met, .inconsistent) ∧
    grade .regularAfter (run crew (after (full ++ [inc .assume]))) = .inconsistent := by
  decide +kernel

/-- A second sign-off or indication of completion is irregular after the attempt. -/
theorem duplicate_sign_off :
    answers (full ++ [out .complete]) = (.met, .inconsistent) ∧
    grade .regularAfter (run crew (after (full ++ [out .signOff]))) = .inconsistent := by
  decide +kernel

/-- A release reported with the incoming specialist as its actor is irregular and transfers
nothing. -/
theorem wrong_actor :
    answers (setting ++ preview ++ briefing ++ [inc .assume, { release 1405 with actor := 22 }])
      = (.met, .inconsistent) ∧
    grade .transfer (run crew (after (setting ++ preview ++ briefing ++
      [inc .assume, { release 1405 with actor := 22 }]))) = .pending := by
  decide +kernel

/-! ## The review -/

def reviewWith (assistance : List Act) : List Act :=
  setting ++ preview ++ briefing ++ transfer ++
    [incV .verify true, incV .equipment true, outV .advise true, out .check] ++ assistance ++
    [judge .corrections false, signOn 1405, out .signOff, judge .recorded true]

/-- A needed assistance step omitted before sign-on fails.  The check suffices
when assistance is unnecessary.  The need may also be unknown. -/
theorem conditional_assistance :
    grade .assistance (run crew (after (reviewWith [judge .assistance true]))) = .failed ∧
    answers (reviewWith [judge .assistance true, outV .assist true]) = (.met, .met) ∧
    answers (reviewWith [judge .assistance false]) = (.met, .met) ∧
    grade .assistance (run crew (after (reviewWith []))) = .unknown ∧
    answers (reviewWith []) = (.met, .unknown) := by
  decide +kernel

def briefingNoAsde : List Act :=
  [brief .weather true, brief .aircraft true, brief .vehicles true, brief .communications true,
    outV .convey true, outV .display true] ++ questions ++
    [incV .assessIncoming true, outV .assessOutgoing true]

def asdeAfter (determinations : List Act) : List Act :=
  setting ++ preview ++ briefingNoAsde ++ transfer ++ determinations ++ review

/-- ASDE status not determined during the briefing: pending while absent, failed when the host
judges the determination after the attempt late, and met when it judges it as soon as
possible. -/
theorem asde_late_or_absent :
    grade .asde (run crew (after (asdeAfter []))) = .pending ∧
    answers (asdeAfter []) = (.met, .pending) ∧
    grade .asde (run crew (after (asdeAfter [incV .asde false]))) = .failed ∧
    answers (asdeAfter [incV .asde false]) = (.met, .failed) ∧
    answers (asdeAfter [incV .asde true]) = (.met, .met) := by
  decide +kernel

def signedAt (t : UInt64) : List Act :=
  setting ++ preview ++ briefing ++ transfer ++
    [incV .verify true, incV .equipment true, outV .advise true, out .check,
      judge .assistance false, judge .corrections false, signOn t, out .signOff,
      judge .recorded true]

/-- The first determination after the attempt decides: a later one judged as soon as possible
does not undo a late one. -/
theorem asde_first_decides :
    grade .asde (run crew (after (asdeAfter [incV .asde false, incV .asde true]))) = .failed ∧
    grade .asde (run crew (after (asdeAfter [incV .asde true, incV .asde false]))) = .met := by
  decide +kernel

/-- The sign-on with the release time completes the signing; one with another time fails it. -/
theorem sign_on_time :
    answers (signedAt 1405) = (.met, .met) ∧
    grade .signing (run crew (after (signedAt 1406))) = .failed ∧
    answers (signedAt 1406) = (.met, .failed) := by
  decide +kernel

def wrongSigner : List Act :=
  setting ++ preview ++ briefing ++ transfer ++ review.take 6 ++
    [{ signOn 1405 with actor := 22 }, out .signOff, judge .recorded true]

def signOffFirst : List Act :=
  setting ++ preview ++ briefing ++ transfer ++ review.take 6 ++
    [out .signOff, signOn 1405, judge .recorded true]

theorem briefing_questions :
    answers (setting ++ questions ++ preview ++ briefing ++ transfer ++ review) =
      (.inconsistent, .inconsistent) := by
  decide +kernel

theorem outgoing_signs :
    answers wrongSigner = (.met, .inconsistent) ∧
    grade .signing (run crew (after wrongSigner)) = .pending ∧
    answers signOffFirst = (.met, .inconsistent) ∧
    grade .signing (run crew (after signOffFirst)) = .pending := by
  decide +kernel

theorem nothing_supplied :
    answers (setting ++ preview ++ briefing ++ transfer ++
      [incV .equipment true, outV .advise true, out .check, judge .assistance false,
        judge .corrections false, signOn 1405, out .signOff, judge .recorded true,
        incV .verify true]) = (.met, .failed) ∧
    grade .briefing (run crew (after (vehicleOmitted ++ [judge .recorded true]))) = .failed := by
  decide +kernel

end Demos.ATC.Relief.Cases
