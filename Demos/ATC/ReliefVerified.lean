module

public import Demos.ATC.ReliefWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The relief module: `update`, `track`, `assess`, `questionStanding`, `questionProgress`,
`combine`, `answerAssumption`, `answerRelief`, and `attempt` take and return words, and call the
source functions of the checker and of the findings on the decoded values.  The word structures
pass as their words in the order of their fields, and the source structures and enumerations have
the `Flat` instances that the compiled source functions take. -/

namespace Demos.ATC.Relief

open LeanExe.Pipeline

set_option synthInstance.maxSize 4096

instance : Flat Role UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Topic UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Point UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Tag UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Value UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Grade UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Stage UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Finding UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Setup (UInt64 × UInt64) :=
  ⟨fun s => (s.outgoing, s.incoming)⟩

instance : Flat Act (Tag × UInt64 × UInt64 × Topic × Point × Bool × UInt64) :=
  ⟨fun a => (a.tag, a.actor, a.question, a.topic, a.point, a.value, a.time)⟩

instance : Flat Judgments (Value × Value × Value × Value × Value × Value × Value × Value × Value ×
    Value × Value × Value × Value) :=
  ⟨fun j => (j.atPosition, j.authorized, j.checklist, j.abnormal, j.special, j.weather, j.aircraft,
    j.vehicles, j.communications, j.asde, j.assistance, j.corrections, j.recorded)⟩

instance : Flat Marks (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun m => (m.reviewed, m.observed, m.listened, m.correlated, m.readied, m.abnormal, m.special,
    m.weather, m.aircraft, m.vehicles, m.communications, m.conveyed, m.displayed, m.relayed,
    m.assessedIncoming, m.assessedOutgoing, m.asdeBriefed)⟩

instance : Flat After (Bool × Bool × Bool × UInt64 × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun f => (f.attempted, f.released, f.noted, f.releaseTime, f.signedOn, f.signMatch, f.ended,
    f.verified, f.equipment, f.advised, f.checked, f.assisted, f.notified, f.asdeTimely,
    f.asdeLate)⟩

instance : Flat Episode (Judgments × Marks × After × Bool × Bool) :=
  ⟨fun e => (e.judgments, e.marks, e.after, e.early, e.late)⟩

instance : Flat Question (UInt64 × Stage × Bool × Bool × Stage × Bool) :=
  ⟨fun r => (r.id, r.stage, r.irregular, r.attempted, r.frozen, r.frozenIrregular)⟩

instance : Flat JudgmentsWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun j => (j.atPosition, j.authorized, j.checklist, j.abnormal, j.special, j.weather, j.aircraft,
    j.vehicles, j.communications, j.asde, j.assistance, j.corrections, j.recorded)⟩

instance : Flat MarksWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun m => (m.reviewed, m.observed, m.listened, m.correlated, m.readied, m.abnormal, m.special,
    m.weather, m.aircraft, m.vehicles, m.communications, m.conveyed, m.displayed, m.relayed,
    m.assessedIncoming, m.assessedOutgoing, m.asdeBriefed)⟩

instance : Flat AfterWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun f => (f.attempted, f.released, f.noted, f.releaseTime, f.signedOn, f.signMatch, f.ended,
    f.verified, f.equipment, f.advised, f.checked, f.assisted, f.notified, f.asdeTimely,
    f.asdeLate)⟩

instance : Flat EpisodeWords (JudgmentsWords × MarksWords × AfterWords × UInt64 × UInt64) :=
  ⟨fun e => (e.judgments, e.marks, e.after, e.early, e.late)⟩

instance : Flat QuestionWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.id, r.stage, r.irregular, r.attempted, r.frozen, r.frozenIrregular)⟩

instance : Flat ActWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun x => (x.tag, x.actor, x.question, x.topic, x.point, x.value, x.time)⟩

verified_compile (exports := [update, track, assess, questionStanding, questionProgress, combine,
    answerAssumption, answerRelief, attempt])
    compiled :=
  [Tag.role, Setup.attributed, step, isAttempt, Value.note, Value.either, Grade.worse,
   Value.toGrade, window, applied, Judgments.applies, Marks.covered, topicGrade, briefingGrade,
   previewDone, asdeGrade, grade, assumptionGrade, reliefGrade, stageGrade, Question.standing,
   Question.progress,
   noteAt, irregularAct, advanceJudgments, briefs, advanceMarks, advanceAfter, advance,
   aboutQuestion, advanceQuestion, tagWord, tagOf, topicWord, topicOf, pointWord, pointOf,
   valueWord, valueOf, stageWord, stageFrom, gradeWord, gradeOf, findingWord, findingOf, bit,
   flagOf, encodeJudgments, decodeJudgments, sameJudgments, encodeMarks, decodeMarks, sameMarks,
   encodeAfter, decodeAfter, sameAfter, encodeQuestion, decodeQuestion, sameQuestion, encodeEpisode,
   decodeEpisode, sameEpisode, encodeAct, decodeAct, sameAct, Tag.valued, normAct, setupOk,
   findingOk, gradeOk, episodeOk, questionOk, actOk, update, track, assess, questionStanding,
   questionProgress, combine, answerAssumption, answerRelief, attempt]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Relief.compiled.module

end Demos.ATC.Relief
