module

public import Demos.ATC.ReliefCases

@[expose] public section

/-! The relief on machine words.  The host keeps the words of the episode record and of the
record of each question of its roster.  `update` gives the episode words after one act, `track`
the words of one question after one act, `assess` the grade of one finding, `questionStanding`
and `questionProgress` the grade of one question for assumption and its current progress,
`combine` the worse of two grades, `answerAssumption` and `answerRelief` the combined answers
from the episode words and the grade of the roster's questions, and `attempt` the observation of
the attempt.  Each call checks the whole word of every tag, topic, point, value, stage, flag,
finding, and grade, the canonical form of an act, and the setup, before it decodes; it returns a
code of its own for malformed words, and otherwise computes the source functions of
`Demos/ATC/Relief.lean` and `Demos/ATC/ReliefSpec.lean` on the decoded values.  The checks test
the range of each word; they do not test whether a history could produce the record words.

| Record | Words, in order |
|---|---|
| setup | outgoing identity, incoming identity (any words other than 0, distinct) |
| act | tag, actor, question, topic, point, value (flag), time; the actor, question, and time |
| | are any words where the tag reads them and 0 where it does not |
| episode | 13 judgment values in point order, 17 marks (flag) in the order of `Marks`, the |
| | 15 words of `After` (flags, and the release time as any word), early (flag), late (flag) |
| question | identity (any word other than 0), stage, irregular (flag), attempted (flag), |
| | frozen stage, frozen irregular (flag) |

| Word | Values |
|---|---|
| tag | 0 review, 1 prebrief, 2 observe, 3 listen, 4 correlate, 5 ready, 6 brief, 7 convey, |
| | 8 display, 9 relay, 10 assessIncoming, 11 assessOutgoing, 12 ask, 13 answer, 14 resolve, |
| | 15 asde, 16 assume, 17 release, 18 verify, 19 equipment, 20 advise, 21 check, 22 assist, |
| | 23 notify, 24 signOn, 25 signOff, 26 complete, 27 judge |
| topic | 0 abnormal, 1 special, 2 weather, 3 aircraft, 4 vehicles, 5 communications |
| point | 0 atPosition, 1 authorized, 2 checklist, 3 abnormal, 4 special, 5 weather, 6 aircraft, |
| | 7 vehicles, 8 communications, 9 asde, 10 assistance, 11 corrections, 12 recorded |
| value | 0 unknown, 1 yes, 2 no, 3 conflict |
| stage | 0 unasked, 1 asked, 2 answered, 3 resolved |
| finding | 0 location, 1 checklist, 2 preview, 3 briefing, 4 status, 5 assessment, |
| | 6 regularBefore, 7 transfer, 8 verification, 9 equipment, 10 advice, 11 assistance, |
| | 12 corrections, 13 signing, 14 asde, 15 recording, 16 regularAfter |
| grade | 0 met, 1 failed, 2 pending, 3 unknown, 4 inconsistent |
| flag | 0 false, 1 true |

An act is canonical when every field that its tag does not read is 0: the actor of a judgment,
the question of an act other than `ask`, `answer`, and `resolve`, the topic of an act other than
`brief`, the point of an act other than `judge`, the value of an act whose tag reads none
(`review`, `observe`, `listen`, `ready`, `ask`, `resolve`, `assume`, `check`, `signOn`, `signOff`,
`complete`), and the time of an act other than `release` and `signOn`.

| Code | Meaning |
|---|---|
| 0 | the words were well formed and the result is the source function's |
| 1 | malformed setup: an identity 0, or equal identities |
| 2 | malformed episode words |
| 3 | malformed act words: a word out of range, or a noncanonical act |
| 4 | malformed question words: a word out of range, or the identity 0 |
| 5 | malformed finding word |
| 6 | malformed grade word |

`update` checks the setup (1), the episode (2), and the act (3) in that order, and `track` the
setup (1), the question (4), and the act (3).  On malformed words `update` and `track` return the
record words as received, `assess`, `questionStanding`, `questionProgress`, `combine`, and the
answers return the grade word 3 (unknown), and `attempt` returns 0. -/

namespace Demos.ATC.Relief

/-! ## Words of the enumerations -/

def tagWord : Tag → UInt64
  | .review => 0
  | .prebrief => 1
  | .observe => 2
  | .listen => 3
  | .correlate => 4
  | .ready => 5
  | .brief => 6
  | .convey => 7
  | .display => 8
  | .relay => 9
  | .assessIncoming => 10
  | .assessOutgoing => 11
  | .ask => 12
  | .answer => 13
  | .resolve => 14
  | .asde => 15
  | .assume => 16
  | .release => 17
  | .verify => 18
  | .equipment => 19
  | .advise => 20
  | .check => 21
  | .assist => 22
  | .notify => 23
  | .signOn => 24
  | .signOff => 25
  | .complete => 26
  | .judge => 27

def tagOf (w : UInt64) : Tag :=
  if w = 0 then .review
  else if w = 1 then .prebrief
  else if w = 2 then .observe
  else if w = 3 then .listen
  else if w = 4 then .correlate
  else if w = 5 then .ready
  else if w = 6 then .brief
  else if w = 7 then .convey
  else if w = 8 then .display
  else if w = 9 then .relay
  else if w = 10 then .assessIncoming
  else if w = 11 then .assessOutgoing
  else if w = 12 then .ask
  else if w = 13 then .answer
  else if w = 14 then .resolve
  else if w = 15 then .asde
  else if w = 16 then .assume
  else if w = 17 then .release
  else if w = 18 then .verify
  else if w = 19 then .equipment
  else if w = 20 then .advise
  else if w = 21 then .check
  else if w = 22 then .assist
  else if w = 23 then .notify
  else if w = 24 then .signOn
  else if w = 25 then .signOff
  else if w = 26 then .complete
  else .judge

def topicWord : Topic → UInt64
  | .abnormal => 0
  | .special => 1
  | .weather => 2
  | .aircraft => 3
  | .vehicles => 4
  | .communications => 5

def topicOf (w : UInt64) : Topic :=
  if w = 0 then .abnormal
  else if w = 1 then .special
  else if w = 2 then .weather
  else if w = 3 then .aircraft
  else if w = 4 then .vehicles
  else .communications

def pointWord : Point → UInt64
  | .atPosition => 0
  | .authorized => 1
  | .checklist => 2
  | .abnormal => 3
  | .special => 4
  | .weather => 5
  | .aircraft => 6
  | .vehicles => 7
  | .communications => 8
  | .asde => 9
  | .assistance => 10
  | .corrections => 11
  | .recorded => 12

def pointOf (w : UInt64) : Point :=
  if w = 0 then .atPosition
  else if w = 1 then .authorized
  else if w = 2 then .checklist
  else if w = 3 then .abnormal
  else if w = 4 then .special
  else if w = 5 then .weather
  else if w = 6 then .aircraft
  else if w = 7 then .vehicles
  else if w = 8 then .communications
  else if w = 9 then .asde
  else if w = 10 then .assistance
  else if w = 11 then .corrections
  else .recorded

def valueWord : Value → UInt64
  | .unknown => 0
  | .yes => 1
  | .no => 2
  | .conflict => 3

def valueOf (w : UInt64) : Value :=
  if w = 0 then .unknown
  else if w = 1 then .yes
  else if w = 2 then .no
  else .conflict

def stageWord : Stage → UInt64
  | .unasked => 0
  | .asked => 1
  | .answered => 2
  | .resolved => 3

def stageFrom (w : UInt64) : Stage :=
  if w = 0 then .unasked
  else if w = 1 then .asked
  else if w = 2 then .answered
  else .resolved

def gradeWord : Grade → UInt64
  | .met => 0
  | .failed => 1
  | .pending => 2
  | .unknown => 3
  | .inconsistent => 4

def gradeOf (w : UInt64) : Grade :=
  if w = 0 then .met
  else if w = 1 then .failed
  else if w = 2 then .pending
  else if w = 3 then .unknown
  else .inconsistent

def findingWord : Finding → UInt64
  | .location => 0
  | .checklist => 1
  | .preview => 2
  | .briefing => 3
  | .status => 4
  | .assessment => 5
  | .regularBefore => 6
  | .transfer => 7
  | .verification => 8
  | .equipment => 9
  | .advice => 10
  | .assistance => 11
  | .corrections => 12
  | .signing => 13
  | .asde => 14
  | .recording => 15
  | .regularAfter => 16

def findingOf (w : UInt64) : Finding :=
  if w = 0 then .location
  else if w = 1 then .checklist
  else if w = 2 then .preview
  else if w = 3 then .briefing
  else if w = 4 then .status
  else if w = 5 then .assessment
  else if w = 6 then .regularBefore
  else if w = 7 then .transfer
  else if w = 8 then .verification
  else if w = 9 then .equipment
  else if w = 10 then .advice
  else if w = 11 then .assistance
  else if w = 12 then .corrections
  else if w = 13 then .signing
  else if w = 14 then .asde
  else if w = 15 then .recording
  else .regularAfter

def bit (b : Bool) : UInt64 := if b then 1 else 0

def flagOf (w : UInt64) : Bool := w == 1

/-! ## Words of the records -/

structure JudgmentsWords where
  atPosition : UInt64
  authorized : UInt64
  checklist : UInt64
  abnormal : UInt64
  special : UInt64
  weather : UInt64
  aircraft : UInt64
  vehicles : UInt64
  communications : UInt64
  asde : UInt64
  assistance : UInt64
  corrections : UInt64
  recorded : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeJudgments (j : Judgments) : JudgmentsWords :=
  ⟨valueWord j.atPosition, valueWord j.authorized, valueWord j.checklist, valueWord j.abnormal,
    valueWord j.special, valueWord j.weather, valueWord j.aircraft, valueWord j.vehicles,
    valueWord j.communications, valueWord j.asde, valueWord j.assistance, valueWord j.corrections,
    valueWord j.recorded⟩

def decodeJudgments (w : JudgmentsWords) : Judgments :=
  ⟨valueOf w.atPosition, valueOf w.authorized, valueOf w.checklist, valueOf w.abnormal,
    valueOf w.special, valueOf w.weather, valueOf w.aircraft, valueOf w.vehicles,
    valueOf w.communications, valueOf w.asde, valueOf w.assistance, valueOf w.corrections,
    valueOf w.recorded⟩

def sameJudgments (x y : JudgmentsWords) : Bool :=
  x.atPosition == y.atPosition && x.authorized == y.authorized && x.checklist == y.checklist &&
    x.abnormal == y.abnormal && x.special == y.special && x.weather == y.weather &&
    x.aircraft == y.aircraft && x.vehicles == y.vehicles && x.communications == y.communications &&
    x.asde == y.asde && x.assistance == y.assistance && x.corrections == y.corrections &&
    x.recorded == y.recorded

def JudgmentsWords.list (j : JudgmentsWords) : List UInt64 :=
  [j.atPosition, j.authorized, j.checklist, j.abnormal, j.special, j.weather, j.aircraft,
    j.vehicles, j.communications, j.asde, j.assistance, j.corrections, j.recorded]

structure MarksWords where
  reviewed : UInt64
  observed : UInt64
  listened : UInt64
  correlated : UInt64
  readied : UInt64
  abnormal : UInt64
  special : UInt64
  weather : UInt64
  aircraft : UInt64
  vehicles : UInt64
  communications : UInt64
  conveyed : UInt64
  displayed : UInt64
  relayed : UInt64
  assessedIncoming : UInt64
  assessedOutgoing : UInt64
  asdeBriefed : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeMarks (m : Marks) : MarksWords :=
  ⟨bit m.reviewed, bit m.observed, bit m.listened, bit m.correlated, bit m.readied, bit m.abnormal,
    bit m.special, bit m.weather, bit m.aircraft, bit m.vehicles, bit m.communications,
    bit m.conveyed, bit m.displayed, bit m.relayed, bit m.assessedIncoming, bit m.assessedOutgoing,
    bit m.asdeBriefed⟩

def decodeMarks (w : MarksWords) : Marks :=
  ⟨flagOf w.reviewed, flagOf w.observed, flagOf w.listened, flagOf w.correlated, flagOf w.readied,
    flagOf w.abnormal, flagOf w.special, flagOf w.weather, flagOf w.aircraft, flagOf w.vehicles,
    flagOf w.communications, flagOf w.conveyed, flagOf w.displayed, flagOf w.relayed,
    flagOf w.assessedIncoming, flagOf w.assessedOutgoing, flagOf w.asdeBriefed⟩

def sameMarks (x y : MarksWords) : Bool :=
  x.reviewed == y.reviewed && x.observed == y.observed && x.listened == y.listened &&
    x.correlated == y.correlated && x.readied == y.readied && x.abnormal == y.abnormal &&
    x.special == y.special && x.weather == y.weather && x.aircraft == y.aircraft &&
    x.vehicles == y.vehicles && x.communications == y.communications && x.conveyed == y.conveyed &&
    x.displayed == y.displayed && x.relayed == y.relayed &&
    x.assessedIncoming == y.assessedIncoming && x.assessedOutgoing == y.assessedOutgoing &&
    x.asdeBriefed == y.asdeBriefed

def MarksWords.list (m : MarksWords) : List UInt64 :=
  [m.reviewed, m.observed, m.listened, m.correlated, m.readied, m.abnormal, m.special, m.weather,
    m.aircraft, m.vehicles, m.communications, m.conveyed, m.displayed, m.relayed,
    m.assessedIncoming, m.assessedOutgoing, m.asdeBriefed]

structure AfterWords where
  attempted : UInt64
  released : UInt64
  noted : UInt64
  releaseTime : UInt64
  signedOn : UInt64
  signMatch : UInt64
  ended : UInt64
  verified : UInt64
  equipment : UInt64
  advised : UInt64
  checked : UInt64
  assisted : UInt64
  notified : UInt64
  asdeTimely : UInt64
  asdeLate : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeAfter (a : After) : AfterWords :=
  ⟨bit a.attempted, bit a.released, bit a.noted, a.releaseTime, bit a.signedOn, bit a.signMatch,
    bit a.ended, bit a.verified, bit a.equipment, bit a.advised, bit a.checked, bit a.assisted,
    bit a.notified, bit a.asdeTimely, bit a.asdeLate⟩

def decodeAfter (w : AfterWords) : After :=
  ⟨flagOf w.attempted, flagOf w.released, flagOf w.noted, w.releaseTime, flagOf w.signedOn,
    flagOf w.signMatch, flagOf w.ended, flagOf w.verified, flagOf w.equipment, flagOf w.advised,
    flagOf w.checked, flagOf w.assisted, flagOf w.notified, flagOf w.asdeTimely, flagOf w.asdeLate⟩

def sameAfter (x y : AfterWords) : Bool :=
  x.attempted == y.attempted && x.released == y.released && x.noted == y.noted &&
    x.releaseTime == y.releaseTime && x.signedOn == y.signedOn && x.signMatch == y.signMatch &&
    x.ended == y.ended && x.verified == y.verified && x.equipment == y.equipment &&
    x.advised == y.advised && x.checked == y.checked && x.assisted == y.assisted &&
    x.notified == y.notified && x.asdeTimely == y.asdeTimely && x.asdeLate == y.asdeLate

def AfterWords.list (a : AfterWords) : List UInt64 :=
  [a.attempted, a.released, a.noted, a.releaseTime, a.signedOn, a.signMatch, a.ended, a.verified,
    a.equipment, a.advised, a.checked, a.assisted, a.notified, a.asdeTimely, a.asdeLate]

structure QuestionWords where
  id : UInt64
  stage : UInt64
  irregular : UInt64
  attempted : UInt64
  frozen : UInt64
  frozenIrregular : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeQuestion (q : Question) : QuestionWords :=
  ⟨q.id, stageWord q.stage, bit q.irregular, bit q.attempted, stageWord q.frozen,
    bit q.frozenIrregular⟩

def decodeQuestion (w : QuestionWords) : Question :=
  ⟨w.id, stageFrom w.stage, flagOf w.irregular, flagOf w.attempted, stageFrom w.frozen,
    flagOf w.frozenIrregular⟩

def sameQuestion (x y : QuestionWords) : Bool :=
  x.id == y.id && x.stage == y.stage && x.irregular == y.irregular && x.attempted == y.attempted &&
    x.frozen == y.frozen && x.frozenIrregular == y.frozenIrregular

def QuestionWords.list (q : QuestionWords) : List UInt64 :=
  [q.id, q.stage, q.irregular, q.attempted, q.frozen, q.frozenIrregular]

structure EpisodeWords where
  judgments : JudgmentsWords
  marks : MarksWords
  after : AfterWords
  early : UInt64
  late : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeEpisode (e : Episode) : EpisodeWords :=
  ⟨encodeJudgments e.judgments, encodeMarks e.marks, encodeAfter e.after, bit e.early,
    bit e.late⟩

def decodeEpisode (w : EpisodeWords) : Episode :=
  ⟨decodeJudgments w.judgments, decodeMarks w.marks, decodeAfter w.after, flagOf w.early,
    flagOf w.late⟩

def sameEpisode (x y : EpisodeWords) : Bool :=
  sameJudgments x.judgments y.judgments && sameMarks x.marks y.marks &&
    sameAfter x.after y.after && x.early == y.early && x.late == y.late

def EpisodeWords.list (e : EpisodeWords) : List UInt64 :=
  e.judgments.list ++ e.marks.list ++ e.after.list ++ [e.early, e.late]

structure ActWords where
  tag : UInt64
  actor : UInt64
  question : UInt64
  topic : UInt64
  point : UInt64
  value : UInt64
  time : UInt64
  deriving DecidableEq, Repr, Inhabited

def encodeAct (a : Act) : ActWords :=
  ⟨tagWord a.tag, a.actor, a.question, topicWord a.topic, pointWord a.point, bit a.value, a.time⟩

def decodeAct (w : ActWords) : Act :=
  ⟨tagOf w.tag, w.actor, w.question, topicOf w.topic, pointOf w.point, flagOf w.value, w.time⟩

def sameAct (x y : ActWords) : Bool :=
  x.tag == y.tag && x.actor == y.actor && x.question == y.question && x.topic == y.topic &&
    x.point == y.point && x.value == y.value && x.time == y.time

def ActWords.list (x : ActWords) : List UInt64 :=
  [x.tag, x.actor, x.question, x.topic, x.point, x.value, x.time]

def Setup.list (s : Setup) : List UInt64 := [s.outgoing, s.incoming]

/-- A tag that reads the value of its act. -/
def Tag.valued : Tag → Bool
  | .review => false
  | .prebrief => true
  | .observe => false
  | .listen => false
  | .correlate => true
  | .ready => false
  | .brief => true
  | .convey => true
  | .display => true
  | .relay => true
  | .assessIncoming => true
  | .assessOutgoing => true
  | .ask => false
  | .answer => true
  | .resolve => false
  | .asde => true
  | .assume => false
  | .release => true
  | .verify => true
  | .equipment => true
  | .advise => true
  | .check => false
  | .assist => true
  | .notify => true
  | .signOn => false
  | .signOff => false
  | .complete => false
  | .judge => true

/-- The canonical act: every field that its tag does not read is 0. -/
def normAct (a : Act) : Act :=
  ⟨a.tag, if a.tag == .judge then 0 else a.actor,
    if a.tag == .ask || a.tag == .answer || a.tag == .resolve then a.question else 0,
    if a.tag == .brief then a.topic else .abnormal,
    if a.tag == .judge then a.point else .atPosition,
    if a.tag.valued then a.value else false,
    if a.tag == .release || a.tag == .signOn then a.time else 0⟩

/-! ## Checks -/

def setupOk (s : Setup) : Bool := s.outgoing != 0 && s.incoming != 0 && s.outgoing != s.incoming

def findingOk (w : UInt64) : Bool := findingWord (findingOf w) == w

def gradeOk (w : UInt64) : Bool := gradeWord (gradeOf w) == w

def episodeOk (w : EpisodeWords) : Bool := sameEpisode (encodeEpisode (decodeEpisode w)) w

def questionOk (w : QuestionWords) : Bool :=
  sameQuestion (encodeQuestion (decodeQuestion w)) w && w.id != 0

def actOk (w : ActWords) : Bool := sameAct (encodeAct (normAct (decodeAct w))) w

/-! ## The calls -/

/-- The episode words after the act `x`. -/
def update (s : Setup) (e : EpisodeWords) (x : ActWords) : EpisodeWords × UInt64 :=
  if setupOk s then
    if episodeOk e then
      if actOk x then (encodeEpisode (advance s (decodeEpisode e) (decodeAct x)), 0)
      else (e, 3)
    else (e, 2)
  else (e, 1)

/-- The question words after the act `x`. -/
def track (s : Setup) (q : QuestionWords) (x : ActWords) : QuestionWords × UInt64 :=
  if setupOk s then
    if questionOk q then
      if actOk x then (encodeQuestion (advanceQuestion s (decodeQuestion q) (decodeAct x)), 0)
      else (q, 3)
    else (q, 4)
  else (q, 1)

/-- The grade word of the finding `f`. -/
def assess (e : EpisodeWords) (f : UInt64) : UInt64 × UInt64 :=
  if episodeOk e then
    if findingOk f then (gradeWord (grade (findingOf f) (decodeEpisode e)), 0) else (3, 5)
  else (3, 2)

/-- The grade word of a question for assumption. -/
def questionStanding (q : QuestionWords) : UInt64 × UInt64 :=
  if questionOk q then (gradeWord (decodeQuestion q).standing, 0) else (3, 4)

/-- The grade word of a question's current progress. -/
def questionProgress (q : QuestionWords) : UInt64 × UInt64 :=
  if questionOk q then (gradeWord (decodeQuestion q).progress, 0) else (3, 4)

/-- The word of the worse of two grades. -/
def combine (g h : UInt64) : UInt64 × UInt64 :=
  if gradeOk g && gradeOk h then (gradeWord ((gradeOf g).worse (gradeOf h)), 0) else (3, 6)

/-- The answer for assumption from the episode words and the grade word `g` of the roster. -/
def answerAssumption (e : EpisodeWords) (g : UInt64) : UInt64 × UInt64 :=
  if episodeOk e then
    if gradeOk g then (gradeWord (assumptionGrade (decodeEpisode e) (gradeOf g)), 0) else (3, 6)
  else (3, 2)

/-- The answer for the completed relief from the episode words and the grade word `g` of the
roster. -/
def answerRelief (e : EpisodeWords) (g : UInt64) : UInt64 × UInt64 :=
  if episodeOk e then
    if gradeOk g then (gradeWord (reliefGrade (decodeEpisode e) (gradeOf g)), 0) else (3, 6)
  else (3, 2)

/-- The observation of the attempt: 1 when the incoming specialist indicated assumption. -/
def attempt (e : EpisodeWords) : UInt64 × UInt64 :=
  if episodeOk e then (bit (decodeEpisode e).after.attempted, 0) else (0, 2)

/-! ## Decoding encoded words -/

theorem tagOf_word (x : Tag) : tagOf (tagWord x) = x := by cases x <;> rfl
theorem topicOf_word (x : Topic) : topicOf (topicWord x) = x := by cases x <;> rfl
theorem pointOf_word (x : Point) : pointOf (pointWord x) = x := by cases x <;> rfl
theorem valueOf_word (x : Value) : valueOf (valueWord x) = x := by cases x <;> rfl
theorem stageFrom_word (x : Stage) : stageFrom (stageWord x) = x := by cases x <;> rfl
theorem gradeOf_word (x : Grade) : gradeOf (gradeWord x) = x := by cases x <;> rfl
theorem findingOf_word (x : Finding) : findingOf (findingWord x) = x := by cases x <;> rfl
theorem flagOf_bit (b : Bool) : flagOf (bit b) = b := by cases b <;> rfl

theorem decodeJudgments_encode (x : Judgments) : decodeJudgments (encodeJudgments x) = x := by
  cases x
  simp only [decodeJudgments, encodeJudgments, valueOf_word]

theorem decodeMarks_encode (x : Marks) : decodeMarks (encodeMarks x) = x := by
  cases x
  simp only [decodeMarks, encodeMarks, flagOf_bit]

theorem decodeAfter_encode (x : After) : decodeAfter (encodeAfter x) = x := by
  cases x
  simp only [decodeAfter, encodeAfter, flagOf_bit]

theorem decodeEpisode_encode (x : Episode) : decodeEpisode (encodeEpisode x) = x := by
  cases x
  simp only [decodeEpisode, encodeEpisode, decodeJudgments_encode, decodeMarks_encode,
    decodeAfter_encode, flagOf_bit]

theorem decodeQuestion_encode (x : Question) : decodeQuestion (encodeQuestion x) = x := by
  cases x
  simp only [decodeQuestion, encodeQuestion, stageFrom_word, flagOf_bit]

theorem decodeAct_encode (x : Act) : decodeAct (encodeAct x) = x := by
  cases x
  simp only [decodeAct, encodeAct, tagOf_word, topicOf_word, pointOf_word, flagOf_bit]

/-! ## Comparisons of words -/

theorem sameJudgments_iff {x y : JudgmentsWords} : sameJudgments x y = true ↔ x = y := by
  cases x; cases y; simp [sameJudgments, and_assoc]

theorem sameMarks_iff {x y : MarksWords} : sameMarks x y = true ↔ x = y := by
  cases x; cases y; simp [sameMarks, and_assoc]

theorem sameAfter_iff {x y : AfterWords} : sameAfter x y = true ↔ x = y := by
  cases x; cases y; simp [sameAfter, and_assoc]

theorem sameEpisode_iff {x y : EpisodeWords} : sameEpisode x y = true ↔ x = y := by
  cases x; cases y
  simp [sameEpisode, and_assoc, sameJudgments_iff, sameMarks_iff, sameAfter_iff]

theorem sameQuestion_iff {x y : QuestionWords} : sameQuestion x y = true ↔ x = y := by
  cases x; cases y; simp [sameQuestion, and_assoc]

theorem sameAct_iff {x y : ActWords} : sameAct x y = true ↔ x = y := by
  cases x; cases y; simp [sameAct, and_assoc]

/-! ## The checks accept exactly the encodings -/

theorem findingOk_iff {w : UInt64} : findingOk w = true ↔ ∃ x, findingWord x = w := by
  unfold findingOk
  rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, findingOf_word]⟩

theorem gradeOk_iff {w : UInt64} : gradeOk w = true ↔ ∃ x, gradeWord x = w := by
  unfold gradeOk
  rw [beq_iff_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, gradeOf_word]⟩

theorem episodeOk_iff {w : EpisodeWords} : episodeOk w = true ↔ ∃ x, encodeEpisode x = w := by
  unfold episodeOk
  rw [sameEpisode_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => by rw [← h, decodeEpisode_encode]⟩

theorem questionOk_iff {w : QuestionWords} :
    questionOk w = true ↔ ∃ x : Question, encodeQuestion x = w ∧ x.id ≠ 0 := by
  unfold questionOk
  rw [Bool.and_eq_true, sameQuestion_iff, bne_iff_ne]
  constructor
  · rintro ⟨h, n⟩
    exact ⟨_, h, n⟩
  · rintro ⟨x, rfl, n⟩
    exact ⟨by rw [decodeQuestion_encode], n⟩

theorem normAct_normAct (a : Act) : normAct (normAct a) = normAct a := by
  rcases a with ⟨t, actor, q, top, p, v, time⟩
  cases t <;> rfl

/-- Act words pass their check exactly when they are the words of a canonical act. -/
theorem actOk_iff {w : ActWords} : actOk w = true ↔ ∃ x, normAct x = x ∧ encodeAct x = w := by
  unfold actOk
  rw [sameAct_iff]
  constructor
  · intro h
    exact ⟨_, normAct_normAct _, h⟩
  · rintro ⟨x, n, rfl⟩
    rw [decodeAct_encode, n]

theorem setupOk_iff {s : Setup} :
    setupOk s = true ↔ s.outgoing ≠ 0 ∧ s.incoming ≠ 0 ∧ s.outgoing ≠ s.incoming := by
  simp [setupOk, and_assoc]

theorem episodeOk_encode (x : Episode) : episodeOk (encodeEpisode x) = true :=
  episodeOk_iff.mpr ⟨x, rfl⟩
theorem questionOk_encode (x : Question) (n : x.id ≠ 0) : questionOk (encodeQuestion x) = true :=
  questionOk_iff.mpr ⟨x, rfl, n⟩
theorem actOk_encode (x : Act) : actOk (encodeAct (normAct x)) = true :=
  actOk_iff.mpr ⟨_, normAct_normAct x, rfl⟩
theorem findingOk_word (x : Finding) : findingOk (findingWord x) = true :=
  findingOk_iff.mpr ⟨x, rfl⟩
theorem gradeOk_word (x : Grade) : gradeOk (gradeWord x) = true := gradeOk_iff.mpr ⟨x, rfl⟩

/-! ## The canonical act -/

/-- The checker reads only the fields that the canonical act keeps. -/
theorem advance_normAct (s : Setup) (e : Episode) (a : Act) :
    advance s e (normAct a) = advance s e a := by
  rcases a with ⟨t, actor, q, top, p, v, time⟩
  cases t <;> rfl

theorem advanceQuestion_normAct (s : Setup) (r : Question) (a : Act) :
    advanceQuestion s r (normAct a) = advanceQuestion s r a := by
  rcases a with ⟨t, actor, q, top, p, v, time⟩
  cases t <;> first
    | rfl
    | simp [advanceQuestion, normAct, aboutQuestion, Setup.attributed, Tag.role, isAttempt,
        step, Tag.valued]

theorem advanceQuestion_id (s : Setup) (r : Question) (a : Act) :
    (advanceQuestion s r a).id = r.id :=
  rfl

/-! ## The calls on the words of values -/

theorem update_values (s : Setup) (ok : setupOk s = true) (e : Episode) (a : Act) :
    update s (encodeEpisode e) (encodeAct (normAct a)) = (encodeEpisode (advance s e a), 0) := by
  simp only [update, ok, episodeOk_encode, actOk_encode, ite_true, decodeEpisode_encode,
    decodeAct_encode, advance_normAct]

theorem track_values (s : Setup) (ok : setupOk s = true) (r : Question) (n : r.id ≠ 0) (a : Act) :
    track s (encodeQuestion r) (encodeAct (normAct a)) =
      (encodeQuestion (advanceQuestion s r a), 0) := by
  simp only [track, ok, questionOk_encode r n, actOk_encode, ite_true, decodeQuestion_encode,
    decodeAct_encode, advanceQuestion_normAct]

theorem assess_values (e : Episode) (f : Finding) :
    assess (encodeEpisode e) (findingWord f) = (gradeWord (grade f e), 0) := by
  simp only [assess, episodeOk_encode, findingOk_word, ite_true, decodeEpisode_encode,
    findingOf_word]

theorem questionStanding_values (r : Question) (n : r.id ≠ 0) :
    questionStanding (encodeQuestion r) = (gradeWord r.standing, 0) := by
  simp only [questionStanding, questionOk_encode r n, ite_true, decodeQuestion_encode]

theorem questionProgress_values (r : Question) (n : r.id ≠ 0) :
    questionProgress (encodeQuestion r) = (gradeWord r.progress, 0) := by
  simp only [questionProgress, questionOk_encode r n, ite_true, decodeQuestion_encode]

theorem combine_values (g k : Grade) :
    combine (gradeWord g) (gradeWord k) = (gradeWord (g.worse k), 0) := by
  simp only [combine, gradeOk_word, Bool.and_self, ite_true, gradeOf_word]

theorem answerAssumption_values (e : Episode) (g : Grade) :
    answerAssumption (encodeEpisode e) (gradeWord g) = (gradeWord (assumptionGrade e g), 0) := by
  simp only [answerAssumption, episodeOk_encode, gradeOk_word, ite_true, decodeEpisode_encode,
    gradeOf_word]

theorem answerRelief_values (e : Episode) (g : Grade) :
    answerRelief (encodeEpisode e) (gradeWord g) = (gradeWord (reliefGrade e g), 0) := by
  simp only [answerRelief, episodeOk_encode, gradeOk_word, ite_true, decodeEpisode_encode,
    gradeOf_word]

theorem attempt_values (e : Episode) :
    attempt (encodeEpisode e) = (bit e.after.attempted, 0) := by
  simp only [attempt, episodeOk_encode, ite_true, decodeEpisode_encode]

/-! ## The host procedure on words -/

/-- The host's episode words after a history, newest first: `update` with the words of each
canonical act, oldest first, from the words of the blank record. -/
def runWords (s : Setup) : List Act → EpisodeWords
  | [] => encodeEpisode Episode.blank
  | a :: h => (update s (runWords s h) (encodeAct (normAct a))).1

/-- The host's words of the question `q` after a history: `track` with the words of each
canonical act, oldest first, from the words of the blank record of `q`. -/
def questionWords (s : Setup) (q : UInt64) : List Act → QuestionWords
  | [] => encodeQuestion (Question.blank q)
  | a :: h => (track s (questionWords s q h) (encodeAct (normAct a))).1

/-- The host's fold of `combine` over grade words, starting from 0. -/
def combineAll (gs : List UInt64) : UInt64 := gs.foldr (fun g acc => (combine g acc).1) 0

theorem runWords_spec (s : Setup) (ok : setupOk s = true) :
    ∀ h : List Act, runWords s h = encodeEpisode (Episode.of s h)
  | [] => by rw [runWords, ← run_eq]; rfl
  | a :: h => by
    rw [runWords, runWords_spec s ok h, ← run_eq, update_values s ok, ← run_eq]
    rfl

theorem questionWords_spec (s : Setup) (ok : setupOk s = true) (q : UInt64) (n : q ≠ 0) :
    ∀ h : List Act, questionWords s q h = encodeQuestion (Question.of s q h)
  | [] => by rw [questionWords, ← Question.run_eq]; rfl
  | a :: h => by
    have n' : (Question.of s q h).id ≠ 0 := n
    rw [questionWords, questionWords_spec s ok q n h, track_values s ok _ n', advanceQuestion_of]

theorem combineAll_words (gs : List Grade) :
    combineAll (gs.map gradeWord) = gradeWord (gs.foldr Grade.worse .met) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [combineAll, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, combine_values]

/-- The host's fold of `combine` over the `questionStanding` replies of the roster is the word
of the roster's grade for assumption. -/
theorem roster_words (s : Setup) (ok : setupOk s = true) (roster : List UInt64)
    (pos : ∀ q ∈ roster, q ≠ 0) (h : List Act) :
    combineAll (roster.map fun q => (questionStanding (questionWords s q h)).1) =
      gradeWord (questionsGrade s roster h) := by
  have e : (roster.map fun q => (questionStanding (questionWords s q h)).1) =
      (roster.map fun q => (Question.run s q h).standing).map gradeWord := by
    rw [List.map_map]
    apply List.map_congr_left
    intro q mem
    have n := pos q mem
    rw [questionWords_spec s ok q n, questionStanding_values _ n]
    simp only [Function.comp, Question.run_eq]
  rw [e, combineAll_words, questionsGrade, List.foldr_map]

end Demos.ATC.Relief
