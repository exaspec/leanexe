module

public import Demos.ATC.ReliefExport

@[expose] public section

/-! Cases of the relief module.  A reference host keeps the history beside the episode words and
the words of each question of its roster.  For each act it calls `update` and `track` with the
words of the act in canonical form, and compares each reply with the words of the source records
after the act, `Demos.ATC.Relief.run` and `Demos.ATC.Relief.Question.run`, which
`Demos.ATC.Relief.run_eq` and `Demos.ATC.Relief.Question.run_eq` equate with the specification.
The queries call `assess` for every finding, `questionStanding` and `questionProgress` for every
question, `combine` over the standing replies of the roster, `answerAssumption` and
`answerRelief` with the combined grade, and `attempt`, and compare each reply with the source.  Each
scenario states the answers that it intends, which the case compares with the replies.  Malformed
words take their expected results from the word-level rules: the code of the first failing check,
with the record words as received, the grade word 3, or 0. -/

namespace TestSupport.ATC.Relief

open Demos.ATC.Relief Demos.ATC.Relief.Cases

def top : UInt64 := 18446744073709551615

def kinds (n : Nat) : String :=
  if n = 1 then "i64" else "list:" ++ ",".intercalate (List.replicate n "i64")

def line (name : String) (args results : List UInt64) : String :=
  let a := " ".intercalate (args.map fun v => s!"i64:{v}")
  let r := " ".intercalate (results.map toString)
  s!"atcRelief|{name}|{kinds results.length}|{a}|{r}|0|0"

def check {α : Type} [BEq α] [Repr α] (what : String) (expected result : α) : IO Unit := do
  unless result == expected do
    throw <| IO.userError s!"{what}: expected {repr expected}, got {repr result}"

def updateCase (s : Setup) (e : EpisodeWords) (x : ActWords) (expected : EpisodeWords × UInt64) :
    IO Unit := do
  check s!"update {repr x}" expected (update s e x)
  IO.println (line "update" (s.list ++ e.list ++ x.list) (expected.1.list ++ [expected.2]))

def trackCase (s : Setup) (q : QuestionWords) (x : ActWords)
    (expected : QuestionWords × UInt64) : IO Unit := do
  check s!"track {repr x}" expected (track s q x)
  IO.println (line "track" (s.list ++ q.list ++ x.list) (expected.1.list ++ [expected.2]))

def assessCase (e : EpisodeWords) (f : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"assess {f}" expected (assess e f)
  IO.println (line "assess" (e.list ++ [f]) [expected.1, expected.2])

def standingCase (q : QuestionWords) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"questionStanding {repr q}" expected (questionStanding q)
  IO.println (line "questionStanding" q.list [expected.1, expected.2])

def progressCase (q : QuestionWords) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"questionProgress {repr q}" expected (questionProgress q)
  IO.println (line "questionProgress" q.list [expected.1, expected.2])

def combineCase (g k : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"combine {g} {k}" expected (combine g k)
  IO.println (line "combine" [g, k] [expected.1, expected.2])

def assumptionCase (e : EpisodeWords) (g : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"answerAssumption {g}" expected (answerAssumption e g)
  IO.println (line "answerAssumption" (e.list ++ [g]) [expected.1, expected.2])

def reliefCase (e : EpisodeWords) (g : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"answerRelief {g}" expected (answerRelief e g)
  IO.println (line "answerRelief" (e.list ++ [g]) [expected.1, expected.2])

def attemptCase (e : EpisodeWords) (expected : UInt64 × UInt64) : IO Unit := do
  check "attempt" expected (attempt e)
  IO.println (line "attempt" e.list [expected.1, expected.2])

def findings : List Finding :=
  [.location, .checklist, .preview, .briefing, .status, .assessment, .regularBefore, .transfer,
    .verification, .equipment, .advice, .assistance, .corrections, .signing, .asde, .recording,
    .regularAfter]

def grades : List Grade := [.met, .failed, .pending, .unknown, .inconsistent]

/-- The reference host: the setup, the roster, the history (newest first), the episode words,
and the words of each question of the roster in the roster's order. -/
structure Host where
  setup : Setup
  roster : List UInt64
  history : List Act
  episode : EpisodeWords
  questions : List QuestionWords

def start (s : Setup) (roster : List UInt64) : Host :=
  ⟨s, roster, [], encodeEpisode Episode.blank,
    roster.map fun q => encodeQuestion (Question.blank q)⟩

/-- The queries after the host's history, each reply compared with the source; the result is the
pair of answer words. -/
def queries (h : Host) : IO (UInt64 × UInt64) := do
  let e := run h.setup h.history
  check "episode words" (encodeEpisode e) h.episode
  for f in findings do
    assessCase h.episode (findingWord f) (gradeWord (grade f e), 0)
  let mut g : UInt64 := 0
  for (q, w) in (h.roster.zip h.questions).reverse do
    let r := Question.run h.setup q h.history
    check s!"question {q} words" (encodeQuestion r) w
    standingCase w (gradeWord r.standing, 0)
    progressCase w (gradeWord r.progress, 0)
    let out := (gradeWord (r.standing.worse (gradeOf g)), 0)
    combineCase (gradeWord r.standing) g out
    g := out.1
  check "roster grade" (gradeWord (questionsGrade h.setup h.roster h.history)) g
  let a := gradeWord (assumption h.setup h.roster h.history)
  let r := gradeWord (relief h.setup h.roster h.history)
  assumptionCase h.episode g (a, 0)
  reliefCase h.episode g (r, 0)
  attemptCase h.episode (bit e.after.attempted, 0)
  return (a, r)

/-- The calls of one act: `update` and `track` for every question, each reply compared with the
source records after the act. -/
def step (h : Host) (a : Act) : IO Host := do
  let x := encodeAct (normAct a)
  let e' := encodeEpisode (advance h.setup (run h.setup h.history) a)
  updateCase h.setup h.episode x (e', 0)
  let mut qs : List QuestionWords := []
  for (q, w) in h.roster.zip h.questions do
    let r' := encodeQuestion (advanceQuestion h.setup (Question.run h.setup q h.history) a)
    trackCase h.setup w x (r', 0)
    qs := qs ++ [r']
  return { h with history := a :: h.history, episode := e', questions := qs }

/-- A scenario of acts, oldest first, for the setup `s` and the roster `roster`: the calls of
every act, the queries after every act when `every` holds and after the last act otherwise, and
the comparison of the answers with the intended ones, and, where the scenario states them, of the
finding grades and the observation of the attempt with the intended ones. -/
def scenarioWith (s : Setup) (roster : List UInt64) (name : String) (acts : List Act)
    (intended : Grade × Grade) (every : Bool := false) (findings : Option (List Grade) := none)
    (attempted : Option Bool := none) (questions : Option (List (Grade × Grade)) := none) :
    IO Unit := do
  let mut h := start s roster
  let mut answers ← queries h
  for a in acts do
    h ← step h a
    if every then answers ← queries h
  unless every do answers ← queries h
  check s!"{name}: intended answers" (gradeWord intended.1, gradeWord intended.2) answers
  if let some gs := findings then
    check s!"{name}: intended findings" (gs.map gradeWord)
      (TestSupport.ATC.Relief.findings.map fun f => (assess h.episode (findingWord f)).1)
  if let some b := attempted then
    check s!"{name}: intended attempt" (bit b) (attempt h.episode).1
  if let some qs := questions then
    check s!"{name}: intended questions" (qs.map fun g => (gradeWord g.1, gradeWord g.2))
      (h.questions.map fun w => ((questionStanding w).1, (questionProgress w).1))

def scenario (name : String) (acts : List Act) (intended : Grade × Grade)
    (every : Bool := false) (findings : Option (List Grade) := none)
    (attempted : Option Bool := none) (questions : Option (List (Grade × Grade)) := none) :
    IO Unit :=
  scenarioWith crew roster name acts intended every findings attempted questions

/-- The act with every field that its tag does not read filled with other words; the host passes
the canonical act. -/
def noisy (a : Act) : Act :=
  { a with
    actor := if a.tag == .judge then 5 else a.actor
    question := if a.tag == .ask || a.tag == .answer || a.tag == .resolve then a.question else 99
    topic := if a.tag == .brief then a.topic else .weather
    point := if a.tag == .judge then a.point else .recorded
    value := if a.tag.valued then a.value else true
    time := if a.tag == .release || a.tag == .signOn then a.time else 77 }

/-- The acts with the identities 11 and 22 of the scenarios replaced by `o` and `i`. -/
def relabel (o i : UInt64) (a : Act) : Act :=
  { a with actor := if a.actor == 11 then o else if a.actor == 22 then i else a.actor }

def scenarios : IO Unit := do
  scenario "complete relief" full (.met, .met) (every := true) (findings := some met17)
    (attempted := some true)
  scenario "complete relief, noisy acts" (full.map noisy) (.met, .met) (findings := some met17)
  scenarioWith ⟨top, top - 1⟩ roster "identities near the largest word"
    (full.map (relabel top (top - 1))) (.met, .met) (findings := some met17)
  scenarioWith crew [] "empty roster" full (.met, .met)
  scenarioWith crew [1, 2, 3] "roster question never asked" full (.failed, .failed)
  scenarioWith crew [2, 1] "roster in another order" full (.met, .met)
  scenario "ready to assume" (setting ++ preview ++ briefing) (.met, .unknown)
    (attempted := some false)
  scenario "withdrawn assessment" withdrawn (.pending, .unknown)
  scenario "late correction" (withdrawn ++ transfer ++ [incV .assessIncoming true] ++ review)
    (.failed, .failed)
  scenario "approval restored" (withdrawn ++ [incV .assessIncoming true] ++ transfer ++ review)
    (.met, .met)
  scenario "outgoing withdrawal"
    (setting ++ preview ++ briefing ++ [outV .assessOutgoing false] ++ transfer ++ review)
    (.failed, .failed)
  scenario "open question" openQuestion (.pending, .unknown)
  scenario "premature assumption" (openQuestion ++ [inc .assume]) (.failed, .failed)
    (attempted := some true) (questions := some [(.met, .met), (.failed, .pending)])
  scenario "late answer" lateAnswer (.failed, .failed)
    (questions := some [(.met, .met), (.failed, .met)])
  scenario "reask" (setting ++ preview ++ briefing ++ [ask 1]) (.pending, .unknown)
  scenario "answer before ask" (answeredFirst ++ transfer ++ review)
    (.inconsistent, .inconsistent)
    (questions := some [(.met, .met), (.inconsistent, .inconsistent)])
  scenario "act about question 0" (zeroQuestion ++ transfer ++ review)
    (.inconsistent, .inconsistent)
  scenario "act about question 0 after the attempt" (full ++ [ask 0]) (.met, .inconsistent)
  scenario "review question out of order" (full ++ [resolve 7]) (.met, .met)
  scenario "repeated ask"
    (openQuestion ++ [ask 2, answer 2 true, resolve 2] ++ transfer ++ review) (.met, .met)
  scenario "incomplete traffic" (partialTraffic ++ transfer ++ review) (.failed, .failed)
  scenario "vehicle not covered" vehicleOmitted (.failed, .failed)
  scenario "no active vehicle" (vehicleOmittedWith false) (.met, .met)
  scenario "authorized alternate review" (alternate true) (.met, .met)
  scenario "unauthorized alternate review" (alternate false) (.failed, .failed)
  scenario "early ready" (setting ++ [inc .review, inc .observe, incV .correlate true, inc .ready,
    inc .listen, inc .ready] ++ briefing ++ transfer ++ review) (.failed, .failed)
  scenario "reversed release" reversed (.inconsistent, .inconsistent)
    (findings := some [.met, .met, .met, .met, .met, .met, .inconsistent, .met, .met, .met, .met,
      .met, .met, .met, .met, .met, .met])
  scenario "duplicate assumption" (full ++ [inc .assume]) (.met, .inconsistent)
  scenario "duplicate sign-off" (full ++ [out .signOff]) (.met, .inconsistent)
  scenario "wrong actor"
    (setting ++ preview ++ briefing ++ [inc .assume, { release 1405 with actor := 22 }])
    (.met, .inconsistent)
  scenario "assistance needed" (reviewWith [judge .assistance true]) (.met, .failed)
  scenario "assistance given" (reviewWith [judge .assistance true, outV .assist true]) (.met, .met)
  scenario "assistance not judged" (reviewWith []) (.met, .unknown)
  scenario "asde absent" (asdeAfter []) (.met, .pending)
  scenario "asde late" (asdeAfter [incV .asde false]) (.met, .failed)
  scenario "asde timely" (asdeAfter [incV .asde true]) (.met, .met)
  scenario "asde late then timely" (asdeAfter [incV .asde false, incV .asde true]) (.met, .failed)
  scenario "before the briefing" (setting ++ questions ++ preview ++ briefing ++ transfer ++ review)
    (.inconsistent, .inconsistent)
  scenario "incoming signs" wrongSigner (.met, .inconsistent)
  scenario "sign-off before sign-on" signOffFirst (.met, .inconsistent)
  scenario "sign-on at release time" (signedAt 1405) (.met, .met)
  scenario "sign-on at another time" (signedAt 1406) (.met, .failed)
    (findings := some [.met, .met, .met, .met, .met, .met, .met, .met, .met, .met, .met, .met,
      .met, .failed, .met, .met, .met])

/-! ## Malformed words -/

def goodEpisode : EpisodeWords := encodeEpisode (run crew (after full))

def goodQuestion : QuestionWords := encodeQuestion (Question.run crew 1 (after full))

def goodAct : ActWords := encodeAct (normAct (signOn 1405))

def malformed : IO Unit := do
  -- setups with a zero identity or equal identities
  for s in [(⟨0, 22⟩ : Setup), ⟨11, 0⟩, ⟨11, 11⟩, ⟨0, 0⟩] do
    updateCase s goodEpisode goodAct (goodEpisode, 1)
    trackCase s goodQuestion goodAct (goodQuestion, 1)
  -- episode words with a flag, value, or irregularity word out of range
  let badEpisodes : List EpisodeWords :=
    [{ goodEpisode with early := 2 },
      { goodEpisode with late := top },
      { goodEpisode with judgments := { goodEpisode.judgments with atPosition := 4 } },
      { goodEpisode with judgments := { goodEpisode.judgments with recorded := top } },
      { goodEpisode with marks := { goodEpisode.marks with reviewed := 2 } },
      { goodEpisode with marks := { goodEpisode.marks with asdeBriefed := 5 } },
      { goodEpisode with after := { goodEpisode.after with attempted := 2 } },
      { goodEpisode with after := { goodEpisode.after with asdeLate := top } }]
  for e in badEpisodes do
    updateCase crew e goodAct (e, 2)
    assessCase e 0 (3, 2)
    assumptionCase e 0 (3, 2)
    reliefCase e 0 (3, 2)
    attemptCase e (0, 2)
  -- a release time of any word is in range
  let anyTime := { goodEpisode with after := { goodEpisode.after with releaseTime := top } }
  attemptCase anyTime (1, 0)
  -- act words with a word out of range or a field that the tag does not read
  let badActs : List ActWords :=
    [{ goodAct with tag := 28 }, { goodAct with tag := top },
      { encodeAct (brief .weather true) with topic := 6 },
      { encodeAct (judge .recorded true) with point := 13 },
      { encodeAct (judge .recorded true) with value := 2 },
      { encodeAct (judge .recorded true) with actor := 7 },
      { encodeAct (inc .review) with value := 1 },
      { encodeAct (inc .review) with time := 5 },
      { encodeAct (ask 1) with topic := 1 },
      { encodeAct (inc .observe) with question := 1 },
      { encodeAct (release 1405) with point := 1 }]
  for x in badActs do
    updateCase crew goodEpisode x (goodEpisode, 3)
    trackCase crew goodQuestion x (goodQuestion, 3)
  -- question words with the identity 0 or a word out of range
  let badQuestions : List QuestionWords :=
    [{ goodQuestion with id := 0 }, { goodQuestion with stage := 4 },
      { goodQuestion with frozen := top }, { goodQuestion with irregular := 2 },
      { goodQuestion with attempted := 3 }, { goodQuestion with frozenIrregular := top }]
  for q in badQuestions do
    trackCase crew q goodAct (q, 4)
    standingCase q (3, 4)
    progressCase q (3, 4)
  -- finding and grade words out of range
  for f in [17, 100, top] do
    assessCase goodEpisode f (3, 5)
  for g in [5, top] do
    combineCase g 0 (3, 6)
    combineCase 0 g (3, 6)
    assumptionCase goodEpisode g (3, 6)
    reliefCase goodEpisode g (3, 6)
  -- two malformed inputs: the first check in the documented order decides the code
  let badEpisode := { goodEpisode with early := 2 }
  let badAct := { goodAct with tag := 28 }
  let badQuestion := { goodQuestion with id := 0 }
  updateCase ⟨11, 11⟩ badEpisode badAct (badEpisode, 1)
  updateCase crew badEpisode badAct (badEpisode, 2)
  trackCase ⟨0, 22⟩ badQuestion badAct (badQuestion, 1)
  trackCase crew badQuestion badAct (badQuestion, 4)
  assessCase badEpisode 17 (3, 2)
  assumptionCase badEpisode 5 (3, 2)
  reliefCase badEpisode 5 (3, 2)
  combineCase 7 9 (3, 6)
  -- well-formed words that no history produces: the release without the attempt
  let unreachable : EpisodeWords :=
    { goodEpisode with after := { goodEpisode.after with attempted := 0 } }
  let decoded := decodeEpisode unreachable
  updateCase crew unreachable (encodeAct (normAct (inc .assume)))
    (encodeEpisode (advance crew decoded (inc .assume)), 0)
  for f in findings do
    assessCase unreachable (findingWord f) (gradeWord (grade f decoded), 0)
  assumptionCase unreachable 0 (gradeWord (assumptionGrade decoded .met), 0)
  reliefCase unreachable 0 (gradeWord (reliefGrade decoded .met), 0)
  attemptCase unreachable (0, 0)
  -- well-formed question words that no history produces: a frozen stage without the attempt
  let unreachableQ : QuestionWords := { goodQuestion with attempted := 0, stage := 1 }
  let decodedQ := decodeQuestion unreachableQ
  trackCase crew unreachableQ goodAct
    (encodeQuestion (advanceQuestion crew decodedQ (signOn 1405)), 0)
  standingCase unreachableQ (gradeWord decodedQ.standing, 0)
  progressCase unreachableQ (gradeWord decodedQ.progress, 0)
  -- an episode with any word in the identities and times passes
  updateCase ⟨top, 1⟩ goodEpisode (encodeAct (normAct { signOn top with actor := 1 }))
    (encodeEpisode (advance ⟨top, 1⟩ (run crew (after full)) { signOn top with actor := 1 }), 0)

/-- `combine` on every pair of grade words. -/
def combines : IO Unit := do
  for g in grades do
    for k in grades do
      combineCase (gradeWord g) (gradeWord k) (gradeWord (g.worse k), 0)

def cases : IO Unit := do
  scenarios
  combines
  malformed

end TestSupport.ATC.Relief
