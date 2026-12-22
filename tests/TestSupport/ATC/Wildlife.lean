module

public import Demos.ATC.WildlifeCases

@[expose] public section

/-! Cases of the exports of `atcWildlife.wasm`.  A reference host writes each row's words with its
own tables and shifts, decodes raw words with its own decoders and checks of the specification's
canonical rows, and takes every expected result from the specification: `Facts.required` and its
alternatives, `Occurrence.actionFinding`, `assessmentFinding`, `contentFindings`,
`submissionFinding`, and `summary`, the findings of `Plan`, `Review.finding` and `Chain.step`,
`EventReview.finding`, and `Tally.add`, packed with its own layout.  The module calls the
program's functions only to compare their results with the expected ones before it prints each
line.  The cases cover occurrences with each trigger and with missing and contradictory facts,
every action and record state around its deadline, plan rows under every decision and order of
submission, approval, and implementation, review periods from several chain states, event
reviews, compositions with increasing and repeated keys, words above bit 31, malformed words of
every call, and the rows of the example episodes of `Demos/ATC/WildlifeCases.lean` through the host
procedure, whose kinds it compares with the intended ones. -/

namespace TestSupport.ATC.Wildlife

open Demos.ATC.Wildlife

def evidences : List Evidence := [.unknown, .yes, .no, .inconsistent]

def evidenceWord (e : Evidence) : UInt64 :=
  match e with | .unknown => 0 | .yes => 1 | .no => 2 | .inconsistent => 3

def actWords (a : Act) : UInt64 × UInt64 :=
  match a with
  | .unknown => (0, 0)
  | .outstanding => (1, 0)
  | .done t => (2, t)
  | .inconsistent => (3, 0)

def findingCode (f : Finding) : UInt64 :=
  match f with
  | .notApplicable => 0 | .met => 1 | .pending => 2 | .awaiting => 3 | .failed => 4
  | .unknown => 5 | .inconsistent => 6

def summaryWord (s : Summary) : UInt64 :=
  (if s.failed then 1 else 0) ||| (if s.pending then 2 else 0) ||| (if s.awaiting then 4 else 0) |||
    (if s.unknown then 8 else 0) ||| (if s.inconsistent then 16 else 0)

def summaryOf? (w : UInt64) : Option Summary :=
  if w < 32 then
    some ⟨w &&& 1 != 0, w &&& 2 != 0, w &&& 4 != 0, w &&& 8 != 0, w &&& 16 != 0⟩
  else none

/-- Evidence `k` at bits `2k` and `2k + 1`. -/
def packWord (es : List Evidence) : UInt64 :=
  ((es.zip (List.range es.length)).map fun (e, k) => evidenceWord e <<< (2 * k).toUInt64).foldl
    (· ||| ·) 0

def unpackWord (w : UInt64) (n : Nat) : Option (List Evidence) :=
  if w >>> (2 * n).toUInt64 == 0 then
    (List.range n).mapM fun k => evidences.find? (evidenceWord · == (w >>> (2 * k).toUInt64) &&& 3)
  else none

/-- Finding `k` at bits `3k` to `3k + 2`. -/
def findingsWord (fs : List Finding) : UInt64 :=
  ((fs.zip (List.range fs.length)).map fun (f, k) => findingCode f <<< (3 * k).toUInt64).foldl
    (· ||| ·) 0

def evidenceOf? (w : UInt64) : Option Evidence := evidences.find? (evidenceWord · == w)

def actOf? (s t now : UInt64) : Option Act :=
  if s == 0 && t == 0 then some .unknown
  else if s == 1 && t == 0 then some .outstanding
  else if s == 2 && t ≤ now then some (.done t)
  else if s == 3 && t == 0 then some .inconsistent
  else none

def top : UInt64 := 18446744073709551615

def wide : UInt64 := 0x100000000

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def emit (name kind : String) (ws outs : List UInt64) : IO Unit :=
  IO.println s!"atcWildlife|{name}|{kind}|{args ws}|{" ".intercalate (outs.map toString)}|0|0"

def check (label : String) (ws got want : List UInt64) : IO Unit := do
  let arity := match label with
    | "occurrence" => 15 | "plan" => 20 | "periodic" => 11 | "event" => 10 | _ => 5
  unless ws.length == arity do
    throw <| IO.userError s!"{label} {ws}: {ws.length} words, not {arity}"
  unless got == want do
    throw <| IO.userError s!"{label} {ws}: expected {want}, got {got}"

def okAct (a : Act) (now : UInt64) : Bool :=
  match a with | .done t => t ≤ now | _ => true

/-! Occurrences. -/

def factsList (f : Facts) : List Evidence :=
  [f.hazard, f.near, f.airCarrier, f.multiple, f.damage, f.major, f.ingestion, f.capable, f.access]

def factsOfList (es : List Evidence) : Facts :=
  let e (k : Nat) : Evidence := es.getD k .unknown
  ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8⟩

def contentsList (c : Contents) : List Evidence :=
  [c.analysis, c.species, c.numbers, c.locations, c.movements, c.daily, c.seasonal,
    c.attractants, c.hazards, c.measures]

def contentsOfList (es : List Evidence) : Contents :=
  let e (k : Nat) : Evidence := es.getD k .unknown
  ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9⟩

def occurrenceWords (o : Occurrence) : List UInt64 :=
  let a := o.assessment
  [o.key, packWord (factsList o.facts), o.action.deadline, (actWords o.action.act).1,
    (actWords o.action.act).2, evidenceWord o.consistent, a.cites,
    packWord ([a.authorized, a.biologist, a.supervised] ++ contentsList a.contents),
    a.due.deadline, (actWords a.due.act).1, (actWords a.due.act).2, a.submission.deadline,
    (actWords a.submission.act).1, (actWords a.submission.act).2]

def occurrenceExpected (o : Occurrence) (now : UInt64) : List UInt64 :=
  let f := o.facts
  [packWord [f.required, f.strikes, f.damaged, f.ingested, f.observed, f.event],
    findingCode (o.actionFinding now), findingCode (o.assessmentFinding now),
    findingsWord o.contentFindings, findingCode (o.submissionFinding now),
    summaryWord (o.actionSummary now), summaryWord (o.assessmentSummary now)]

def occurrenceDecode (ws : List UInt64) : Option (Occurrence × UInt64) := do
  match ws with
  | [key, facts, d, s, t, c, cites, q, ad, xs, xt, sd, ss, st, now] =>
    let fs ← unpackWord facts 9
    let qs ← unpackWord q 13
    let action ← actOf? s t now
    let consistent ← evidenceOf? c
    let done ← actOf? xs xt now
    let sub ← actOf? ss st now
    let o : Occurrence := ⟨key, 0, factsOfList fs, ⟨d, action⟩, consistent,
      ⟨cites, qs.getD 0 .unknown, qs.getD 1 .unknown, qs.getD 2 .unknown,
        contentsOfList (qs.drop 3), ⟨ad, done⟩, ⟨sd, sub⟩⟩⟩
    some (o, now)
  | _ => none

def occurrenceCall (ws : List UInt64) : List UInt64 :=
  match ws with
  | [key, facts, d, s, t, c, cites, q, ad, xs, xt, sd, ss, st, now] =>
    let r := occurrence key facts d s t c cites q ad xs xt sd ss st now
    [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2]
  | _ => [0, 7, 7, 0, 7, 32, 32]

def occurrenceWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match occurrenceDecode ws with
    | some (o, now) => occurrenceExpected o now
    | none => [0, 7, 7, 0, 7, 32, 32]
  check "occurrence" ws (occurrenceCall ws) want
  emit "occurrence" "list:i64,i64,i64,i64,i64,i64,i64" ws want

def occurrenceRow (o : Occurrence) (now : UInt64) : IO Unit := do
  unless (okAct o.action.act now && okAct o.assessment.due.act now &&
      okAct o.assessment.submission.act now) do
    throw <| IO.userError s!"{repr o} is not canonical at {now}"
  unless occurrenceDecode (occurrenceWords o ++ [now]) == some ({ o with time := 0 }, now) do
    throw <| IO.userError s!"{repr o} does not decode"
  occurrenceWordsCheck (occurrenceWords o ++ [now])

def full : Contents := contentsOfList (List.replicate 10 .yes)

/-- Facts: the observation of episode A, the ingestion of episode B, multiple strikes, damage with
and without the major repair, damage whose repair is unknown, a contradictory ingestion, a
detected hazard with no event, an event away from the airport, and missing facts. -/
def factCases : List Facts :=
  [⟨.yes, .yes, .no, .no, .no, .no, .no, .yes, .yes⟩,
    ⟨.yes, .yes, .yes, .no, .no, .no, .yes, .unknown, .unknown⟩,
    ⟨.no, .yes, .yes, .yes, .no, .no, .no, .no, .no⟩,
    ⟨.yes, .yes, .yes, .no, .yes, .yes, .no, .no, .no⟩,
    ⟨.no, .yes, .yes, .no, .yes, .no, .no, .no, .no⟩,
    ⟨.no, .yes, .yes, .no, .yes, .unknown, .no, .no, .no⟩,
    ⟨.inconsistent, .yes, .yes, .no, .no, .no, .inconsistent, .no, .no⟩,
    ⟨.yes, .yes, .no, .no, .no, .no, .no, .no, .no⟩,
    ⟨.yes, .no, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩,
    ⟨.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown,
      .unknown⟩]

/-- Assessment records around a deadline of day 100: complete and in time, late, by an
unqualified conductor, by a supervised person, with an omitted or uncertain content, citing
another key, outstanding, unknown, and contradictory. -/
def assessmentCases (key : UInt64) : List (UInt64 × Evidence × Evidence × Evidence × Contents ×
    Act) :=
  [(key, .yes, .yes, .no, full, .done 80), (key, .yes, .yes, .no, full, .done 101),
    (key, .yes, .no, .no, full, .done 80), (key, .yes, .no, .yes, full, .done 80),
    (key, .yes, .yes, .no, { full with seasonal := .no }, .done 80),
    (key, .yes, .yes, .no, { full with species := .unknown }, .done 80),
    (key, .inconsistent, .yes, .no, full, .done 80), (key + 1, .yes, .yes, .no, full, .done 80),
    (0, .unknown, .unknown, .unknown, full, .outstanding),
    (0, .unknown, .unknown, .unknown, full, .unknown),
    (0, .unknown, .unknown, .unknown, full, .inconsistent)]

/-- Every fact case with every action of (a) and a complete assessment, and every assessment
record with every submission under four fact cases: a required, unknown, contradictory, and
excluded assessment. -/
def occurrences : IO Unit := do
  for f in factCases do
    for (act, c) in [(Act.done 10, Evidence.yes), (.done 10, .no), (.done 10, .unknown),
        (.done 11, .yes), (.outstanding, .unknown), (.unknown, .unknown)] do
      for now in [10, 150] do
        let o : Occurrence := ⟨7, 0, f, ⟨10, act⟩, c,
          ⟨7, .yes, .yes, .no, full, ⟨100, .done 10⟩, ⟨120, .done 10⟩⟩⟩
        if okAct act now then occurrenceRow o now
  for f in [factCases.getD 0 (factsOfList []), factCases.getD 5 (factsOfList []),
      factCases.getD 6 (factsOfList []), factCases.getD 4 (factsOfList [])] do
    for (cites, au, bi, su, cs, done) in assessmentCases 7 do
      for sub in [Act.done 90, .done 121, .done 70, .outstanding, .unknown] do
        for now in [100, 150] do
          let o : Occurrence := ⟨7, 0, f, ⟨10, .done 10⟩, .yes,
            ⟨cites, au, bi, su, cs, ⟨100, done⟩, ⟨120, sub⟩⟩⟩
          if okAct done now && okAct sub now then occurrenceRow o now
  let big : Occurrence := ⟨wide + 1, 0, ⟨.yes, .yes, .yes, .no, .no, .no, .yes, .no, .no⟩,
    ⟨5, .done (wide + 3)⟩, .yes,
    ⟨wide + 1, .yes, .yes, .no, full, ⟨wide + 5, .done (wide + 4)⟩,
      ⟨wide + 9, .done (wide + 6)⟩⟩⟩
  occurrenceRow big (wide + 10)
  occurrenceRow { big with key := 1 } (wide + 10)
  for ws in [[1, 262144, 10, 2, 10, 1, 1, 0, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 2, 200, 1, 1, 0, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 1, 5, 1, 1, 0, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 4, 0, 1, 1, 0, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 2, 10, 4, 1, 0, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 2, 10, 1, 1, 67108864, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 2, 10, 1, 1, 0, 100, 3, 80, 120, 2, 90, 150],
      [1, 0, 10, 2, 10, 1, 1, 0, 100, 2, 80, 120, 0, 90, 150],
      [1, top, 10, 2, 10, 1, 1, top, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 2, wide + 10, 1, 1, 0, 100, 2, 80, 120, 2, 90, 150],
      [1, 0, 10, 2, 10, 1, 1, 0, 100, 2, 151, 120, 2, 90, 150],
      [1, 0, 10, 2, 10, 1, 1, 0, 100, 2, 80, 120, 2, 151, 150],
      [1, 0, 10, 2, 10, 1, 1, 0, 100, 1, 80, 120, 2, 90, 150]] do
    occurrenceWordsCheck ws

/-! Plans. -/

def planList (c : PlanContents) : List Evidence :=
  [c.basis, c.mitigation, c.responsibility, c.priorities, c.targets, c.population, c.habitat,
    c.landUse, c.permits, c.copies, c.resources, c.personnel, c.inspection, c.controls,
    c.communication, c.periodic, c.events, c.effectiveness, c.reevaluation, c.training,
    c.trainer]

def planOfList (es : List Evidence) : PlanContents :=
  let e (k : Nat) : Evidence := es.getD k .unknown
  ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16,
    e 17, e 18, e 19, e 20⟩

def decisionWords (d : Decision) : UInt64 × UInt64 :=
  match d with
  | .unknown => (0, 0)
  | .awaiting => (1, 0)
  | .needed t => (2, t)
  | .notNeeded t => (3, t)
  | .inconsistent => (4, 0)

def decisionOf? (s t now : UInt64) : Option Decision :=
  if s == 0 && t == 0 then some .unknown
  else if s == 1 && t == 0 then some .awaiting
  else if s == 2 && t ≤ now then some (.needed t)
  else if s == 3 && t ≤ now then some (.notNeeded t)
  else if s == 4 && t == 0 then some .inconsistent
  else none

def planWords (p : Plan) : List UInt64 :=
  [p.key, (decisionWords p.decision).1, (decisionWords p.decision).2, p.decisionCites,
    (actWords p.assessed).1, (actWords p.assessed).2, p.cites,
    packWord (planList p.contents), p.submission.deadline, (actWords p.submission.act).1,
    (actWords p.submission.act).2, (actWords p.approval).1, (actWords p.approval).2,
    p.implementation.deadline, (actWords p.implementation.act).1,
    (actWords p.implementation.act).2, p.manual.deadline, (actWords p.manual.act).1,
    (actWords p.manual.act).2]

def determinationCode (d : Decision) : UInt64 := (decisionWords d).1

def planExpected (p : Plan) (now : UInt64) : List UInt64 :=
  [determinationCode p.determination, findingCode (p.submissionFinding now),
    findingCode p.approvalFinding, findingCode (p.implementationFinding now),
    findingCode (p.manualFinding now), findingsWord p.contentFindings,
    summaryWord (p.summary now)]

def planDecode (ws : List UInt64) : Option (Plan × UInt64) := do
  match ws with
  | [key, ds, dt, dc, bs, bt, cites, c, sd, ss, st, xs, xt, id, is, it, md, ms, mt, now] =>
    let decision ← decisionOf? ds dt now
    let assessed ← actOf? bs bt now
    let cs ← unpackWord c 21
    let sub ← actOf? ss st now
    let ap ← actOf? xs xt now
    let imp ← actOf? is it now
    let man ← actOf? ms mt now
    some (⟨key, decision, dc, assessed, cites, planOfList cs, ⟨sd, sub⟩, ap, ⟨id, imp⟩,
      ⟨md, man⟩⟩, now)
  | _ => none

def planCall (ws : List UInt64) : List UInt64 :=
  match ws with
  | [key, ds, dt, dc, bs, bt, cites, c, sd, ss, st, xs, xt, id, is, it, md, ms, mt, now] =>
    let r := plan key ds dt dc bs bt cites c sd ss st xs xt id is it md ms mt now
    [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2]
  | _ => [7, 7, 7, 7, 7, 0, 32]

def planWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match planDecode ws with
    | some (p, now) => planExpected p now
    | none => [7, 7, 7, 7, 7, 0, 32]
  check "plan" ws (planCall ws) want
  emit "plan" "list:i64,i64,i64,i64,i64,i64,i64" ws want

def planRow (p : Plan) (now : UInt64) : IO Unit := do
  unless planDecode (planWords p ++ [now]) == some (p, now) do
    throw <| IO.userError s!"{repr p} does not decode at {now}"
  planWordsCheck (planWords p ++ [now])

def fullPlan : PlanContents := planOfList (List.replicate 21 .yes)

/-- Every decision with every submission of the assessment and two plan records, and under a
decision that a plan is needed every order of submission, approval, implementation, and
inclusion, with complete, incomplete, uncertain, and unbound plan records. -/
def plans : IO Unit := do
  for (decision, dc) in [(Decision.awaiting, 0), (.needed 300, 5), (.needed 300, 6),
      (.notNeeded 300, 5), (.notNeeded 300, 6), (.unknown, 0), (.inconsistent, 0)] do
    for assessed in [Act.done 270, .done 310, .outstanding, .unknown, .inconsistent] do
      for cs in [fullPlan, { fullPlan with trainer := .no }] do
        for now in [355, 500] do
          planRow ⟨5, decision, dc, assessed, 5, cs, ⟨360, .done 320⟩, .done 340,
            ⟨400, .done 350⟩, ⟨400, .done 355⟩⟩ now
  let contents := [((5 : UInt64), fullPlan), (5, { fullPlan with periodic := .no }),
    (5, { fullPlan with permits := .unknown }), (5, { fullPlan with basis := .inconsistent }),
    (6, fullPlan)]
  for (cites, cs) in contents do
    for sub in [Act.done 320, .done 290, .done 370, .outstanding, .unknown] do
      for now in [355, 500] do
        if okAct sub now then
          planRow ⟨5, .needed 300, 5, .done 270, cites, cs, ⟨360, sub⟩, .done 340,
            ⟨400, .done 350⟩, ⟨400, .outstanding⟩⟩ now
  for sub in [Act.done 320, .done 345, .outstanding, .unknown, .inconsistent] do
    for ap in [Act.done 340, .done 310, .outstanding, .unknown, .inconsistent] do
      for imp in [Act.done 350, .done 340, .done 335, .done 315, .done 410, .outstanding,
          .unknown, .inconsistent] do
        for now in [355, 500] do
          let p : Plan := ⟨5, .needed 300, 5, .done 270, 5, fullPlan, ⟨360, sub⟩, ap,
            ⟨400, imp⟩, ⟨400, .outstanding⟩⟩
          if okAct sub now && okAct ap now && okAct imp now then planRow p now
  for ap in [Act.done 340, .outstanding, .unknown] do
    for man in [Act.done 355, .done 340, .done 338, .done 410, .outstanding] do
      for now in [355, 500] do
        let p : Plan := ⟨5, .needed 300, 5, .done 270, 5, fullPlan, ⟨360, .done 320⟩, ap,
          ⟨400, .done 350⟩, ⟨400, man⟩⟩
        if okAct man now then planRow p now
  let big : Plan := ⟨wide, .needed (wide + 1), wide, .done wide, wide, fullPlan,
    ⟨wide + 3, .done (wide + 2)⟩, .done (wide + 4), ⟨5, .done (wide + 5)⟩,
    ⟨wide + 9, .done (wide + 6)⟩⟩
  planRow big (wide + 10)
  planRow { big with implementation := ⟨wide + 9, .done (wide + 4)⟩ } (wide + 10)
  planRow { big with assessed := .done (wide + 2) } (wide + 10)
  for ws in [[2, 5, 0, 2, 2, 270, 2, 0, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500],
      [2, 1, 7, 2, 2, 270, 2, 0, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 600, 2, 2, 270, 2, 0, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 270, 2, 4398046511104, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355,
        500],
      [2, 2, 300, 2, 2, 600, 2, 0, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 1, 270, 2, 0, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 270, 2, 0, 360, 1, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 270, 2, 0, 360, 2, 320, 2, 340, 400, 2, 350, 400, 4, 0, 500],
      [2, 2, 300, 2, 2, 270, 2, top, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 270, 2, 0, 360, 2, 320, 4, 0, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 270, 2, 0, 360, 2, 320, 2, 501, 400, 2, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 270, 2, 0, 360, 2, 320, 2, 340, 400, 2, 501, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 270, 2, 0, 360, 2, 320, 2, 340, 400, 3, 350, 400, 2, 355, 500],
      [2, 2, 300, 2, 2, 501, 2, 0, 360, 2, 320, 2, 340, 400, 2, 350, 400, 2, 355, 500]] do
    planWordsCheck ws

/-! Reviews. -/

def chainWords (c : Chain) : List UInt64 :=
  match c.next with
  | .start => [0, 0, summaryWord c.seen]
  | .expect t => [t, 1, summaryWord c.seen]
  | .closed => [0, 2, summaryWord c.seen]

def chainDecode (e k w : UInt64) : Option Chain := do
  let next ← if k == 1 then some (Next.expect e) else if k == 0 && e == 0 then some .start
    else if k == 2 && e == 0 then some .closed else none
  let seen ← summaryOf? w
  some ⟨next, seen⟩

def reviewCanonical (r : Review) (now : UInt64) : Bool :=
  r.start ≤ r.due.deadline &&
    match r.due.act with | .done t => r.start ≤ t && t ≤ now | _ => true

def reviewWords (r : Review) : List UInt64 :=
  [r.cites, packWord [r.effectiveness, r.reevaluation], r.start, r.due.deadline,
    (actWords r.due.act).1, (actWords r.due.act).2]

def reviewDecode (cites c start d s t now : UInt64) : Option Review := do
  let es ← unpackWord c 2
  let act ← actOf? s t now
  let r : Review := ⟨cites, es.getD 0 .unknown, es.getD 1 .unknown, start, ⟨d, act⟩⟩
  if reviewCanonical r now then some r else none

def periodicExpected (r : Review) (key : UInt64) (c : Chain) (now : UInt64) : List UInt64 :=
  chainWords (c.step key r now) ++ [findingCode (r.finding key c now),
    findingsWord (r.coverage key)]

def periodicCall (ws : List UInt64) : List UInt64 :=
  match ws with
  | [e, k, w, key, cites, c, start, d, s, t, now] =>
    let r := periodic e k w key cites c start d s t now
    [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2]
  | _ => [0, 0, 32, 7, 0]

def periodicWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match ws with
    | [e, k, w, key, cites, c, start, d, s, t, now] =>
      match chainDecode e k w, reviewDecode cites c start d s t now with
      | some ch, some r => periodicExpected r key ch now
      | _, _ => [0, 0, 32, 7, 0]
    | _ => [0, 0, 32, 7, 0]
  check "periodic" ws (periodicCall ws) want
  emit "periodic" "list:i64,i64,i64,i64,i64" ws want

/-- A chain of periods of one plan, with the state that each call returns passed to the next. -/
def chain (key : UInt64) (c : Chain) (rs : List Review) (now : UInt64) (final : Summary) :
    IO Unit := do
  let mut c := c
  for r in rs do
    unless reviewCanonical r now do
      throw <| IO.userError s!"{repr r} is not canonical at {now}"
    periodicWordsCheck (chainWords c ++ [key] ++ reviewWords r ++ [now])
    c := c.step key r now
  unless c.seen == final do
    throw <| IO.userError s!"chain {key}: expected {repr final}, got {repr c.seen}"

def summaries : List Summary :=
  [⟨false, false, false, false, false⟩, ⟨true, false, false, false, false⟩,
    ⟨false, true, false, false, false⟩, ⟨false, false, false, true, true⟩]

def periods : IO Unit := do
  for ex in [Next.start, .expect 350, .expect 349, .closed] do
    for seen in summaries.take 2 do
      for cites in [2, 3] do
        for (ef, re) in [(Evidence.yes, Evidence.yes), (.yes, .no), (.inconsistent, .unknown)] do
          for act in [Act.done 700, .done 714, .done 715, .outstanding, .unknown,
              .inconsistent] do
            for now in [714, 800] do
              let r : Review := ⟨cites, ef, re, 350, ⟨714, act⟩⟩
              if reviewCanonical r now then
                periodicWordsCheck (chainWords ⟨ex, seen⟩ ++ [2] ++ reviewWords r ++ [now])
  chain 2 Chain.initial [⟨2, .yes, .yes, 350, ⟨714, .done 700⟩⟩,
    ⟨2, .yes, .yes, 700, ⟨1064, .outstanding⟩⟩] 900 ⟨false, true, false, false, false⟩
  chain 2 Chain.initial [⟨2, .yes, .yes, 350, ⟨714, .done 720⟩⟩,
    ⟨2, .yes, .yes, 720, ⟨1084, .done 1000⟩⟩] 1100 ⟨true, false, false, false, false⟩
  chain 2 Chain.initial [⟨2, .yes, .yes, 350, ⟨714, .done 700⟩⟩,
    ⟨2, .yes, .yes, 701, ⟨1064, .done 900⟩⟩] 1100 ⟨false, false, false, false, true⟩
  chain wide Chain.initial [⟨wide, .yes, .yes, wide, ⟨wide + 5, .done (wide + 3)⟩⟩,
    ⟨wide, .yes, .yes, wide + 3, ⟨wide + 8, .done (wide + 9)⟩⟩] (wide + 10)
    ⟨true, false, false, false, false⟩
  for ws in [[0, 3, 0, 2, 2, 5, 350, 714, 2, 700, 900], [5, 0, 0, 2, 2, 5, 350, 714, 2, 700, 900],
      [5, 2, 0, 2, 2, 5, 350, 714, 2, 700, 900], [0, 2, 0, 2, 2, 5, 350, 714, 2, 700, 900],
      [0, 0, 32, 2, 2, 5, 350, 714, 2, 700, 900], [0, 0, 0, 2, 2, 16, 350, 714, 2, 700, 900],
      [0, 0, 0, 2, 2, 5, 350, 714, 2, 300, 900], [0, 0, 0, 2, 2, 5, 800, 714, 1, 0, 900],
      [0, 0, 0, 2, 2, 5, 350, 714, 2, 901, 900], [wide, 0, 0, 2, 2, 5, 350, 714, 2, 700, 900]] do
    periodicWordsCheck ws

/-! Event reviews. -/

def eventWords (e : EventReview) : List UInt64 :=
  [e.key, packWord (factsList e.facts), evidenceWord e.inForce] ++ reviewWords e.review

def eventExpected (e : EventReview) (now : UInt64) : List UInt64 :=
  [evidenceWord e.applies, findingCode (e.finding now), findingsWord e.coverage,
    summaryWord (e.finding now).summary]

def eventCall (ws : List UInt64) : List UInt64 :=
  match ws with
  | [key, f, i, cites, c, start, d, s, t, now] =>
    let r := event key f i cites c start d s t now
    [r.1, r.2.1, r.2.2.1, r.2.2.2]
  | _ => [7, 7, 0, 32]

def eventWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match ws with
    | [key, f, i, cites, c, start, d, s, t, now] =>
      match unpackWord f 9, evidenceOf? i, reviewDecode cites c start d s t now with
      | some fs, some inForce, some r => eventExpected ⟨key, factsOfList fs, inForce, r⟩ now
      | _, _, _ => [7, 7, 0, 32]
    | _ => [7, 7, 0, 32]
  check "event" ws (eventCall ws) want
  emit "event" "list:i64,i64,i64,i64" ws want

/-- Every fact case with every evidence of a plan in force and two reviews, and under an event
with a plan in force every review record. -/
def eventReviews : IO Unit := do
  for f in factCases do
    for inForce in evidences do
      for act in [Act.done 820, .outstanding] do
        eventWordsCheck (eventWords ⟨3, f, inForce, ⟨3, .yes, .yes, 800, ⟨830, act⟩⟩⟩ ++ [900])
  for f in [factCases.getD 1 (factsOfList []), factCases.getD 2 (factsOfList [])] do
    for cites in [3, 4] do
      for (ef, re) in [(Evidence.yes, Evidence.yes), (.no, .yes), (.yes, .unknown)] do
        for act in [Act.done 820, .done 831, .outstanding, .unknown] do
          for now in [830, 900] do
            let r : Review := ⟨cites, ef, re, 800, ⟨830, act⟩⟩
            if reviewCanonical r now then
              eventWordsCheck (eventWords ⟨3, f, .yes, r⟩ ++ [now])
  eventWordsCheck (eventWords ⟨wide, factCases.getD 2 (factsOfList []), .yes,
    ⟨wide, .yes, .yes, 0, ⟨5, .done (wide + 1)⟩⟩⟩ ++ [wide + 2])
  eventWordsCheck (eventWords ⟨wide, factCases.getD 2 (factsOfList []), .yes,
    ⟨wide, .yes, .yes, wide, ⟨wide + 5, .done (wide + 1)⟩⟩⟩ ++ [wide + 2])
  for ws in [[3, 262144, 1, 3, 5, 800, 830, 2, 820, 900], [3, 0, 4, 3, 5, 800, 830, 2, 820, 900],
      [3, 0, 1, 3, 16, 800, 830, 2, 820, 900], [3, 0, 1, 3, 5, 800, 830, 2, 799, 900],
      [3, 0, 1, 3, 5, 800, 830, 0, 7, 900]] do
    eventWordsCheck ws

/-! Composition. -/

def tallyWords (t : Tally) : List UInt64 :=
  [t.last.getD 0, if t.last.isSome then 1 else 0, summaryWord t.seen]

def combineExpected (t : Tally) (key : UInt64) (s : Summary) : List UInt64 :=
  match t.add key s with
  | some t' => tallyWords t'
  | none => [0, 0, 32]

def combineCall (ws : List UInt64) : List UInt64 :=
  match ws with
  | [l, k, w, key, b] =>
    let r := combine l k w key b
    [r.1, r.2.1, r.2.2]
  | _ => [0, 0, 32]

def combineWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match ws with
    | [l, k, w, key, b] =>
      let last? : Option (Option UInt64) :=
        if k == 1 then some (some l) else if k == 0 && l == 0 then some none else none
      match last?, summaryOf? w, summaryOf? b with
      | some last, some seen, some s => combineExpected ⟨last, seen⟩ key s
      | _, _, _ => [0, 0, 32]
    | _ => [0, 0, 32]
  check "combine" ws (combineCall ws) want
  emit "combine" "list:i64,i64,i64" ws want

/-- A fold of rows from 0, 0, 0 with the state that each call returns passed to the next. -/
def fold (rows : List (UInt64 × Summary)) (final : Option Summary) : IO Unit := do
  let mut ws : List UInt64 := [0, 0, 0]
  for (key, s) in rows do
    let call := ws ++ [key, summaryWord s]
    combineWordsCheck call
    ws := (combineCall call)
  let got := if ws.getD 2 32 == 32 then none else summaryOf? (ws.getD 2 0)
  unless got == final do
    throw <| IO.userError s!"fold {rows.map (·.1)}: expected {repr final}, got {repr got}"

def compositions : IO Unit := do
  for l in [0, 5, top] do
    for k in [0, 1] do
      for seen in summaries do
        for key in [0, 5, 6, top] do
          for s in summaries do
            if k == 1 || l == 0 then
              combineWordsCheck [l, k, summaryWord seen, key, summaryWord s]
  fold [(1, summaries.getD 0 Summary.empty), (2, summaries.getD 2 Summary.empty),
    (3, summaries.getD 1 Summary.empty), (4, Summary.empty)]
    (some ⟨true, true, false, false, false⟩)
  fold [(2, Summary.empty), (2, Summary.empty), (3, Summary.empty)] none
  fold [(3, Summary.empty), (2, Summary.empty)] none
  fold [(wide, summaries.getD 3 Summary.empty), (wide + 1, Summary.empty)]
    (some ⟨false, false, false, true, true⟩)
  for ws in [[0, 2, 0, 1, 0], [5, 0, 0, 6, 0], [0, 0, 32, 1, 0], [0, 0, 0, 1, 32],
      [wide, 0, 0, 1, 0], [0, 3, 0, 1, 0]] do
    combineWordsCheck ws

/-! Episodes. -/

/-- The final summary word of a fold of rows from 0, 0, 0, with each call checked. -/
def foldWord (rows : List (UInt64 × Summary)) : IO UInt64 := do
  let mut ws : List UInt64 := [0, 0, 0]
  for (key, s) in rows do
    let call := ws ++ [key, summaryWord s]
    combineWordsCheck call
    ws := combineCall call
  return ws.getD 2 32

/-- The rows of an episode through the host procedure: every row's call, every chain, and the
five folds, with the links of the specification, compared with the intended kinds. -/
def episode (name : String) (e : Episode) (now : UInt64)
    (intended : Option (UInt64 × UInt64 × UInt64 × UInt64)) : IO Unit := do
  for o in e.occurrences do occurrenceRow o now
  for p in e.plans do planRow p now
  for (key, rs) in e.periodic do chain key Chain.initial rs now (Chain.initial.run key rs now).seen
  for r in e.events do eventWordsCheck (eventWords r ++ [now])
  let a ← foldWord (e.occurrences.map fun o => (o.key, o.actionSummary now))
  let b ← foldWord (e.occurrences.map fun o => (o.key, o.assessmentSummary now))
  let c ← foldWord (e.plans.map fun p => (p.key, p.summary now))
  let d ← foldWord (e.periodic.map fun kr => (kr.1, (Chain.initial.run kr.1 kr.2 now).seen))
  let f ← foldWord (e.events.map fun r => (r.key, (r.finding now).summary))
  let got := if a == 32 || b == 32 || c == 32 || d == 32 || f == 32 then none
    else some (a, b, c ||| summaryWord e.planLinks,
      d ||| (f ||| summaryWord ((e.eventLinks now).or e.chainLinks)))
  unless got == intended do
    throw <| IO.userError s!"episode {name}: expected {intended}, got {got}"

/-- The example episodes with their intended kinds of immediate action, assessment, plan, and
review. -/
def episodes : IO Unit := do
  occurrenceRow Cases.occB 400
  planRow Cases.planB' 500
  episode "A" Cases.episodeA 150 (some (0, 0, 4, 0))
  episode "A bad" Cases.episodeA' 150 (some (0, 1, 4, 0))
  episode "B" Cases.episodeB 900 (some (0, 2, 0, 2))
  episode "B bad" Cases.episodeB' 1100 (some (0, 1, 1, 3))
  episode "no plan row" Cases.noPlanRow 150 (some (0, 0, 8, 0))
  episode "truncated chain" Cases.truncated 2000 (some (0, 1, 0, 8))
  episode "late chain" Cases.lateChain 900 (some (0, 2, 0, 18))
  episode "wrong facts" Cases.wrongFacts 900 (some (0, 2, 0, 18))
  episode "wrong evidence of a plan in force" Cases.wrongInForce 900 (some (0, 2, 0, 18))
  episode "extra plan row" Cases.extraPlan 900 (some (0, 2, 16, 2))
  episode "wrong copy of the submission" Cases.wrongCopy 900 (some (0, 2, 16, 2))
  episode "extra event row and chain" Cases.extraRows 900 (some (0, 2, 0, 19))
  episode "unknown force" Cases.unknownForce 900 (some (0, 2, 8, 10))
  episode "deficient review" Cases.deficientReview 900 (some (0, 2, 0, 1))
  episode "future occurrence" Cases.futureOccurrence 150 (some (0, 0, 4, 16))
  episode "unknown force alone" Cases.unknownForceOnly 500 (some (0, 0, 8, 8))

def cases : IO Unit := do
  occurrences
  plans
  periods
  eventReviews
  compositions
  episodes

end TestSupport.ATC.Wildlife
