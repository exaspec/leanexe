module

public import Demos.ATC.HabitatCases

@[expose] public section

/-! Cases of the exports of `atcHabitat.wasm`.  A reference host decodes raw words with its own
decoders and takes every expected result from the specification of
`Demos/ATC/WildlifeSpec.lean`: the force of a plan row built for the determination and the
implementation (`Plan.force`), `Force.at` and `Evidence.or` for the evidence of a plan in force,
`Evidence.agrees`, the chain's next start from `Chain.run`, and the episode's links and summary
(`Episode.planLinks`, `Episode.eventLinks`, `Episode.chainLinks`, `Episode.summary`), with its own
encodings of evidence, actions, forces, facts, and summaries.  The module calls the program's
functions only to compare their results with the expected ones before it prints each line.

The cases cover every call on every combination of small valid words and on each word out of range,
and the host procedure on the episodes of `Demos/ATC/WildlifeCases.lean` and
`Demos/ATC/HabitatCases.lean` and on variants of episode B: rows dropped, repeated, or added for
other keys, copies of the submission, implementations, review starts, and claims of a plan in
force changed, and evidence made unknown or inconsistent.  For each episode the host prints every
call that it makes and compares its link words and its summary with the specification's, and
episodes with a row recorded after `now` must have no summary. -/

namespace TestSupport.ATC.Habitat

open Demos.ATC.Wildlife

def evidences : List Evidence := [.unknown, .yes, .no, .inconsistent]

def evWord (e : Evidence) : UInt64 :=
  match e with | .unknown => 0 | .yes => 1 | .no => 2 | .inconsistent => 3

def evOf? (w : UInt64) : Option Evidence := evidences.find? (evWord · == w)

def actOf? (s t : UInt64) : Option Act :=
  if s == 0 && t == 0 then some .unknown else if s == 1 && t == 0 then some .outstanding
  else if s == 2 then some (.done t) else if s == 3 && t == 0 then some .inconsistent else none

def actPair (a : Act) : UInt64 × UInt64 :=
  match a with
  | .unknown => (0, 0)
  | .outstanding => (1, 0)
  | .done t => (2, t)
  | .inconsistent => (3, 0)

def forcePair (f : Force) : UInt64 × UInt64 :=
  match f with
  | .unknown => (0, 0)
  | .never => (1, 0)
  | .since i => (2, i)
  | .inconsistent => (3, 0)

def forceOf? (s t : UInt64) : Option Force :=
  if s == 0 && t == 0 then some .unknown else if s == 1 && t == 0 then some .never
  else if s == 2 then some (.since t) else if s == 3 && t == 0 then some .inconsistent else none

def summaryWord (s : Summary) : UInt64 :=
  (if s.failed then 1 else 0) ||| (if s.pending then 2 else 0) ||| (if s.awaiting then 4 else 0) |||
    (if s.unknown then 8 else 0) ||| (if s.inconsistent then 16 else 0)

def factsList (f : Facts) : List Evidence :=
  [f.hazard, f.near, f.airCarrier, f.multiple, f.damage, f.major, f.ingestion, f.capable, f.access]

def factsWord (f : Facts) : UInt64 :=
  ((factsList f).zip (List.range 9)).foldl (fun w (e, k) => w ||| (evWord e <<< (2 * k).toUInt64)) 0

def factsOf? (w : UInt64) : Option Facts :=
  if w < 262144 then
    let e (k : Nat) : Evidence := (evOf? ((w >>> (2 * k).toUInt64) &&& 3)).getD .unknown
    some ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8⟩
  else none

/-- The trigger word of an occurrence, with the specification's evidence of each trigger. -/
def triggerWord (f : Facts) : UInt64 :=
  evWord f.required ||| (evWord f.strikes <<< 2) ||| (evWord f.damaged <<< 4) |||
    (evWord f.ingested <<< 6) ||| (evWord f.observed <<< 8) ||| (evWord f.event <<< 10)

def decisionWord (d : Decision) : UInt64 :=
  match d with
  | .unknown => 0
  | .awaiting => 1
  | .needed _ => 2
  | .notNeeded _ => 3
  | .inconsistent => 4

def decisionOf? (w : UInt64) : Option Decision :=
  if w == 0 then some .unknown else if w == 1 then some .awaiting
  else if w == 2 then some (.needed 0) else if w == 3 then some (.notNeeded 0)
  else if w == 4 then some .inconsistent else none

/-- The known word of a chain's next start. -/
def knownWord (n : Next) : UInt64 := match n with | .start => 0 | .expect _ => 1 | .closed => 2

def top : UInt64 := 18446744073709551615

def wide : UInt64 := 0x100000000

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def kindOf (n : Nat) : String :=
  if n == 1 then "i64" else "list:" ++ ",".intercalate (List.replicate n "i64")

def emit (name : String) (ws outs : List UInt64) : IO Unit :=
  let res := " ".intercalate (outs.map toString)
  IO.println s!"atcHabitat|{name}|{kindOf outs.length}|{args ws}|{res}|0|0"

def check (name : String) (ws got want : List UInt64) : IO (List UInt64) := do
  unless got == want do
    throw <| IO.userError s!"{name} {ws}: expected {want}, got {got}"
  emit name ws want
  return want

/-! The reference policy of each call. -/

/-- A plan row whose determination is the decision `d` and whose implementation is `a`. -/
def planFor (d : Decision) (a : Act) : Plan :=
  { Cases.planB with
    decision := d, decisionCites := 2, assessed := .done 0, implementation := ⟨0, a⟩ }

def forceRef (det is it : UInt64) : List UInt64 :=
  match decisionOf? det, actOf? is it with
  | some d, some a => let p := forcePair (planFor d a).force; [p.1, p.2]
  | _, _ => [4, 0]

def forceAtRef (acc fs ft t : UInt64) : List UInt64 :=
  match evOf? acc, forceOf? fs ft with
  | some e, some f => [evWord ((f.at t).or e)]
  | _, _ => [4]

def seekRef (found a b c key k x y z : UInt64) : List UInt64 :=
  if found == 0 then (if k == key then [1, x, y, z] else [0, 0, 0, 0])
  else if found == 1 then [1, a, b, c] else [2, 0, 0, 0]

def planLinkRef (trig ss st found cs ct : UInt64) : List UInt64 :=
  match evOf? (trig &&& 3), actOf? ss st, actOf? cs ct with
  | some req, some sub, some copy =>
    if trig < 4096 && found ≤ 1 then
      [summaryWord (if req = .no then Summary.empty
        else if found == 0 then Summary.unknownOnly
        else if copy = sub then Summary.empty else Summary.inconsistentOnly)]
    else [32]
  | _, _, _ => [32]

def claimRef (state key k : UInt64) (q : Bool) : List UInt64 :=
  if state == 16 then [if k == key && q then 0 else 16] else if state == 0 then [0] else [32]

def eventLinkRef (found of ot now rf rs ri pl : UInt64) : List UInt64 :=
  match factsOf? of, factsOf? rf, evOf? ri, evOf? pl with
  | some ofs, some rfs, some claim, some plans =>
    if found == 0 then [summaryWord Summary.unknownOnly]
    else if found == 1 then
      [summaryWord (if rfs = ofs ∧ rs = ot ∧ ot ≤ now then claim.agrees plans
        else Summary.inconsistentOnly)]
    else [32]
  | _, _, _, _ => [32]

def chainLinkRef (fs ft found first known : UInt64) : List UInt64 :=
  match forceOf? fs ft with
  | some f =>
    if found ≤ 1 && known ≤ 2 then
      [summaryWord (match f with
        | .since i =>
          if found == 0 || known == 0 then Summary.unknownOnly
          else if first ≠ i then Summary.inconsistentOnly
          else if known == 1 then Summary.unknownOnly else Summary.empty
        | .never => Summary.empty
        | .unknown => Summary.unknownOnly
        | .inconsistent => Summary.inconsistentOnly)]
    else [32]
  | none => [32]

def uniteRef (acc s : UInt64) : List UInt64 := if acc < 32 && s < 32 then [acc ||| s] else [32]

/-! The calls, compared with the reference. -/

open Demos.ATC.Habitat in
def callForce (det is it : UInt64) : IO (List UInt64) :=
  check "force" [det, is, it] [(force det is it).1, (force det is it).2] (forceRef det is it)

open Demos.ATC.Habitat in
def callForceAt (acc fs ft t : UInt64) : IO (List UInt64) :=
  check "forceAt" [acc, fs, ft, t] [forceAt acc fs ft t] (forceAtRef acc fs ft t)

open Demos.ATC.Habitat in
def callSeek (found a b c key k x y z : UInt64) : IO (List UInt64) :=
  let r := seek found a b c key k x y z
  check "seek" [found, a, b, c, key, k, x, y, z] [r.1, r.2.1, r.2.2.1, r.2.2.2]
    (seekRef found a b c key k x y z)

open Demos.ATC.Habitat in
def callPlanLink (trig ss st found cs ct : UInt64) : IO (List UInt64) :=
  check "planLink" [trig, ss, st, found, cs, ct] [planLink trig ss st found cs ct]
    (planLinkRef trig ss st found cs ct)

open Demos.ATC.Habitat in
def callClaimPlan (state pkey okey trig : UInt64) : IO (List UInt64) :=
  check "claimPlan" [state, pkey, okey, trig] [claimPlan state pkey okey trig]
    (if trig < 4096 then claimRef state pkey okey ((evOf? (trig &&& 3)).getD .no != .no)
    else [32])

open Demos.ATC.Habitat in
def callEventLink (found of ot now rf rs ri pl : UInt64) : IO (List UInt64) :=
  check "eventLink" [found, of, ot, now, rf, rs, ri, pl] [eventLink found of ot now rf rs ri pl]
    (eventLinkRef found of ot now rf rs ri pl)

open Demos.ATC.Habitat in
def callClaimEvent (state rkey okey : UInt64) : IO (List UInt64) :=
  check "claimEvent" [state, rkey, okey] [claimEvent state rkey okey]
    (claimRef state rkey okey true)

open Demos.ATC.Habitat in
def callChainLink (fs ft found first known : UInt64) : IO (List UInt64) :=
  check "chainLink" [fs, ft, found, first, known] [chainLink fs ft found first known]
    (chainLinkRef fs ft found first known)

open Demos.ATC.Habitat in
def callClaimChain (state ckey pkey fs : UInt64) : IO (List UInt64) :=
  check "claimChain" [state, ckey, pkey, fs] [claimChain state ckey pkey fs]
    (if fs ≤ 3 then claimRef state ckey pkey (fs != 1) else [32])

open Demos.ATC.Habitat in
def callUnite (acc s : UInt64) : IO (List UInt64) :=
  check "unite" [acc, s] [unite acc s] (uniteRef acc s)

/-! Every call on small words and on words out of range. -/

def sweeps : IO Unit := do
  for det in [0, 1, 2, 3, 4, 5, 7] do
    for (s, t) in [(0, 0), (1, 0), (2, 0), (2, 350), (3, 0), (0, 5), (4, 0), (2, top)] do
      let _ ← callForce det s t
  for acc in [0, 1, 2, 3, 4] do
    for (s, t) in [(0, 0), (1, 0), (2, 340), (2, 350), (2, 360), (3, 0), (1, 7), (5, 0)] do
      let _ ← callForceAt acc s t 350
  for found in [0, 1, 2, 3] do
    for k in [5, 6] do
      let _ ← callSeek found 7 8 9 5 k 1 2 3
  for trig in [0, 1, 2, 3, 1129, 4095, 4096, top] do
    for (ss, st) in [(1, 0), (2, 270), (0, 9)] do
      for (found, cs, ct) in [(0, 0, 0), (1, 2, 270), (1, 2, 271), (1, 1, 0), (2, 0, 0)] do
        let _ ← callPlanLink trig ss st found cs ct
  for state in [0, 16, 8, 32] do
    for okey in [2, 3] do
      for trig in [0, 1, 2, 3, 1129, 4096] do
        let _ ← callClaimPlan state 2 okey trig
      let _ ← callClaimEvent state 2 okey
      for fs in [0, 1, 2, 3, 4] do
        let _ ← callClaimChain state 2 okey fs
  let ofacts := factsWord Cases.strikes
  let obs := factsWord Cases.observation
  for found in [0, 1, 2] do
    for (rf, rs) in [(ofacts, 800), (obs, 800), (ofacts, 801), (262144, 800)] do
      for ri in [0, 1, 2, 3, 4] do
        for pl in [0, 1, 2, 3] do
          for now in [799, 800] do
            let _ ← callEventLink found ofacts 800 now rf rs ri pl
  let _ ← callEventLink 1 top 800 900 ofacts 800 1 1
  let _ ← callEventLink 1 ofacts 800 900 ofacts 800 1 4
  for (fs, ft) in [(0, 0), (1, 0), (2, 350), (3, 0), (1, 5), (4, 0)] do
    for found in [0, 1, 2] do
      for first in [350, 1000] do
        for known in [0, 1, 2, 3] do
          let _ ← callChainLink fs ft found first known
  for acc in [0, 8, 16, 24, 31, 32] do
    for s in [0, 8, 16, 31, 32, wide] do
      let _ ← callUnite acc s

/-! The host procedure on episodes, every call printed. -/

/-- A first-match search through the calls of `seek`. -/
def search (key : UInt64) (rows : List (UInt64 × UInt64 × UInt64 × UInt64)) :
    IO (List UInt64) := do
  let mut s : List UInt64 := [0, 0, 0, 0]
  for (k, x, y, z) in rows do
    s ← callSeek (s.getD 0 0) (s.getD 1 0) (s.getD 2 0) (s.getD 3 0) key k x y z
  return s

def uniteWords (ws : List UInt64) : IO UInt64 := do
  let mut acc : UInt64 := 0
  for w in ws do
    acc := ((← callUnite acc w).headD 32)
  return acc

def forceWords (p : Plan) : IO (List UInt64) :=
  callForce (decisionWord p.determination) (actPair p.implementation.act).1
    (actPair p.implementation.act).2

def plansAtWord (e : Episode) (t : UInt64) : IO UInt64 := do
  let mut acc : UInt64 := 2
  for p in e.plans.reverse do
    let f ← forceWords p
    acc := ((← callForceAt acc (f.getD 0 4) (f.getD 1 0) t).headD 4)
  return acc

def planLinks (e : Episode) : IO UInt64 := do
  let mut ws : List UInt64 := []
  for o in e.occurrences do
    let s ← search o.key (e.plans.map fun p =>
      (p.key, (actPair p.assessed).1, (actPair p.assessed).2, 0))
    let sub := actPair o.assessment.submission.act
    ws := ws ++ [((← callPlanLink (triggerWord o.facts) sub.1 sub.2 (s.getD 0 0) (s.getD 1 0)
      (s.getD 2 0)).headD 32)]
  for p in e.plans do
    let mut st : UInt64 := 16
    for o in e.occurrences do
      st := ((← callClaimPlan st p.key o.key (triggerWord o.facts)).headD 32)
    ws := ws ++ [st]
  uniteWords ws

def eventLinks (e : Episode) (now : UInt64) : IO UInt64 := do
  let mut ws : List UInt64 := []
  for o in e.occurrences do
    let s ← search o.key (e.events.map fun r =>
      (r.key, factsWord r.facts, r.review.start, evWord r.inForce))
    let pl ← plansAtWord e o.time
    ws := ws ++ [((← callEventLink (s.getD 0 0) (factsWord o.facts) o.time now (s.getD 1 0)
      (s.getD 2 0) (s.getD 3 0) pl).headD 32)]
  for r in e.events do
    let mut st : UInt64 := 16
    for o in e.occurrences do
      st := ((← callClaimEvent st r.key o.key).headD 32)
    ws := ws ++ [st]
  uniteWords ws

def chainLinks (e : Episode) (now : UInt64) : IO UInt64 := do
  let mut ws : List UInt64 := []
  for p in e.plans do
    let f ← forceWords p
    let s ← search p.key (e.periodic.map fun kr =>
      (kr.1, (kr.2.head?.map (·.start)).getD 0,
        knownWord (Chain.initial.run kr.1 kr.2 now).next, 0))
    ws := ws ++ [((← callChainLink (f.getD 0 4) (f.getD 1 0) (s.getD 0 0) (s.getD 1 0)
      (s.getD 2 0)).headD 32)]
  for kr in e.periodic do
    let mut st : UInt64 := 16
    for p in e.plans do
      let f ← forceWords p
      st := ((← callClaimChain st kr.1 p.key (f.getD 0 4)).headD 32)
    ws := ws ++ [st]
  uniteWords ws

/-- One episode: the links through the calls, compared with the specification's links, and the
program's host procedure compared with the specification's summary. -/
def episode (name : String) (e : Episode) (now : UInt64) : IO Unit := do
  let pl ← planLinks e
  let el ← eventLinks e now
  let cl ← chainLinks e now
  unless pl == summaryWord e.planLinks do
    throw <| IO.userError s!"episode {name}: plan links {pl}, not {summaryWord e.planLinks}"
  unless el == summaryWord (e.eventLinks now) do
    throw <| IO.userError s!"episode {name}: event links {el}"
  unless cl == summaryWord e.chainLinks do
    throw <| IO.userError s!"episode {name}: chain links {cl}"
  unless Demos.ATC.Habitat.planLinkWord e now == pl &&
      Demos.ATC.Habitat.eventLinkWord e now == el &&
      Demos.ATC.Habitat.chainLinkWord e now == cl do
    throw <| IO.userError s!"episode {name}: the program's host links differ"
  let want := (e.summary now).map fun k =>
    (summaryWord k.action, summaryWord k.assessment, summaryWord k.plan, summaryWord k.review)
  unless Demos.ATC.Habitat.host e now == want do
    throw <| IO.userError s!"episode {name}: host {Demos.ATC.Habitat.host e now}, not {want}"

/-- Variants of episode B. -/
def variants : List (String × Episode) :=
  let b := Cases.episodeB
  [("B", b),
   ("no plan rows", { b with plans := [] }),
   ("plan C only", { b with plans := [Cases.planC] }),
   ("plans reversed", { b with plans := [Cases.planC, Cases.planB] }),
   ("plan B twice", { b with plans := [Cases.planB, Cases.planB, Cases.planC] }),
   ("assessed unknown",
     { b with plans := [{ Cases.planB with assessed := .unknown }, Cases.planC] }),
   ("assessed inconsistent",
     { b with plans := [{ Cases.planB with assessed := .inconsistent }, Cases.planC] }),
   ("decision unknown",
     { b with plans := [{ Cases.planB with decision := .unknown }, Cases.planC] }),
   ("decision inconsistent",
     { b with plans := [{ Cases.planB with decision := .inconsistent }, Cases.planC] }),
   ("decision cites 9", { b with plans := [{ Cases.planB with decisionCites := 9 }, Cases.planC] }),
   ("not needed",
     { b with plans := [{ Cases.planB with decision := .notNeeded 300 }, Cases.planC] }),
   ("implementation outstanding",
     { b with plans := [{ Cases.planB with implementation := ⟨400, .outstanding⟩ }, Cases.planC] }),
   ("implementation inconsistent",
     { b with
       plans := [{ Cases.planB with implementation := ⟨400, .inconsistent⟩ }, Cases.planC] }),
   ("implemented on day 800",
     { b with plans := [{ Cases.planB with implementation := ⟨900, .done 800⟩ }, Cases.planC] }),
   ("implemented on day 801",
     { b with plans := [{ Cases.planB with implementation := ⟨900, .done 801⟩ }, Cases.planC] }),
   ("no chains", { b with periodic := [] }),
   ("empty chain", { b with periodic := [(2, [])] }),
   ("chain for key 3", { b with periodic := [(2, Cases.periodsB), (3, Cases.periodsB)] }),
   ("chain twice", { b with periodic := [(2, Cases.periodsB), (2, Cases.periodsB)] }),
   ("chain from day 351",
     { b with periodic := [(2, [⟨2, .yes, .yes, 351, ⟨714, .done 700⟩⟩])] }),
   ("chain ends counted", { b with periodic := [(2, Cases.periodsB.take 1)] }),
   ("no event rows", { b with events := [] }),
   ("event rows reversed", { b with events := [Cases.eventC, Cases.eventB] }),
   ("event C twice", { b with events := [Cases.eventB, Cases.eventC, Cases.eventC] }),
   ("event C unknown claim",
     { b with events := [Cases.eventB, { Cases.eventC with inForce := .unknown }] }),
   ("event C inconsistent claim",
     { b with events := [Cases.eventB, { Cases.eventC with inForce := .inconsistent }] }),
   ("event C start 799",
     { b with events := [Cases.eventB,
       { Cases.eventC with review := { Cases.eventC.review with start := 799 } }] }),
   ("event row for key 9",
     { b with events := b.events ++ [⟨9, Cases.observation, .no, Cases.noReview 0⟩] }),
   ("occurrence C missing", { b with occurrences := [Cases.occB] }),
   ("occurrences reversed", { b with occurrences := [Cases.occC, Cases.occB] }),
   ("occurrence C on day 340",
     { b with
       occurrences := [Cases.occB, { Cases.occC with time := 340 }]
       events := [Cases.eventB,
         { Cases.eventC with review := { Cases.eventC.review with start := 340 } }] }),
   ("occurrence C on day 950",
     { b with occurrences := [Cases.occB, { Cases.occC with time := 950 }] }),
   ("occurrence C observed",
     { b with occurrences := [Cases.occB, { Cases.occC with facts := Cases.observation }] })]

def episodes : IO Unit := do
  for (name, e) in variants do
    episode name e 900
  episode "A" Cases.episodeA 150
  episode "A bad" Cases.episodeA' 150
  episode "B bad" Cases.episodeB' 1100
  episode "repeated" Cases.repeated 900
  episode "no plan row" Cases.noPlanRow 150
  episode "truncated" Cases.truncated 2000
  episode "late chain" Cases.lateChain 900
  episode "wrong facts" Cases.wrongFacts 900
  episode "wrong in force" Cases.wrongInForce 900
  episode "extra plan" Cases.extraPlan 900
  episode "wrong copy" Cases.wrongCopy 900
  episode "extra rows" Cases.extraRows 900
  episode "unknown force" Cases.unknownForce 900
  episode "unknown force only" Cases.unknownForceOnly 500
  episode "deficient review" Cases.deficientReview 900
  episode "future occurrence" Cases.futureOccurrence 150
  episode "unsupported decision" Demos.ATC.Habitat.Cases.unsupported 900
  episode "decision before submission" Demos.ATC.Habitat.Cases.copied 900
  episode "no review" Demos.ATC.Habitat.Cases.noReview 900
  episode "orphan chain" Demos.ATC.Habitat.Cases.orphanChain 900
  episode "claim before implementation" Demos.ATC.Habitat.Cases.early 900

/-- Episodes with a row whose recorded times are not all at most `now`: the host returns no
summary. -/
def rejected : IO Unit := do
  let late : Occurrence := { Cases.occB with action := ⟨200, .done 5000⟩ }
  let rows : List (String × Episode) :=
    [("late action", { Cases.episodeB with occurrences := [late, Cases.occC] }),
     ("late plan", { Cases.episodeB with
       plans := [{ Cases.planB with approval := .done 5000 }, Cases.planC] }),
     ("late review", { Cases.episodeB with
       periodic := [(2, [⟨2, .yes, .yes, 350, ⟨714, .done 5000⟩⟩])] }),
     ("late event review", { Cases.episodeB with
       events := [Cases.eventB, { Cases.eventC with
         review := ⟨3, .yes, .yes, 800, ⟨6000, .done 5000⟩⟩ }] })]
  for (name, e) in rows do
    unless Demos.ATC.Habitat.host e 900 == none do
      throw <| IO.userError s!"episode {name}: the host gave a summary"

def cases : IO Unit := do
  sweeps
  episodes
  rejected

end TestSupport.ATC.Habitat
