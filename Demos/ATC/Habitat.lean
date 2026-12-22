module

public import Demos.ATC.WildlifeCases

@[expose] public section

/-! The links between the rows of a 139.337 episode on 64-bit words, as small calls, and the host
procedure that computes `Demos.ATC.Wildlife.Episode.summary` from the calls of
`Demos/ATC/Wildlife.lean` and these.  The specification is the caller's record in
`Demos.ATC.Wildlife.Episode`, unchanged: `Episode.planLinks`, `Episode.eventLinks`, and
`Episode.chainLinks` state the links, and every call here computes one comparison or one step of
a join that they make.

The codes of `Demos/ATC/Wildlife.lean` apply: evidence 0 unknown, 1 yes, 2 no, 3 inconsistent; an
action as a status (0 unknown, 1 outstanding, 2 done, 3 inconsistent) and a time, 0 unless the
status is 2; a summary as five bits (failed, pending, awaiting, unknown, inconsistent), 32 for
malformed words.  The force of a plan is a status and a time: 0 unknown, 1 never in force, 2 in
force since the time, 3 inconsistent, and 4 for malformed words.

* `force` takes the determination word that `plan` returns and the status and time of the
  plan's implementation, and returns the force.
* `forceAt` takes the evidence so far that some plan was in force at a time, a plan's force, and
  the time, and returns the evidence with that plan added; 4 for malformed words.
* `seek` takes a search state (0 not found, 1 found, 2 malformed, and three captured words), the
  key sought, and a row's key and three words, and returns the state: the first row with the key
  is captured and kept.
* `planLink` takes the trigger word that `occurrence` returns, the status and time of the
  occurrence's assessment submission, and the state of a search of the plan rows by the
  occurrence's key with each plan's copy of that submission, and returns the occurrence's plan
  link.
* `claimPlan`, `claimEvent`, and `claimChain` fold the reverse links: a state of 16 (no claim
  yet) or 0 (claimed), the key of the plan row, event row, or chain, and one candidate's key with
  its test word (the occurrence's trigger word, nothing, or the plan's force status).  The state
  ends at 16 for an orphan row.
* `eventLink` takes the found flag of a search of the event rows by the occurrence's key, the
  occurrence's facts word and time, `now`, the search's captured words (the row's facts word,
  review start, and evidence of a plan in force), and the plan rows' evidence of a plan in force
  at the occurrence's time from `forceAt`, and returns the occurrence's event link.
* `chainLink` takes a plan's force and the state of a search of the chains by the plan's key with
  each chain's first start and the known word of its final state from `periodic` (0 before any
  period, 1 when the last review counted, 2 when it did not), and returns the plan's chain link.
* `unite` folds summaries by union.

`planLink`, `claimPlan`, `eventLink`, `claimEvent`, `chainLink`, `claimChain`, and `unite`
return a summary, 32 for malformed words; malformed words give `force` status 4, `forceAt`
evidence 4, and `seek` state 2, and each malformed value is absorbing in its fold.  A word is
well-formed when it lies in the range of its code: evidence at most 3, an action's or a force's
status at most 3 and its time 0 unless the status is 2, a determination word at most 4, a facts
word below 2^18, a trigger word below 4096 (six evidence codes, of which `planLink` and
`claimPlan` read the first), a search state or a found flag at most 1, a claim state 0 or 16, a
known word at most 2, and a summary below 32.  Some well-formed
words are returned by no call, such as a trigger word whose codes no facts give; the calls read
them by their codes.

The host procedure is `host`: the folds of `Demos.ATC.Wildlife.Cases.host`, and the link words
of `planLinkWord`, `eventLinkWord`, and `chainLinkWord`, each a union of one link per
row in both directions.  For every occurrence it folds `seek` over the plan rows from 0, 0, 0, 0
with each plan's key and copy of the submission, calls `planLink` with the trigger word, the
first result of that occurrence's `occurrence` call, and folds `seek` over the event rows with
each row's facts word, review start, and evidence of a plan in force, and `forceAt` over the plan
rows from the last one, from 2, at the occurrence's time, before it calls `eventLink`.  For every
plan row it calls `force` with the determination word, the first result of its `plan` call, folds
`seek` over the chains with each chain's first start and the known word, the second state word
after its last `periodic` call, calls `chainLink`, and folds `claimPlan` over the occurrences from
16.  For every event row and every chain it folds `claimEvent` over the occurrences and
`claimChain` over the plans' forces from 16.  It folds `unite` over each link's words from 0.  It
returns no summary when a fold of rows or a link word is 32, and otherwise the old folds with the
links joined by `|||`.  The host compares no key, time, fact, or evidence itself.

The trusted boundary is the caller's typed `Demos.ATC.Wildlife.Episode`: the deadlines on the
caller's calendar, the assignment of keys to occurrences and records, the completeness of the
evidence that the caller gathers outside the model, the time of evaluation, and the external
judgments, such as the Administrator's decisions, as `Demos/ATC/WildlifeSpec.lean` lists them.
The theorems take that record; `host` assembles the words of every call from it, and a host
outside Lean that follows `host` keeps its order of rows, its fold seeds, and its routing of the
old calls' results.  A record that cites another key is inconsistent evidence for its row at every
time of evaluation, and a record completed after its deadline fails whatever its key where its duty
applies and, for a periodic review, the chain is not broken, both by the unchanged
specification. -/

namespace Demos.ATC.Habitat

open Demos.ATC.Wildlife

/-! Codes. -/

/-- The words of an action: a status of at most 3, and a time only with status 2. -/
def actWords (status time : UInt64) : Bool := status ≤ 3 && (status == 2 || time == 0)

/-- Disjunction of evidence: yes, then inconsistent, then unknown, then no. -/
def either (a b : UInt64) : UInt64 :=
  if a == 1 || b == 1 then 1 else if a == 3 || b == 3 then 3 else if a == 0 || b == 0 then 0
  else 2

/-- The evidence that a plan of force `fstatus`, `ftime` was in force at `t`. -/
def atTime (fstatus ftime t : UInt64) : UInt64 :=
  if fstatus == 2 then (if ftime ≤ t then 1 else 2) else if fstatus == 1 then 2
  else if fstatus == 0 then 0 else 3

/-- The summary of the caller's evidence `c` of a plan in force against the plan rows' `p`. -/
def agrees (c p : UInt64) : UInt64 :=
  if c == 1 then (if p == 1 then 0 else if p == 0 then 8 else 16)
  else if c == 2 then (if p == 2 then 0 else if p == 0 then 8 else 16)
  else 0

/-! The calls. -/

def force (det istatus itime : UInt64) : UInt64 × UInt64 :=
  if det ≤ 4 && actWords istatus itime then
    if det == 2 then
      if istatus == 2 then (2, itime) else if istatus == 1 then (1, 0)
      else if istatus == 0 then (0, 0) else (3, 0)
    else if det == 0 then (0, 0) else if det == 4 then (3, 0) else (1, 0)
  else (4, 0)

def forceAt (acc fstatus ftime t : UInt64) : UInt64 :=
  if acc ≤ 3 && fstatus ≤ 3 && (fstatus == 2 || ftime == 0) then
    let x := atTime fstatus ftime t
    either x acc
  else 4

def seek (found a b c key k x y z : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  if found == 0 then (if k == key then (1, x, y, z) else (0, 0, 0, 0))
  else if found == 1 then (1, a, b, c)
  else (2, 0, 0, 0)

def planLink (trig sstatus stime found astatus atime : UInt64) : UInt64 :=
  if trig < 4096 && actWords sstatus stime && found ≤ 1 && actWords astatus atime then
    if trig % 4 == 2 then 0
    else if found == 0 then 8
    else if astatus == sstatus && atime == stime then 0 else 16
  else 32

def claimPlan (state pkey okey trig : UInt64) : UInt64 :=
  if (state == 0 || state == 16) && trig < 4096 then
    if state == 16 && okey == pkey && trig % 4 != 2 then 0 else state
  else 32

def eventLink (found ofacts otime now rfacts rstart rforce plans : UInt64) : UInt64 :=
  if found ≤ 1 && ofacts < 262144 && rfacts < 262144 && rforce ≤ 3 && plans ≤ 3 then
    if found == 0 then 8
    else if rfacts == ofacts && rstart == otime && otime ≤ now then agrees rforce plans
    else 16
  else 32

def claimEvent (state rkey okey : UInt64) : UInt64 :=
  if state == 0 || state == 16 then (if state == 16 && okey == rkey then 0 else state) else 32

def chainLink (fstatus ftime found first known : UInt64) : UInt64 :=
  if fstatus ≤ 3 && (fstatus == 2 || ftime == 0) && found ≤ 1 && known ≤ 2 then
    if fstatus == 2 then
      if found == 0 then 8
      else if known == 0 then 8
      else if first != ftime then 16
      else if known == 1 then 8 else 0
    else if fstatus == 1 then 0 else if fstatus == 0 then 8 else 16
  else 32

def claimChain (state ckey pkey fstatus : UInt64) : UInt64 :=
  if (state == 0 || state == 16) && fstatus ≤ 3 then
    if state == 16 && pkey == ckey && fstatus != 1 then 0 else state
  else 32

def unite (acc s : UInt64) : UInt64 := if acc < 32 && s < 32 then acc ||| s else 32

/-! The words of typed values. -/

def forceStatus : Force → UInt64
  | .unknown => 0
  | .never => 1
  | .since _ => 2
  | .inconsistent => 3

def forceTime : Force → UInt64
  | .since i => i
  | _ => 0

/-! The host procedure. -/

/-- A search state: 0 not found, 1 found, 2 malformed, and three captured words. -/
abbrev Search := UInt64 × UInt64 × UInt64 × UInt64

def seekStep (key k x y z : UInt64) (s : Search) : Search :=
  seek s.1 s.2.1 s.2.2.1 s.2.2.2 key k x y z

/-- The force of a plan from the determination word that `plan` returns. -/
def forceOf (p : Plan) (now : UInt64) : UInt64 × UInt64 :=
  force (p.call now).1 p.implementation.act.status p.implementation.act.time

/-- The plan rows' evidence that some plan was in force at `t`. -/
def plansAt (e : Episode) (now t : UInt64) : UInt64 :=
  e.plans.foldr (fun p acc => forceAt acc (forceOf p now).1 (forceOf p now).2 t) 2

def planFound (e : Episode) (o : Occurrence) : Search :=
  e.plans.foldl (fun s p => seekStep o.key p.key p.assessed.status p.assessed.time 0 s)
    (0, 0, 0, 0)

def planLinkOf (e : Episode) (now : UInt64) (o : Occurrence) : UInt64 :=
  let s := planFound e o
  planLink (o.call now).1 o.assessment.submission.act.status o.assessment.submission.act.time
    s.1 s.2.1 s.2.2.1

def planClaimOf (e : Episode) (now : UInt64) (p : Plan) : UInt64 :=
  e.occurrences.foldl (fun st o => claimPlan st p.key o.key (o.call now).1) 16

/-- The union of summaries, 32 when one is malformed. -/
def uniteAll (ws : List UInt64) : UInt64 := ws.foldl unite 0

def planLinkWord (e : Episode) (now : UInt64) : UInt64 :=
  uniteAll (e.occurrences.map (planLinkOf e now) ++ e.plans.map (planClaimOf e now))

def eventFound (e : Episode) (o : Occurrence) : Search :=
  e.events.foldl (fun s r => seekStep o.key r.key r.facts.word r.review.start r.inForce.code s)
    (0, 0, 0, 0)

def eventLinkOf (e : Episode) (now : UInt64) (o : Occurrence) : UInt64 :=
  let s := eventFound e o
  eventLink s.1 o.facts.word o.time now s.2.1 s.2.2.1 s.2.2.2 (plansAt e now o.time)

def eventClaimOf (e : Episode) (r : EventReview) : UInt64 :=
  e.occurrences.foldl (fun st o => claimEvent st r.key o.key) 16

def eventLinkWord (e : Episode) (now : UInt64) : UInt64 :=
  uniteAll (e.occurrences.map (eventLinkOf e now) ++ e.events.map (eventClaimOf e))

/-- The start of a chain's first period, 0 for no period. -/
def firstStart (rs : List Review) : UInt64 := (rs.head?.map (·.start)).getD 0

def chainFound (e : Episode) (now : UInt64) (p : Plan) : Search :=
  e.periodic.foldl
    (fun s kr => seekStep p.key kr.1 (firstStart kr.2) (Cases.chainWords kr.1 kr.2 now).2.1 0 s)
    (0, 0, 0, 0)

def chainLinkOf (e : Episode) (now : UInt64) (p : Plan) : UInt64 :=
  let f := forceOf p now
  let s := chainFound e now p
  chainLink f.1 f.2 s.1 s.2.1 s.2.2.1

def chainClaimOf (e : Episode) (now : UInt64) (kr : UInt64 × List Review) : UInt64 :=
  e.plans.foldl (fun st p => claimChain st kr.1 p.key (forceOf p now).1) 16

def chainLinkWord (e : Episode) (now : UInt64) : UInt64 :=
  uniteAll (e.plans.map (chainLinkOf e now) ++ e.periodic.map (chainClaimOf e now))

/-- The host procedure: the summaries of the immediate actions, the assessments, the plans with
the plan links, and the reviews with the event and chain links, every one from calls, or none
when a fold or a link returns 32. -/
def host (e : Episode) (now : UInt64) : Option (UInt64 × UInt64 × UInt64 × UInt64) :=
  let a := (Cases.foldRows (e.occurrences.map fun o => (o.key, (o.call now).2.2.2.2.2.1))).2.2
  let b := (Cases.foldRows (e.occurrences.map fun o => (o.key, (o.call now).2.2.2.2.2.2))).2.2
  let c := (Cases.foldRows (e.plans.map fun p => (p.key, (p.call now).2.2.2.2.2.2))).2.2
  let d :=
    (Cases.foldRows (e.periodic.map fun kr => (kr.1, (Cases.chainWords kr.1 kr.2 now).2.2))).2.2
  let f := (Cases.foldRows (e.events.map fun r => (r.key, (r.call now).2.2.2))).2.2
  let pl := planLinkWord e now
  let el := eventLinkWord e now
  let cl := chainLinkWord e now
  if a == 32 || b == 32 || c == 32 || d == 32 || f == 32 || pl == 32 || el == 32 || cl == 32 then
    none
  else some (a, b, c ||| pl, d ||| (f ||| (el ||| cl)))

end Demos.ATC.Habitat
