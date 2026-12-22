module

public import Demos.ATC.WildlifeSpec

@[expose] public section

/-! The duties of 139.337 on 64-bit words, in five calls.  Every word is unsigned, and times are
on the caller's scale.  The links between the rows of an episode, `Episode.planLinks`,
`Episode.eventLinks`, and `Episode.chainLinks`, are functions of the specification and not calls.
The codes common to the calls:

* Evidence: 0 unknown, 1 yes, 2 no, 3 inconsistent.  A packed evidence word holds evidence `k` in
  bits `2k` and `2k + 1`.
* An action, as a status and a time: status 0 unknown, 1 outstanding, 2 done at the time, 3
  inconsistent.  The time is 0 unless the status is 2, and it is at most `now`.
* A finding: 0 not applicable, 1 met, 2 pending, 3 awaiting, 4 failed, 5 unknown, 6
  inconsistent.  A findings word holds finding `k` in bits `3k` to `3k + 2`.
* A summary: bit 0 some finding failed, bit 1 pending, bit 2 awaiting, bit 3 unknown, bit 4
  inconsistent.  A summary of 32 marks malformed words.

`occurrence` takes the occurrence's key, its facts word (hazard detected, on or near the airport,
air carrier aircraft, multiple strikes, damage, major repair, ingestion, capable wildlife, access,
as evidence 0 to 8), the deadline, status, and time of the action of (a), the evidence that the
action was consistent with the manual, the key that the assessment record cites, the assessment
word (authorized manner, qualified biologist, direct supervision, and the ten contents of (c), as
evidence 0 to 12), the deadline, status, and time of the assessment and of its submission, and
`now`.  It returns the trigger word (the evidence that an assessment is required, then (b)(1),
(2), (3), (4), and an event of (b)(1) to (3), as evidence 0 to 5), the findings of the action
and of the assessment, the findings word of the ten contents (0 unless the assessment is required
and its record cites the key and was completed), the finding of the submission, the summary of the
action, and the summary of the assessment and its submission.  Malformed words (a facts word of 18
bits or more, an assessment word of 26 bits or more, an evidence word above 3, or a malformed
action or one after `now`) return 0, 7, 7, 0, 7, 32, and 32.

`plan` takes the key of the occurrence whose assessment the decision concerns, the decision's
status (0 unknown, 1 no decision yet, 2 plan needed, 3 no plan needed, 4 inconsistent) and time
(0 unless the status is 2 or 3), the key that the decision cites, the status and time of the
assessment's submission, the key that the plan cites, the plan word (the basis and measures of
(e) and the nineteen items of (f), as evidence 0 to 20), the deadline, status, and time of the
plan's submission, the status and time of the approval, the deadline, status, and time of the
implementation and of the inclusion in the manual, and `now`.  It returns the determination (the
decision's status; for a decision of status 2 or 3, 4 when it cites another key, precedes the
assessment's submission, has none, or the evidence of that submission is inconsistent, and 0 when
that evidence is unknown), the findings of the submission, the approval, the implementation, and
the inclusion, the findings word of the plan's 21 contents (0 unless a plan is needed and a plan
record that cites the key was submitted at or after the determination), and the row's summary.
Malformed words (a decision status above 4, a decision time with another status or after `now`, a
plan word of 42 bits or more, or a malformed action or one after `now`) return 7, 7, 7, 7, 7, 0,
and 32.

`periodic` takes the chain state (the expected start with 1, or 0 and 0 before the first period,
or 0 and 2 after a period whose review did not count, and the summary so far, 0 before any
period), the plan's key, the key that the review cites, the coverage word (effectiveness and
reevaluation, as evidence 0 and 1), the period's start and deadline, the review's status and
time, and `now`.  It returns the next state, the period's finding, and the findings word of the
two aspects (0 unless the review was completed and cites the key).  Malformed words (a known word
above 2, an expected start with a known word other than 1, a summary of 32 or more, a coverage
word of 16 or more, a start after the deadline, a malformed action, or a review before the start
or after `now`) return the state 0, 0, 32, the finding 7, and 0, and the summary 32 makes every
later call malformed.  One chain holds the periods of one plan, and the host replays it from 0, 0,
0 at each time of evaluation.

`event` takes the occurrence's key, its facts word, the evidence that a plan was in force, the key
that the review cites, the coverage word, the occurrence's time and the review's deadline, the
review's status and time, and `now`.  It returns the evidence that the review applies, its
finding, the findings word of the two aspects (0 unless the review applies and was completed and
cites the key), and its summary.  Malformed words (a facts word of 18 bits or more, an evidence
word above 3, a coverage word of 16 or more, a start after the deadline, a malformed action, or a
review before the start or after `now`) return 7, 7, 0, and 32.

`combine` takes the composition so far (the last key, 1 when there is one, and the summary, 0, 0,
0 at the start), a row's key, and the row's summary.  It returns the row's key, 1, and the union of
the summaries when the key is above the last key, and 0, 0, 32 otherwise or for malformed words (a
known word above 1, a last key with a known word 0, a summary or a row's summary of 32 or more),
which makes every later call return the same. -/

namespace Demos.ATC.Wildlife

/-! Evidence. -/

/-- Conjunction of evidence codes. -/
def kand (a b : UInt64) : UInt64 :=
  if a == 2 || b == 2 then 2 else if a == 3 || b == 3 then 3 else if a == 0 || b == 0 then 0
  else 1

/-- Disjunction of evidence codes. -/
def kor (a b : UInt64) : UInt64 :=
  if a == 1 || b == 1 then 1 else if a == 3 || b == 3 then 3 else if a == 0 || b == 0 then 0
  else 2

/-- The finding of evidence. -/
def judged (e : UInt64) : UInt64 :=
  if e == 1 then 1 else if e == 2 then 4 else if e == 0 then 5 else 6

/-- A finding that applies when the evidence `e` is yes. -/
def gate (e f : UInt64) : UInt64 :=
  if e == 1 then f else if e == 2 then 0 else if e == 0 then 5 else 6

/-- Evidence `k` of a packed word, with `d` equal to `4 ^ k`. -/
def ev (w d : UInt64) : UInt64 := w / d % 4

/-- The words of an action. -/
def actOk (status time now : UInt64) : Bool :=
  status ≤ 3 && (status == 2 || time == 0) && time ≤ now

/-! Deadlines and summaries. -/

/-- An action with an inclusive deadline at the time `now`. -/
def due (deadline status time now : UInt64) : UInt64 :=
  if status == 2 then (if time ≤ deadline then 1 else 4)
  else if status == 1 then (if now ≤ deadline then 2 else 4)
  else if status == 0 then 5
  else 6

/-- An action whose record counts when `ok` is yes. -/
def check (deadline status time ok now : UInt64) : UInt64 :=
  if status == 2 then
    if deadline < time then 4
    else if ok == 1 then 1
    else if ok == 2 then (if now ≤ deadline then 2 else 4)
    else if ok == 0 then 5
    else 6
  else due deadline status time now

/-- The summary bit of a finding. -/
def bit (f : UInt64) : UInt64 :=
  if f == 4 then 1 else if f == 2 then 2 else if f == 3 then 4 else if f == 5 then 8
  else if f == 6 then 16 else 0

/-! Occurrences. -/

def strikesOf (f : UInt64) : UInt64 := kand (ev f 4) (kand (ev f 16) (ev f 64))

def damagedOf (f : UInt64) : UInt64 := kand (ev f 4) (kand (ev f 16) (kand (ev f 256) (ev f 1024)))

def ingestedOf (f : UInt64) : UInt64 := kand (ev f 4) (kand (ev f 16) (ev f 4096))

def observedOf (f : UInt64) : UInt64 := kand (ev f 4) (kand (ev f 16384) (ev f 65536))

def eventOf (f : UInt64) : UInt64 := kor (strikesOf f) (kor (damagedOf f) (ingestedOf f))

def trigger (f : UInt64) : UInt64 :=
  kor (eventOf f) (observedOf f) + 4 * (strikesOf f + 4 * (damagedOf f + 4 * (ingestedOf f +
    4 * (observedOf f + 4 * eventOf f))))

/-- The conductor of an assessment word. -/
def conductorOf (q : UInt64) : UInt64 := kand (ev q 1) (kor (ev q 4) (ev q 16))

/-- Every content of an assessment word. -/
def contentsOf (q : UInt64) : UInt64 :=
  kand (ev q 64) (kand (ev q 256) (kand (ev q 1024) (kand (ev q 4096) (kand (ev q 16384)
    (kand (ev q 65536) (kand (ev q 262144) (kand (ev q 1048576) (kand (ev q 4194304)
      (kand (ev q 16777216) 1)))))))))

/-- The findings word of the contents of an assessment word. -/
def contentWord (q : UInt64) : UInt64 :=
  judged (ev q 64) + 8 * (judged (ev q 256) + 8 * (judged (ev q 1024) + 8 * (judged (ev q 4096) +
    8 * (judged (ev q 16384) + 8 * (judged (ev q 65536) + 8 * (judged (ev q 262144) +
      8 * (judged (ev q 1048576) + 8 * (judged (ev q 4194304) +
        8 * (judged (ev q 16777216) + 8 * 0)))))))))

def occurrenceOk (facts status time consistent quality astatus atime sstatus stime now : UInt64) :
    Bool :=
  facts < 262144 && actOk status time now && consistent ≤ 3 && quality < 67108864 &&
    actOk astatus atime now && actOk sstatus stime now

def occurrence (key facts deadline status time consistent cites quality adeadline astatus atime
    sdeadline sstatus stime now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if occurrenceOk facts status time consistent quality astatus atime sstatus stime now then
    let required := kor (eventOf facts) (observedOf facts)
    let action := gate (ev facts 1) (check deadline status time consistent now)
    let q := if cites == key then kand (conductorOf quality) (contentsOf quality) else 3
    let assessment := gate required (check adeadline astatus atime q now)
    let cw := if required == 1 && astatus == 2 && cites == key then contentWord quality else 0
    let order :=
      if astatus == 2 then (if cites == key && atime ≤ stime then 1 else 3)
      else if astatus == 0 then 0
      else 3
    let submission := gate required (check sdeadline sstatus stime order now)
    (trigger facts, action, assessment, cw, submission, bit action,
      bit assessment ||| bit submission)
  else (0, 7, 7, 0, 7, 32, 32)

/-! Plans. -/

/-- Every content of a plan word. -/
def planAll (c : UInt64) : UInt64 :=
  kand (ev c 1) (kand (ev c 4) (kand (ev c 16) (kand (ev c 64) (kand (ev c 256)
    (kand (ev c 1024) (kand (ev c 4096) (kand (ev c 16384) (kand (ev c 65536)
    (kand (ev c 262144) (kand (ev c 1048576) (kand (ev c 4194304) (kand (ev c 16777216)
    (kand (ev c 67108864) (kand (ev c 268435456) (kand (ev c 1073741824)
    (kand (ev c 4294967296) (kand (ev c 17179869184) (kand (ev c 68719476736)
    (kand (ev c 274877906944) (kand (ev c 1099511627776) 1))))))))))))))))))))

/-- The findings word of the contents of a plan word. -/
def planWord (c : UInt64) : UInt64 :=
  judged (ev c 1) + 8 * (judged (ev c 4) + 8 * (judged (ev c 16) + 8 * (judged (ev c 64) +
    8 * (judged (ev c 256) + 8 * (judged (ev c 1024) + 8 * (judged (ev c 4096) +
    8 * (judged (ev c 16384) + 8 * (judged (ev c 65536) + 8 * (judged (ev c 262144) +
    8 * (judged (ev c 1048576) + 8 * (judged (ev c 4194304) + 8 * (judged (ev c 16777216) +
    8 * (judged (ev c 67108864) + 8 * (judged (ev c 268435456) +
    8 * (judged (ev c 1073741824) + 8 * (judged (ev c 4294967296) +
    8 * (judged (ev c 17179869184) + 8 * (judged (ev c 68719476736) +
    8 * (judged (ev c 274877906944) + 8 * (judged (ev c 1099511627776) +
    8 * 0))))))))))))))))))))

/-- The determination: a documented decision `d` at `t` after the assessment's submission. -/
def afterSub (bstatus btime t d : UInt64) : UInt64 :=
  if bstatus == 2 then (if btime ≤ t then d else 4) else if bstatus == 0 then 0 else 4

/-- A duty of the plan under the determination `det`, with the assessment's submission status
`bstatus`. -/
def pgate (det bstatus f : UInt64) : UInt64 :=
  if det == 2 then f
  else if det == 3 then 0
  else if det == 1 then
    (if bstatus == 2 then 3 else if bstatus == 1 then 0 else if bstatus == 0 then 5 else 6)
  else if det == 0 then 5
  else 6

/-- The state of the approval: 0 unknown, 1 awaited, 2 approved at `atime`, 3 inconsistent, 4 not
submitted. -/
def approvalOf (cites key dtime sstatus stime astatus atime : UInt64) : UInt64 :=
  if astatus == 2 then
    if sstatus == 2 then (if cites == key && dtime ≤ stime && stime ≤ atime then 2 else 3)
    else if sstatus == 0 then 0
    else 3
  else if astatus == 1 then
    (if sstatus == 2 then 1 else if sstatus == 1 then 4 else if sstatus == 0 then 0 else 3)
  else astatus

/-- The finding of the approval state `ap`. -/
def approvalFinding (ap : UInt64) : UInt64 :=
  if ap == 2 then 1 else if ap == 1 then 3 else if ap == 4 then 0 else if ap == 0 then 5 else 6

/-- An action of the plan by its deadline and after the approval state `ap` at `atime` of a plan
submitted with status `sstatus` at `stime`. -/
def afterApproval (deadline status time ap atime sstatus stime now : UInt64) : UInt64 :=
  if status == 2 then
    if deadline < time then 4
    else if (sstatus == 2 && time < stime) || sstatus == 1 then 4
    else if ap == 2 then (if atime < time then 1 else if atime == time then 5 else 4)
    else if ap == 1 || ap == 4 then 4
    else if ap == 0 then 5
    else 6
  else if status == 1 then
    if ap == 2 || ap == 4 then (if now ≤ deadline then 2 else 4)
    else if ap == 1 then 3
    else if ap == 0 then 5
    else 6
  else if status == 0 then 5
  else 6

def planOk (dstatus dtime bstatus btime contents sstatus stime astatus atime istatus itime mstatus
    mtime now : UInt64) : Bool :=
  dstatus ≤ 4 && (dstatus == 2 || dstatus == 3 || dtime == 0) && dtime ≤ now &&
    actOk bstatus btime now && contents < 4398046511104 && actOk sstatus stime now &&
    actOk astatus atime now && actOk istatus itime now && actOk mstatus mtime now

def plan (key dstatus dtime dcites bstatus btime cites contents sdeadline sstatus stime astatus
    atime ideadline istatus itime mdeadline mstatus mtime now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if planOk dstatus dtime bstatus btime contents sstatus stime astatus atime istatus itime mstatus
      mtime now then
    let det :=
      if dstatus == 2 || dstatus == 3 then
        (if dcites != key then 4 else afterSub bstatus btime dtime dstatus)
      else dstatus
    let bound := cites == key && dtime ≤ stime
    let sub := pgate det bstatus
      (check sdeadline sstatus stime (if bound then planAll contents else 3) now)
    let ap := approvalOf cites key dtime sstatus stime astatus atime
    let appr := pgate det bstatus (approvalFinding ap)
    let impl := pgate det bstatus (afterApproval ideadline istatus itime ap atime sstatus stime now)
    let man := pgate det bstatus (afterApproval mdeadline mstatus mtime ap atime sstatus stime now)
    let cw := if det == 2 && sstatus == 2 && bound then planWord contents else 0
    (det, sub, appr, impl, man, cw, bit sub ||| (bit appr ||| (bit impl ||| bit man)))
  else (7, 7, 7, 7, 7, 0, 32)

/-! Reviews. -/

/-- The words of a chain state. -/
def chainOk (expect known seen : UInt64) : Bool :=
  known ≤ 2 && (known == 1 || expect == 0) && seen < 32

/-- The words of a composition. -/
def tallyOk (last known seen : UInt64) : Bool :=
  known ≤ 1 && (known == 1 || last == 0) && seen < 32

def reviewOk (coverage start deadline status time now : UInt64) : Bool :=
  coverage < 16 && start ≤ deadline && actOk status time now && (status != 2 || start ≤ time)

/-- Both aspects of a coverage word. -/
def coverageOf (c : UInt64) : UInt64 := kand (ev c 1) (ev c 4)

/-- The findings word of a coverage word. -/
def coverageWord (c : UInt64) : UInt64 := judged (ev c 1) + 8 * (judged (ev c 4) + 8 * 0)

def periodic (expect known seen key cites coverage start deadline status time now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if chainOk expect known seen && reviewOk coverage start deadline status time now then
    let q := if cites == key then coverageOf coverage else 3
    let f :=
      if (known == 1 && start != expect) || known == 2 then 6 else check deadline status time q now
    let counts := status == 2 && q == 1
    (if counts then time else 0, if counts then 1 else 2, seen ||| bit f, f,
      if status == 2 && cites == key then coverageWord coverage else 0)
  else (0, 0, 32, 7, 0)

def event (key facts inForce cites coverage start deadline status time now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  if facts < 262144 && inForce ≤ 3 && reviewOk coverage start deadline status time now then
    let applies := kand (eventOf facts) inForce
    let q := if cites == key then coverageOf coverage else 3
    let f := gate applies (check deadline status time q now)
    (applies, f,
      if applies == 1 && status == 2 && cites == key then coverageWord coverage else 0, bit f)
  else (7, 7, 0, 32)

/-! Composition. -/

def combine (last known seen key bits : UInt64) : UInt64 × UInt64 × UInt64 :=
  if tallyOk last known seen && bits < 32 && (known == 0 || last < key) then
    (key, 1, seen ||| bits)
  else (0, 0, 32)

/-! The words of typed values. -/

def Evidence.code : Evidence → UInt64
  | .unknown => 0
  | .yes => 1
  | .no => 2
  | .inconsistent => 3

def Act.status : Act → UInt64
  | .unknown => 0
  | .outstanding => 1
  | .done _ => 2
  | .inconsistent => 3

def Finding.code : Finding → UInt64
  | .notApplicable => 0
  | .met => 1
  | .pending => 2
  | .awaiting => 3
  | .failed => 4
  | .unknown => 5
  | .inconsistent => 6

def Decision.status : Decision → UInt64
  | .unknown => 0
  | .awaiting => 1
  | .needed _ => 2
  | .notNeeded _ => 3
  | .inconsistent => 4

def Decision.time : Decision → UInt64
  | .needed t => t
  | .notNeeded t => t
  | _ => 0

def Summary.bits (s : Summary) : UInt64 :=
  (if s.failed then 1 else 0) + (if s.pending then 2 else 0) + (if s.awaiting then 4 else 0) +
    (if s.unknown then 8 else 0) + (if s.inconsistent then 16 else 0)

/-- Two-bit codes packed with the first in the lowest bits. -/
def pack : List Nat → Nat
  | [] => 0
  | c :: cs => c + 4 * pack cs

/-- A packed evidence word. -/
def packed (es : List Evidence) : UInt64 := UInt64.ofNat (pack (es.map fun e => e.code.toNat))

/-- A findings word. -/
def findings (fs : List Finding) : UInt64 := fs.foldr (fun f w => f.code + 8 * w) 0

def Facts.list (f : Facts) : List Evidence :=
  [f.hazard, f.near, f.airCarrier, f.multiple, f.damage, f.major, f.ingestion, f.capable,
    f.access]

def Facts.word (f : Facts) : UInt64 := packed f.list

/-- The trigger word: the requirement of an assessment and its alternatives. -/
def Facts.triggers (f : Facts) : UInt64 :=
  f.required.code + 4 * (f.strikes.code + 4 * (f.damaged.code + 4 * (f.ingested.code +
    4 * (f.observed.code + 4 * f.event.code))))

def Assessment.word (a : Assessment) : UInt64 :=
  packed ([a.authorized, a.biologist, a.supervised] ++ a.contents.list)

def PlanContents.word (c : PlanContents) : UInt64 := packed c.list

def Review.word (r : Review) : UInt64 := packed [r.effectiveness, r.reevaluation]

/-- The words of where the next period starts. -/
def Next.words : Next → UInt64 × UInt64
  | .start => (0, 0)
  | .expect t => (t, 1)
  | .closed => (0, 2)

/-- The words of a chain state: the expected start, 0 before the first period, 1 with an expected
start, or 2 when closed, and the summary. -/
def Chain.words (c : Chain) : UInt64 × UInt64 × UInt64 :=
  (c.next.words.1, c.next.words.2, c.seen.bits)

/-- The words of a composition: last key, whether there is one, and the summary. -/
def Tally.words (t : Tally) : UInt64 × UInt64 × UInt64 :=
  (t.last.getD 0, if t.last.isSome then 1 else 0, t.seen.bits)

/-- The words of an occurrence in host order, without `now`. -/
def Occurrence.words (o : Occurrence) : List UInt64 :=
  [o.key, o.facts.word, o.action.deadline, o.action.act.status, o.action.act.time,
    o.consistent.code, o.assessment.cites, o.assessment.word, o.assessment.due.deadline,
    o.assessment.due.act.status, o.assessment.due.act.time, o.assessment.submission.deadline,
    o.assessment.submission.act.status, o.assessment.submission.act.time]

def Occurrence.call (o : Occurrence) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  occurrence o.key o.facts.word o.action.deadline o.action.act.status o.action.act.time
    o.consistent.code o.assessment.cites o.assessment.word o.assessment.due.deadline
    o.assessment.due.act.status o.assessment.due.act.time o.assessment.submission.deadline
    o.assessment.submission.act.status o.assessment.submission.act.time now

/-- The results of an occurrence in the specification's terms. -/
def Occurrence.results (o : Occurrence) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (o.facts.triggers, (o.actionFinding now).code, (o.assessmentFinding now).code,
    findings o.contentFindings, (o.submissionFinding now).code, (o.actionSummary now).bits,
    (o.assessmentSummary now).bits)

/-- The words of a plan row in host order, without `now`. -/
def Plan.words (p : Plan) : List UInt64 :=
  [p.key, p.decision.status, p.decision.time, p.decisionCites, p.assessed.status,
    p.assessed.time, p.cites, p.contents.word,
    p.submission.deadline, p.submission.act.status, p.submission.act.time, p.approval.status,
    p.approval.time, p.implementation.deadline, p.implementation.act.status,
    p.implementation.act.time, p.manual.deadline, p.manual.act.status, p.manual.act.time]

def Plan.call (p : Plan) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  plan p.key p.decision.status p.decision.time p.decisionCites p.assessed.status p.assessed.time
    p.cites p.contents.word
    p.submission.deadline p.submission.act.status p.submission.act.time p.approval.status
    p.approval.time p.implementation.deadline p.implementation.act.status
    p.implementation.act.time p.manual.deadline p.manual.act.status p.manual.act.time now

def Plan.results (p : Plan) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  (p.determination.status, (p.submissionFinding now).code, p.approvalFinding.code,
    (p.implementationFinding now).code, (p.manualFinding now).code, findings p.contentFindings,
    (p.summary now).bits)

/-- The words of a review in host order after the key, without `now`. -/
def Review.words (r : Review) : List UInt64 :=
  [r.cites, r.word, r.start, r.due.deadline, r.due.act.status, r.due.act.time]

def Review.call (r : Review) (key : UInt64) (c : Chain) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  periodic c.words.1 c.words.2.1 c.words.2.2 key r.cites r.word r.start r.due.deadline
    r.due.act.status r.due.act.time now

def Review.results (r : Review) (key : UInt64) (c : Chain) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  ((c.step key r now).words.1, (c.step key r now).words.2.1, (c.step key r now).words.2.2,
    (r.finding key c now).code, findings (r.coverage key))

def EventReview.words (e : EventReview) : List UInt64 :=
  [e.key, e.facts.word, e.inForce.code, e.review.cites, e.review.word, e.review.start,
    e.review.due.deadline, e.review.due.act.status, e.review.due.act.time]

def EventReview.call (e : EventReview) (now : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  event e.key e.facts.word e.inForce.code e.review.cites e.review.word e.review.start
    e.review.due.deadline e.review.due.act.status e.review.due.act.time now

def EventReview.results (e : EventReview) (now : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  (e.applies.code, (e.finding now).code, findings e.coverage, (e.finding now).summary.bits)

def Tally.call (t : Tally) (key : UInt64) (s : Summary) : UInt64 × UInt64 × UInt64 :=
  combine t.words.1 t.words.2.1 t.words.2.2 key s.bits

/-- The words of a composition, or 0, 0, 32 after a refusal. -/
def Tally.wordsOr : Option Tally → UInt64 × UInt64 × UInt64
  | some t => t.words
  | none => (0, 0, 32)

/-- The words that `combine` returns after adding a row. -/
def Tally.results (t : Tally) (key : UInt64) (s : Summary) : UInt64 × UInt64 × UInt64 :=
  Tally.wordsOr (t.add key s)

end Demos.ATC.Wildlife
