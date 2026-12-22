module

public import Demos.ATC.FuelSpec

@[expose] public section

/-! The duties of 139.321 on 64-bit words, in five calls.  Every word is unsigned, and times are
on the caller's scale.  The codes common to the calls:

* Evidence: 0 unknown, 1 yes, 2 no, 3 inconsistent.
* An action, as a status and a time: status 0 unknown, 1 outstanding, 2 done at the time, 3
  inconsistent.  The time is 0 unless the status is 2, and it is at most `now`.
* A finding: 0 not applicable, 1 met, 2 pending, 3 enrolled only, 4 failed, 5 unknown, 6
  inconsistent, and 7 for malformed words in every call but `program`, which returns 0 and 0.

`program` takes the facts word (bit 0 regulated air cargo, bit 1 fuel other than cargo, bit 2 the
holder acts as a fueling agent, bit 3 other agents operate; bits 2 and 3 require bit 1) and the
evidence of the 18 items in the order of `items`, each 0 when the item does not apply.  It
returns the findings word, with the finding of item `k` in bits `3k` to `3k + 2`, and the summary
word: bit 0 some item failed, bit 1 some item is unknown, bit 2 some item is inconsistent, and
bit 3 every applicable item is met.  Malformed words return 0 and 0, and every valid summary is
nonzero.

`interval` takes the chain state (the expected start, 1 when it is known and 0 with an expected
start of 0 otherwise, and the worst finding so far, 0 before any interval), the duty (1 inspection
of (d), 2 confirmation of (f), 3 a supervisor's recurrent instruction, 4 an employee's initial
training, 5 an employee's recurrent instruction), the interval's start and deadline, its action,
the trainer evidence (0 except for employee training that was given), and `now`.  It returns the
next state, the interval's finding, and the trainer finding.  An employee's training by a trainer
who was not qualified counts as outstanding, unknown or contradictory trainer evidence makes the
training unknown or inconsistent, and a training after its deadline fails whatever the trainer
evidence.  The trainer finding reports the trainer evidence and does not enter the chain's worst
finding, so a trainer finding of 4 beside an interval finding of 2 is no breach.  The words are
malformed when a state word is out of range (a known word above 1, an expected start without a
known start, a worst finding of 3 or above 6), the duty is not 1 to 5, the start is after the
deadline, the action is malformed or before the start, or the trainer word is above 3 or given
where it is not read.  Malformed words return the state 0, 0, 7 and findings 7, 7, and the worst
finding 7 makes every later call malformed.  One chain holds one duty of one actor, and the host
replays it from its initial state at each time of evaluation.

`record` takes the kind (1 inspection record, 2 confirmation), the last time the record must be
kept, the holding (status 0 unknown, 1 held, 2 disposed of at the time, 3 inconsistent, with its
time), and `now`, and returns the record's finding.

`supervisor` takes the agent's completion finding so far (4 before any supervisor), the last time
at which training counts as before initial duty, the last time within 90 days of starting duties,
the enrollment evidence, the completion action, and `now`.  It returns the
supervisor's provision finding and the agent's completion finding.  Malformed words (a
completion finding that is not 1, 3, 4, 5, or 6, the 90 days ending before the start, or a
malformed action or enrollment) return 7 and 7, and the completion finding 7 makes every later
call malformed.  The host replays an agent's designated supervisors from 4 at each time of
evaluation.

`incident` takes a flag for another authorization covering the corrective requirement, the
evidence of timely correctability, the deadline and action for the corrective requirement
(both zero under another authorization), the deadline and action for the notice (both zero
when the violation is correctable in time), and `now`.  The results are the corrective finding
and the notice finding, or 7 and 7 for malformed words. -/

namespace Demos.ATC.Fuel

/-- The finding of evidence. -/
def judged (e : UInt64) : UInt64 :=
  if e == 1 then 1 else if e == 2 then 4 else if e == 0 then 5 else 6

/-- An action with an inclusive deadline at the time `now`. -/
def due (deadline status time now : UInt64) : UInt64 :=
  if status == 2 then (if time ≤ deadline then 1 else 4)
  else if status == 1 then (if now ≤ deadline then 2 else 4)
  else if status == 0 then 5
  else 6

/-- The words of an action. -/
def actOk (status time now : UInt64) : Bool :=
  status ≤ 3 && (status == 2 || time == 0) && time ≤ now

/-! The program. -/

/-- The finding of a program item. -/
def item (applies : Bool) (e : UInt64) : UInt64 := if applies then judged e else 0

/-- The evidence word of a program item. -/
def fits (applies : Bool) (e : UInt64) : Bool := e ≤ 3 && (applies || e == 0)

/-- The summary word of the 18 item findings. -/
def summary (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 : UInt64) : UInt64 :=
  let failed := g0 == 4 || g1 == 4 || g2 == 4 || g3 == 4 || g4 == 4 || g5 == 4 || g6 == 4 ||
    g7 == 4 || g8 == 4 || g9 == 4 || g10 == 4 || g11 == 4 || g12 == 4 || g13 == 4 || g14 == 4 ||
    g15 == 4 || g16 == 4 || g17 == 4
  let unknown := g0 == 5 || g1 == 5 || g2 == 5 || g3 == 5 || g4 == 5 || g5 == 5 || g6 == 5 ||
    g7 == 5 || g8 == 5 || g9 == 5 || g10 == 5 || g11 == 5 || g12 == 5 || g13 == 5 || g14 == 5 ||
    g15 == 5 || g16 == 5 || g17 == 5
  let inconsistent := g0 == 6 || g1 == 6 || g2 == 6 || g3 == 6 || g4 == 6 || g5 == 6 ||
    g6 == 6 || g7 == 6 || g8 == 6 || g9 == 6 || g10 == 6 || g11 == 6 || g12 == 6 || g13 == 6 ||
    g14 == 6 || g15 == 6 || g16 == 6 || g17 == 6
  (if failed then 1 else 0) + (if unknown then 2 else 0) + (if inconsistent then 4 else 0) +
    (if failed || unknown || inconsistent then 0 else 8)

/-- The program row: the findings word and the summary word, or 0 and 0 for malformed words. -/
def program (facts e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 : UInt64) :
    UInt64 × UInt64 :=
  let c := facts &&& 1 != 0
  let f := facts &&& 2 != 0
  let h := f && facts &&& 4 != 0
  let o := f && facts &&& 8 != 0
  if facts ≤ 15 && (facts &&& 4 == 0 || f) && (facts &&& 8 == 0 || f) && fits c e0 &&
      fits c e1 && fits c e2 && fits c e3 && fits f e4 && fits f e5 && fits f e6 && fits f e7 &&
      fits f e8 && fits f e9 && fits f e10 && fits f e11 && fits f e12 && fits f e13 &&
      fits f e14 && fits h e15 && fits o e16 && fits f e17 then
    let g0 := item c e0
    let g1 := item c e1
    let g2 := item c e2
    let g3 := item c e3
    let g4 := item f e4
    let g5 := item f e5
    let g6 := item f e6
    let g7 := item f e7
    let g8 := item f e8
    let g9 := item f e9
    let g10 := item f e10
    let g11 := item f e11
    let g12 := item f e12
    let g13 := item f e13
    let g14 := item f e14
    let g15 := item h e15
    let g16 := item o e16
    let g17 := item f e17
    (g0 + 8 * g1 + 64 * g2 + 512 * g3 + 4096 * g4 + 32768 * g5 + 262144 * g6 + 2097152 * g7 +
      16777216 * g8 + 134217728 * g9 + 1073741824 * g10 + 8589934592 * g11 +
      68719476736 * g12 + 549755813888 * g13 + 4398046511104 * g14 + 35184372088832 * g15 +
      281474976710656 * g16 + 2251799813685248 * g17,
      summary g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17)
  else (0, 0)

/-! Recurring intervals. -/

/-- The rank of a finding in a chain. -/
def rank (f : UInt64) : UInt64 :=
  if f == 4 then 5 else if f == 6 then 4 else if f == 5 then 3 else if f == 2 then 2
  else if f == 1 then 1 else 0

/-- The worse of two findings. -/
def worse (a b : UInt64) : UInt64 := if rank a < rank b then b else a

/-- The duty is training of an employee. -/
def training (kind : UInt64) : Bool := kind == 4 || kind == 5

/-- The status of the action that counts: a training given by a trainer who was not qualified
counts as outstanding, and unknown or contradictory trainer evidence as unknown or inconsistent. -/
def effective (kind status trainer : UInt64) : UInt64 :=
  if training kind && status == 2 then
    (if trainer == 1 then 2 else if trainer == 2 then 1 else if trainer == 0 then 0 else 3)
  else status

/-- The words of a chain state. -/
def chainOk (expect known worst : UInt64) : Bool :=
  known ≤ 1 && (known == 1 || expect == 0) &&
    (worst == 0 || worst == 1 || worst == 2 || worst == 4 || worst == 5 || worst == 6)

/-- The words of an interval. -/
def intervalOk (kind start deadline status time trainer now : UInt64) : Bool :=
  1 ≤ kind && kind ≤ 5 && start ≤ deadline && actOk status time now &&
    (status != 2 || start ≤ time) && trainer ≤ 3 && ((training kind && status == 2) || trainer == 0)

/-- One interval of a recurring duty: the next state, the interval's finding, and the trainer
finding. -/
def interval (expect known worst kind start deadline status time trainer now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  if chainOk expect known worst && intervalOk kind start deadline status time trainer now then
    let eff := effective kind status trainer
    let f := if known == 1 && start != expect then 6
      else if training kind && status == 2 && deadline < time then 4
      else due deadline eff (if eff == 2 then time else 0) now
    let tf := if training kind && status == 2 then judged trainer else 0
    (if eff == 2 then time else 0, if eff == 2 then 1 else 0, worse worst f, f, tf)
  else (0, 0, 7, 7, 7)

/-! Records. -/

/-- The words of a record. -/
def recordOk (kind status time now : UInt64) : Bool := 1 ≤ kind && kind ≤ 2 && actOk status time now

/-- A record of (d) or (f): its finding, or 7 for malformed words. -/
def record (kind keep status time now : UInt64) : UInt64 :=
  if recordOk kind status time now then
    if status == 1 then (if now ≤ keep then 2 else 1)
    else if status == 2 then (if time ≤ keep then 4 else 1)
    else if status == 0 then 5
    else 6
  else 7

/-! Supervisors. -/

/-- The rank of an agent's completion finding. -/
def standing (f : UInt64) : UInt64 :=
  if f == 1 then 4 else if f == 6 then 3 else if f == 5 then 2 else if f == 3 then 1 else 0

/-- The better of two completion findings. -/
def better (a b : UInt64) : UInt64 := if standing a < standing b then b else a

/-- A condition that holds through enrollment. -/
def enrolledAs (e : UInt64) (within : Bool) (ok : UInt64) : UInt64 :=
  if e == 1 then (if within then ok else 4) else if e == 2 then 4 else if e == 0 then 5 else 6

/-- The completion finding of an agent. -/
def accOk (acc : UInt64) : Bool := acc == 1 || acc == 3 || acc == 4 || acc == 5 || acc == 6

/-- The words of a supervisor. -/
def supervisorOk (start ninety enrolled status time now : UInt64) : Bool :=
  start ≤ ninety && enrolled ≤ 3 && actOk status time now

/-- The provision of (e)(1) for one supervisor. -/
def provision (start ninety enrolled status time now : UInt64) : UInt64 :=
  if status == 2 then
    (if time ≤ start then 1 else if ninety < time then 4 else enrolledAs enrolled true 1)
  else if status == 1 then
    (if now ≤ start then 2 else if ninety < now then 4 else enrolledAs enrolled true 2)
  else if status == 0 then 5
  else 6

/-- What one supervisor contributes to the agent's completion finding. -/
def completes (start ninety enrolled status now : UInt64) : UInt64 :=
  if status == 2 then 1
  else if status == 1 then
    (if start < now && now ≤ ninety then enrolledAs enrolled true 3 else 4)
  else if status == 0 then 5
  else 6

/-- One designated supervisor: the provision finding and the agent's completion finding. -/
def supervisor (acc start ninety enrolled status time now : UInt64) : UInt64 × UInt64 :=
  if accOk acc && supervisorOk start ninety enrolled status time now then
    (provision start ninety enrolled status time now,
      better acc (completes start ninety enrolled status now))
  else (7, 7)

/-! Incidents. -/

/-- The words of an incident. -/
def incidentOk (excepted correctable cDeadline cStatus cTime nDeadline nStatus nTime now : UInt64) :
    Bool :=
  excepted ≤ 1 && correctable ≤ 3 && actOk cStatus cTime now && actOk nStatus nTime now &&
    (excepted == 0 || (cDeadline == 0 && cStatus == 0)) &&
    (correctable != 1 || (nDeadline == 0 && nStatus == 0))

/-- One incident: the corrective finding and the notice finding. -/
def incident (excepted correctable cDeadline cStatus cTime nDeadline nStatus nTime now : UInt64) :
    UInt64 × UInt64 :=
  if incidentOk excepted correctable cDeadline cStatus cTime nDeadline nStatus nTime now then
    let n := due nDeadline nStatus nTime now
    (if excepted == 1 then 0 else due cDeadline cStatus cTime now,
      if correctable == 1 then 0 else if correctable == 2 then n
      else if correctable == 0 then (if n == 1 then 1 else 5)
      else (if n == 1 then 1 else 6))
  else (7, 7)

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

def Act.time : Act → UInt64
  | .done t => t
  | _ => 0

def Finding.code : Finding → UInt64
  | .notApplicable => 0
  | .met => 1
  | .pending => 2
  | .enrolledOnly => 3
  | .failed => 4
  | .unknown => 5
  | .inconsistent => 6

def Facts.bits (f : Facts) : UInt64 :=
  (if f.cargo then 1 else 0) + (if f.fuel then 2 else 0) + (if f.holderAgent then 4 else 0) +
    (if f.otherAgents then 8 else 0)

def Duty.code : Duty → UInt64
  | .inspection => 1
  | .confirmation => 2
  | .supervisorRecurrent => 3
  | .employeeInitial => 4
  | .employeeRecurrent => 5

def Kept.code : Kept → UInt64
  | .inspection => 1
  | .confirmation => 2

def Holding.status : Holding → UInt64
  | .unknown => 0
  | .held => 1
  | .disposed _ => 2
  | .inconsistent => 3

def Holding.time : Holding → UInt64
  | .disposed t => t
  | _ => 0

/-- The words of a chain state: expected start, whether it is known, and the worst finding. -/
def Chain.words (c : Chain) : UInt64 × UInt64 × UInt64 :=
  (c.expect.getD 0, if c.expect.isSome then 1 else 0, (c.worst.map Finding.code).getD 0)

/-- The words of a program in host order. -/
def Program.words (p : Program) : List UInt64 :=
  [p.facts.bits, p.cargo.procedures.code, p.cargo.personnel.code, p.cargo.assurance.code,
    p.cargo.storage.code, p.standards.authorized.code, p.standards.facilities.code,
    p.standards.procedures.code, p.standards.training.code, p.standards.bonding.code,
    p.standards.publicProtection.code, p.standards.storageAccess.code, p.standards.farms.code,
    p.standards.mobile.code, p.standards.fuelerTraining.code, p.standards.fireCode.code,
    p.agents.holder.code, p.agents.others.code, p.agents.surveillance.code]

/-- The words of an interval in host order. -/
def Interval.words (i : Interval) : List UInt64 :=
  [i.duty.code, i.start, i.deadline, i.act.status, i.act.time, i.trainer.code]

/-- The words of a record in host order. -/
def Record.words (r : Record) : List UInt64 :=
  [r.kind.code, r.keep, r.holding.status, r.holding.time]

/-- The words of a supervisor in host order. -/
def Supervisor.words (s : Supervisor) : List UInt64 :=
  [s.start, s.ninety, s.enrolled.code, s.act.status, s.act.time]

/-- The words of an incident in host order. -/
def Incident.words (g : Incident) : List UInt64 :=
  [if g.excepted then 1 else 0, g.correctable.code, g.corrective.deadline,
    g.corrective.act.status, g.corrective.act.time, g.notice.deadline, g.notice.act.status,
    g.notice.act.time]

/-- The call of a program row. -/
def Program.call (p : Program) : UInt64 × UInt64 :=
  program p.facts.bits p.cargo.procedures.code p.cargo.personnel.code p.cargo.assurance.code
    p.cargo.storage.code p.standards.authorized.code p.standards.facilities.code
    p.standards.procedures.code p.standards.training.code p.standards.bonding.code
    p.standards.publicProtection.code p.standards.storageAccess.code p.standards.farms.code
    p.standards.mobile.code p.standards.fuelerTraining.code p.standards.fireCode.code
    p.agents.holder.code p.agents.others.code p.agents.surveillance.code

/-- The findings word that the specification gives a program. -/
def Program.findings (p : Program) : UInt64 :=
  (p.finding .cargoProcedures).code + 8 * (p.finding .cargoPersonnel).code +
    64 * (p.finding .shipperAssurance).code + 512 * (p.finding .cargoStorage).code +
    4096 * (p.finding .standardsAuthorized).code + 32768 * (p.finding .coversFacilities).code +
    262144 * (p.finding .coversProcedures).code + 2097152 * (p.finding .coversTraining).code +
    16777216 * (p.finding .bonding).code + 134217728 * (p.finding .publicProtection).code +
    1073741824 * (p.finding .storageAccess).code +
    8589934592 * (p.finding .farmFireSafety).code +
    68719476736 * (p.finding .mobileFireSafety).code +
    549755813888 * (p.finding .fuelerTraining).code +
    4398046511104 * (p.finding .fireCode).code +
    35184372088832 * (p.finding .holderCompliance).code +
    281474976710656 * (p.finding .agentRequirement).code +
    2251799813685248 * (p.finding .surveillance).code

/-- The summary word that the specification gives a program. -/
def Program.summary (p : Program) : UInt64 :=
  (if p.Failed then 1 else 0) + (if p.Unknown then 2 else 0) + (if p.Inconsistent then 4 else 0) +
    (if p.AllMet then 8 else 0)

/-- The call of an interval from a chain state. -/
def Interval.call (i : Interval) (c : Chain) (now : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  interval c.words.1 c.words.2.1 c.words.2.2 i.duty.code i.start i.deadline i.act.status i.act.time
    i.trainer.code now

/-- The call of a record. -/
def Record.call (r : Record) (now : UInt64) : UInt64 :=
  record r.kind.code r.keep r.holding.status r.holding.time now

/-- The call of a supervisor after the completion finding `acc`. -/
def Supervisor.call (s : Supervisor) (acc : Finding) (now : UInt64) : UInt64 × UInt64 :=
  supervisor acc.code s.start s.ninety s.enrolled.code s.act.status s.act.time now

/-- The call of an incident. -/
def Incident.call (g : Incident) (now : UInt64) : UInt64 × UInt64 :=
  incident (if g.excepted then 1 else 0) g.correctable.code g.corrective.deadline
    g.corrective.act.status g.corrective.act.time g.notice.deadline g.notice.act.status
    g.notice.act.time now

end Demos.ATC.Fuel
