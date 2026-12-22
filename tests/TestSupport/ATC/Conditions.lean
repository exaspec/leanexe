module

public import Demos.ATC.ConditionsHost

@[expose] public section

/-! Cases of the conditions export.  A reference host keeps the event history and lists of the
words that it stored, draws every call's identity word from one counter, and makes the calls of
`Demos.ATC.Conditions.Host.apply`: a change calls `condition`, then `disturb` for each stored row
of the condition when the reply's last word is 1, and `pilot` with tag 7 for each stored request
bound to the condition.  Each expected reply comes from the Lean word functions.  The host checks
every reply against the specification's predicates decided on the history, and after every event
it checks the stored words that `TestHost.check` lists against the specification's predicates and
all stored words against the checker's run.  Each scenario also states its intended
answers.  Raw sweeps cover invalid flag, outcome, and stage words, tags outside each export's
range, and words at the top of the range, against the checker's steps on the decoded words. -/

namespace TestSupport.ATC.Conditions

open Demos.ATC.Conditions

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def line (name : String) (ws res : List UInt64) : String :=
  let types := ",".intercalate (List.replicate res.length "i64")
  s!"atcConditions|{name}|list:{types}|{args ws}|{" ".intercalate (res.map toString)}|0|0"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def lookup {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) : Option β :=
  (l.find? (·.1 = k)).map (·.2)

def store {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) (v : β) : List (α × β) :=
  if l.any (·.1 = k) then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]

/-- The status that the specification gives a row, and whether exactly one status holds. -/
def specStatus (h : List (Event UInt64)) (ρ : Row UInt64) (t : UInt64) : Option Status :=
  match [Status.met, .failed, .pending, .unknown, .inconsistent].filter
      (fun st => decide (Holds h ρ t st)) with
  | [st] => some st
  | _ => none

def specAdvisory (h : List (Event UInt64)) (a : Advisory UInt64) (t : UInt64) :
    Option AdvisoryStatus :=
  match [AdvisoryStatus.closed, .due, .overdue, .timely, .late].filter
      (fun st => decide (AdvisoryHolds h a t st)) with
  | [st] => some st
  | _ => none

def specDecision (h : List (Event UInt64)) (a : Authorization UInt64) (t : UInt64) :
    Option Decision :=
  match [Decision.eligible, .refused, .withheld].filter (fun d => decide (Decides h a t d)) with
  | [d] => some d
  | _ => none

/-- The next identity word of the counter. -/
def fresh (ids : IO.Ref UInt64) : IO UInt64 := ids.modifyGet fun n => (n, n + 1)

/-- The reference host. -/
structure TestHost where
  ids : IO.Ref UInt64
  history : List (Event UInt64)
  conds : List (UInt64 × CondWords)
  rows : List (Row UInt64 × RowWords)
  notices : List (Notice UInt64 × NoticeWords)
  advisories : List (Advisory UInt64 × AdvisoryWords)
  pilots : List (Request UInt64 × PilotWords)

def TestHost.new (ids : IO.Ref UInt64) : TestHost := ⟨ids, [], [], [], [], [], []⟩

def TestHost.fresh (h : TestHost) : IO UInt64 := Conditions.fresh h.ids

def TestHost.cond (h : TestHost) (c : UInt64) : CondWords := (lookup h.conds c).getD ⟨0, 0, 0, 0⟩

def TestHost.row (h : TestHost) (ρ : Row UInt64) : RowWords :=
  (lookup h.rows ρ).getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, (h.cond ρ.condition).ever⟩

def TestHost.notice (h : TestHost) (n : Notice UInt64) : NoticeWords :=
  (lookup h.notices n).getD ⟨0, 0, 0, 0, 0, 0⟩

def TestHost.advisory (h : TestHost) (a : Advisory UInt64) : AdvisoryWords :=
  (lookup h.advisories a).getD ⟨0, 0, 0⟩

def TestHost.pilot (h : TestHost) (p : Request UInt64) : PilotWords :=
  (lookup h.pilots p).getD ⟨0, 0, 0, 0⟩

/-! Calls.  Each prints its line and checks the echoed identity word. -/

def callCondition (id tag : UInt64) (w : CondWords) (v : UInt64) : IO CondReply := do
  let r := condition id tag w v
  IO.println (line "condition" ([id, tag] ++ w.list ++ [v]) r.list)
  require (r.id == id) s!"condition: identity {r.id}, sent {id}"
  return r

def callReport (id : UInt64) (c : CondWords) (s : RowWords) (x : ReportWords) : IO RowReply := do
  let r := report id c s x
  IO.println (line "report" ([id] ++ c.list ++ s.list ++ x.list) r.list)
  require (r.id == id) s!"report: identity {r.id}, sent {id}"
  return r

def callDisturb (id : UInt64) (s : RowWords) : IO RowReply := do
  let r := disturb id s
  IO.println (line "disturb" ([id] ++ s.list) r.list)
  require (r.id == id) s!"disturb: identity {r.id}, sent {id}"
  return r

def callStatus (id : UInt64) (c : CondWords) (s : RowWords) (t : UInt64) : IO StatusReply := do
  let r := status id c s t
  IO.println (line "status" ([id] ++ c.list ++ s.list ++ [t]) r.list)
  require (r.id == id) s!"status: identity {r.id}, sent {id}"
  return r

def callNotice (id : UInt64) (w : NoticeWords) (au mi tag : UInt64) : IO NoticeReply := do
  let r := notice id w au mi tag
  IO.println (line "notice" ([id] ++ w.list ++ [au, mi, tag]) r.list)
  require (r.id == id) s!"notice: identity {r.id}, sent {id}"
  return r

def callAdvisory (id : UInt64) (w : AdvisoryWords) (deadline tag x : UInt64) :
    IO AdvisoryReply := do
  let r := advisory id w deadline tag x
  IO.println (line "advisory" ([id] ++ w.list ++ [deadline, tag, x]) r.list)
  require (r.id == id) s!"advisory: identity {r.id}, sent {id}"
  return r

def callPilot (id : UInt64) (w : PilotWords) (d tag : UInt64) : IO PilotReply := do
  let r := pilot id w d tag
  IO.println (line "pilot" ([id] ++ w.list ++ [d, tag]) r.list)
  require (r.id == id) s!"pilot: identity {r.id}, sent {id}"
  return r

def callDecision (id acc st : UInt64) : IO UInt64 := do
  let r := decision id acc st
  IO.println (line "decision" [id, acc, st] [r.1, r.2])
  require (r.1 == id) s!"decision: identity {r.1}, sent {id}"
  return r.2

/-! Checks against the specification and the checker. -/

def pilotFlags (r : PilotReply) : List UInt64 := [r.inform, r.deny, r.may, r.improper, r.ownRisk]

def noticeFlags (r : NoticeReply) : List UInt64 := [r.copy, r.confirm, r.relay, r.notam]

def flagOf (p : Prop) [Decidable p] : UInt64 := if p then 1 else 0

/-- The issue times of an advisory's steps. -/
def issueTimes (a : Advisory UInt64) (h : List (Event UInt64)) : List UInt64 :=
  (advisorySteps a h).filterMap fun
    | .issued x => some x
    | .opened => none

/-- Every stored word is valid and decodes to the checker's state after the history, and so do
the words of the rows `probe`, stored or not.  The words with a meaning in the specification
agree with it: a condition's version, `pending`, and `disordered`; a row's revision, the greatest
of its reports, and `unsettled`; each notice flag; an advisory's flags and earliest issue time;
and a request's stage, the number of steps of the order reached in its current exchange, and its
`improper` and `ownRisk` flags. -/
def TestHost.check (h : TestHost) (probe : List (Row UInt64)) : IO Unit := do
  let g := h.history
  let b := run g
  for (c, w) in h.conds do
    require (condValid w && w.state == b.conditions c) s!"condition {c}: words {repr w}"
    require (w.version == version g c && w.pending == flagOf (¬ Recovered g c) &&
        w.disordered == flagOf (Disordered g c))
      s!"condition {c}: words {repr w} disagree with the specification"
  for ρ in h.rows.map (·.1) ++ probe do
    let s := h.row ρ
    require (rowValid s && s.state == b.rows ρ) s!"row {repr ρ}: words {repr s}"
    require (s.revision == greatest ((reportsOf ρ g).map (·.revision)) &&
        s.unsettled == flagOf (Unsettled g ρ))
      s!"row {repr ρ}: words {repr s} disagree with the specification"
  for (n, w) in h.notices do
    require (noticeValid w && w.state == b.notices n) s!"notice {repr n}: words {repr w}"
    let steps := noticeSteps n g
    require (w.received == flagOf (NoticeStep.received ∈ steps) &&
        w.copied == flagOf (List.Sublist [.received, .copied] steps) &&
        w.confirmed == flagOf (List.Sublist [.received, .confirmed] steps) &&
        w.relayed == flagOf (List.Sublist [.received, .relayed] steps) &&
        w.unreachable == flagOf (List.Sublist [.received, .unreachable] steps) &&
        w.notam == flagOf (List.Sublist [.received, .unreachable, .notam] steps))
      s!"notice {repr n}: words {repr w} disagree with the specification"
  for (a, w) in h.advisories do
    require (advisoryValid w && w.state == b.advisories a) s!"advisory {repr a}: words {repr w}"
    let times := (issueTimes a g).filter fun x => decide (IssuedAt g a x)
    require (w.opened == flagOf (AdvisoryStep.opened ∈ advisorySteps a g) &&
        w.issued == flagOf (times ≠ []) &&
        (w.issued == 0 || (times.contains w.earliest && times.all (w.earliest ≤ ·))))
      s!"advisory {repr a}: words {repr w} disagree with the specification"
  for (p, w) in h.pilots do
    require (pilotValid w && w.state == b.pilots p) s!"request {repr p}: words {repr w}"
    let stage := (List.range 8).all fun k =>
      decide (Current g p (Reached k)) == decide (k ≤ w.stage.toNat)
    require (stage && w.improper == flagOf (Improper g p) && w.ownRisk == flagOf (OwnRisk g p))
      s!"request {repr p}: words {repr w} disagree with the specification"

/-- The calls of one event, which must return code 0 and the specification's flags. -/
def TestHost.event (h : TestHost) (e : Event UInt64) (probe : List (Row UInt64) := []) :
    IO TestHost := do
  let after := h.history ++ [e]
  let next ← match e with
    | .change c v => do
      let r ← callCondition (← h.fresh) 0 (h.cond c) v
      require (r.code == 0 && r.disturb == ind (v ≤ version h.history c))
        s!"change {c} to {v}: {repr r}"
      let mut rows := h.rows
      if r.disturb == 1 then
        for (σ, s) in h.rows do
          if σ.condition == c then
            let d ← callDisturb (← h.fresh) s
            require (d.code == 0) s!"disturb {repr σ}: {repr d}"
            rows := store rows σ d.words
      let mut pilots := h.pilots
      for (q, w) in h.pilots do
        if q.condition == c then
          let p ← callPilot (← h.fresh) w r.words.disordered 7
          require (p.code == 0 && pilotFlags p == pilotDuties after q)
            s!"restart {repr q}: {repr p}"
          pilots := store pilots q p.words
      pure { h with conds := store h.conds c r.words, rows, pilots }
    | .recover c v => do
      let r ← callCondition (← h.fresh) 1 (h.cond c) v
      require (r.code == 0 && r.disturb == 0) s!"recover {c} at {v}: {repr r}"
      pure { h with conds := store h.conds c r.words }
    | .report ρ x => do
      let r ← callReport (← h.fresh) (h.cond ρ.condition) (h.row ρ) (reportWords x)
      require (r.code == 0) s!"report {repr ρ}: {repr r}"
      pure { h with rows := store h.rows ρ r.words }
    | .query ρ t => do
      let r ← callStatus (← h.fresh) (h.cond ρ.condition) (h.row ρ) t
      require (r.code == 0 && some r.status == (specStatus h.history ρ t).map Status.code)
        s!"query {repr ρ} at {t}: {repr r}"
      pure h
    | .notice n s => do
      let r ← callNotice (← h.fresh) (h.notice n) (bit n.authoritative) (bit n.military)
        (noticeTag s)
      require (r.code == 0 && noticeFlags r == noticeDuties after n) s!"notice {repr n}: {repr r}"
      pure { h with notices := store h.notices n r.words }
    | .advisory a s => do
      let r ← callAdvisory (← h.fresh) (h.advisory a) a.deadline (advisoryTag s).1
        (advisoryTag s).2
      require (r.code == 0 && r.status == 0) s!"advisory {repr a}: {repr r}"
      pure { h with advisories := store h.advisories a r.words }
    | .pilot p s => do
      let r ← callPilot (← h.fresh) (h.pilot p) (h.cond p.condition).disordered (pilotTag s)
      require (r.code == 0 && pilotFlags r == pilotDuties after p) s!"pilot {repr p}: {repr r}"
      pure { h with pilots := store h.pilots p r.words }
  let next := { next with history := after }
  next.check probe
  return next

def TestHost.events (h : TestHost) (es : List (Event UInt64)) (probe : List (Row UInt64) := []) :
    IO TestHost :=
  es.foldlM (fun h e => h.event e probe) h

/-- A query of a row's status, which must be the specification's and the intended one. -/
def TestHost.status (h : TestHost) (ρ : Row UInt64) (t : UInt64) (intended : Status) :
    IO TestHost := do
  let h ← h.event (.query ρ t)
  require (specStatus (h.history.dropLast) ρ t == some intended)
    s!"row {repr ρ} at {t}: the specification's status is not {repr intended}"
  return h

def TestHost.duties (h : TestHost) (n : Notice UInt64) (intended : List UInt64) :
    IO TestHost := do
  let r ← callNotice (← h.fresh) (h.notice n) (bit n.authoritative) (bit n.military) 6
  require (r.code == 0 && r.words == h.notice n && noticeFlags r == noticeDuties h.history n)
    s!"duties of {repr n}: {repr r}"
  require (noticeFlags r == intended) s!"duties of {repr n}: {noticeFlags r}, intended {intended}"
  return h

def TestHost.advisoryStatus (h : TestHost) (a : Advisory UInt64) (t : UInt64)
    (intended : AdvisoryStatus) : IO TestHost := do
  let r ← callAdvisory (← h.fresh) (h.advisory a) a.deadline 2 t
  require (r.code == 0 && r.words == h.advisory a &&
      some r.status == (specAdvisory h.history a t).map advisoryCodeOf)
    s!"advisory {repr a} at {t}: {repr r}"
  require (r.status == advisoryCodeOf intended) s!"advisory {repr a} at {t}: status {r.status}"
  return h

def TestHost.pilotStatus (h : TestHost) (p : Request UInt64) (intended : List UInt64) :
    IO TestHost := do
  let r ← callPilot (← h.fresh) (h.pilot p) (h.cond p.condition).disordered 8
  require (r.code == 0 && r.words == h.pilot p && pilotFlags r == pilotDuties h.history p)
    s!"request {repr p}: {repr r}"
  require (pilotFlags r == intended) s!"request {repr p}: {pilotFlags r}, intended {intended}"
  return h

/-- The status of each required row, then `decision` over the status words from 1. -/
def TestHost.authorize (h : TestHost) (a : Authorization UInt64) (t : UInt64)
    (intended : Decision) : IO TestHost := do
  let mut acc : UInt64 := 1
  for ρ in a.required do
    let r ← callStatus (← h.fresh) (h.cond ρ.condition) (h.row ρ) t
    require (r.code == 0 && some r.status == (specStatus h.history ρ t).map Status.code)
      s!"authorization row {repr ρ} at {t}: {repr r}"
    acc ← callDecision (← h.fresh) acc r.status
  require (some acc == (specDecision h.history a t).map decisionCode)
    s!"authorization at {t}: decision {acc}"
  require (acc == decisionCode intended) s!"authorization at {t}: decision {acc}, intended"
  return h

/-! A winter airport.  Runway 4L closes for snow removal and reopens; operations on 4L,
the active runway configuration, surveillance, and the dependency of the pilot requests for 4L
are conditions 1 to 4, and every material change of 4L also changes condition 4. -/

def operations : UInt64 := 1
def configuration : UInt64 := 2
def surveillance : UInt64 := 3
def dependency : UInt64 := 4

def usable : Row UInt64 := ⟨10, operations⟩
def vehicles : Row UInt64 := ⟨11, operations⟩
def braking : Row UInt64 := ⟨12, configuration⟩
def position : Row UInt64 := ⟨13, surveillance⟩
def takeoff : Authorization UInt64 := ⟨position, [usable, vehicles, braking]⟩
def closure : Notice UInt64 := ⟨20, true, false⟩
def brakingNotice : Notice UInt64 := ⟨21, false, false⟩
def brakingAdvisory : Advisory UInt64 := ⟨30, 1300⟩
def earlyAdvisory : Advisory UInt64 := ⟨31, 1300⟩
def first : Request UInt64 := ⟨40, dependency⟩
def second : Request UInt64 := ⟨41, dependency⟩

def probe : List (Row UInt64) := [usable, vehicles, braking, position, ⟨14, surveillance⟩]

def exchange (p : Request UInt64) (steps : List PilotStep) : List (Event UInt64) :=
  steps.map (Event.pilot p)

def snow (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).events (probe := probe)
    [.report braking ⟨1, 0, .positive, 1100, 1300, 1100⟩,
     .report vehicles ⟨1, 0, .positive, 1000, 2000, 1000⟩,
     .report position ⟨1, 0, .positive, 1100, 1500, 1100⟩,
     .report usable ⟨1, 0, .positive, 600, 1159, 600⟩]
  let h ← h.authorize takeoff 1150 .eligible
  -- Closure for snow removal: no evidence for the closed state yet, then its recovery.
  let h ← h.events (probe := probe) [.change operations 1, .change dependency 1]
  let h ← h.status usable 1205 .unknown
  let h ← h.event (.recover operations 1) probe
  let h ← h.status usable 1205 .pending
  let h ← h.events (probe := probe)
    [.report usable ⟨2, 1, .negative, 1200, 2000, 1200⟩,
     .report vehicles ⟨2, 1, .negative, 1200, 2000, 1200⟩,
     .notice closure .received, .notice closure .copied]
  let h ← h.status usable 1210 .failed
  let h ← h.authorize takeoff 1210 .refused
  let h ← h.duties closure [0, 0, 1, 0]
  -- The first pilot's exchange reaches the judgment and is advised at own risk.
  let h ← h.events (probe := probe) (exchange first [.requested])
  let h ← h.pilotStatus first [1, 0, 0, 0, 0]
  let h ← h.events (probe := probe) (exchange first [.informed, .persisted])
  let h ← h.pilotStatus first [0, 1, 0, 0, 0]
  let h ← h.events (probe := probe) (exchange first [.denied, .insisted, .judged])
  let h ← h.pilotStatus first [0, 0, 1, 0, 0]
  let h ← h.events (probe := probe) (exchange first [.advised])
  let h ← h.pilotStatus first [0, 0, 1, 0, 1]
  -- The second pilot requests; an advisory before the judgment is improper.
  let h ← h.events (probe := probe) (exchange second [.requested, .advised])
  let h ← h.pilotStatus second [1, 0, 0, 1, 0]
  -- Braking: a pilot reports poor braking and the tower cannot reach management.
  let h ← h.events (probe := probe)
    [.notice brakingNotice .received, .advisory brakingAdvisory .opened,
     .notice brakingNotice .unreachable]
  let h ← h.duties brakingNotice [1, 1, 1, 1]
  let h ← h.advisoryStatus brakingAdvisory 1250 .due
  let h ← h.advisoryStatus brakingAdvisory 1310 .overdue
  let h ← h.events (probe := probe)
    [.notice brakingNotice .copied, .notice brakingNotice .notam,
     .advisory brakingAdvisory (.issued 1320)]
  let h ← h.advisoryStatus brakingAdvisory 1330 .late
  -- Reopening: both requests restart with their requests standing; duties remain.
  let h ← h.events (probe := probe) [.change operations 2, .change dependency 2]
  let h ← h.pilotStatus first [1, 0, 0, 0, 1]
  let h ← h.pilotStatus second [1, 0, 0, 1, 0]
  let h ← h.status usable 1405 .unknown
  let h ← h.event (.recover operations 2) probe
  let h ← h.status usable 1405 .pending
  let h ← h.event (.report usable ⟨3, 2, .positive, 1400, 1800, 1400⟩) probe
  let h ← h.status usable 1410 .met
  let h ← h.status vehicles 1410 .pending
  let h ← h.status braking 1410 .unknown
  let h ← h.authorize takeoff 1410 .withheld
  let h ← h.duties closure [0, 0, 1, 0]
  let h ← h.duties brakingNotice [0, 1, 1, 0]
  let h ← h.advisoryStatus brakingAdvisory 1410 .late
  let h ← h.events (probe := probe)
    [.report vehicles ⟨3, 2, .positive, 1405, 2000, 1405⟩,
     .report braking ⟨4, 0, .positive, 1405, 1600, 1405⟩]
  let h ← h.authorize takeoff 1410 .eligible
  -- A new exchange of the second pilot, then a reclosing of 4L.
  let h ← h.events (probe := probe)
    (exchange second [.informed, .persisted, .denied, .insisted, .judged])
  let h ← h.pilotStatus second [0, 0, 1, 1, 0]
  let h ← h.events (probe := probe) [.change operations 3, .change dependency 3]
  let h ← h.pilotStatus second [1, 0, 0, 1, 0]
  let h ← h.status usable 1420 .unknown
  let h ← h.authorize takeoff 1420 .withheld
  let h ← h.duties brakingNotice [0, 1, 1, 0]
  -- The reclosed state is recovered and reported unusable, and the second pilot completes
  -- another exchange.
  let h ← h.events (probe := probe)
    [.recover operations 3, .report usable ⟨4, 3, .negative, 1430, 1800, 1430⟩]
  let h ← h.events (probe := probe)
    (exchange second [.informed, .persisted, .denied, .insisted, .judged])
  let h ← h.pilotStatus second [0, 0, 1, 1, 0]
  -- A change of the active configuration restarts the exchanges and withdraws braking.
  let h ← h.events (probe := probe) [.change configuration 1, .change dependency 4]
  let h ← h.pilotStatus second [1, 0, 0, 1, 0]
  let h ← h.status braking 1440 .unknown
  let h ← h.status usable 1440 .failed
  discard <| h.authorize takeoff 1440 .refused

/-- Unknown against inconsistent: a report before its receipt or outside its lifetime is
unknown; a change that does not raise the version is inconsistent until a greater version, its
recovery, and a fresh report; a row first reported after such a change starts unsettled. -/
def findings (ids : IO.Ref UInt64) : IO Unit := do
  let other : Row UInt64 := ⟨14, surveillance⟩
  let h ← (TestHost.new ids).events (probe := probe)
    [.change surveillance 1, .recover surveillance 1,
     .report position ⟨1, 1, .positive, 1100, 1200, 1150⟩]
  let h ← h.status position 1120 .unknown
  let h ← h.status position 1160 .met
  let h ← h.status position 1230 .unknown
  let h ← h.status other 1160 .pending
  -- A delayed change: version 1 again.
  let h ← h.event (.change surveillance 1) probe
  let h ← h.status position 1160 .inconsistent
  let h ← h.status other 1160 .inconsistent
  let h ← h.event (.change surveillance 2) probe
  let h ← h.status position 1160 .inconsistent
  let h ← h.event (.recover surveillance 2) probe
  let h ← h.status position 1160 .inconsistent
  let h ← h.event (.report position ⟨2, 2, .positive, 1150, 1300, 1150⟩) probe
  let h ← h.status position 1160 .met
  let h ← h.status other 1160 .inconsistent
  let h ← h.event (.report other ⟨1, 2, .negative, 1150, 1300, 1150⟩) probe
  let h ← h.status other 1160 .failed
  -- A stale revision is ignored, and the same revision with other contents conflicts.
  let h ← h.event (.report position ⟨1, 2, .negative, 1150, 1300, 1150⟩) probe
  let h ← h.status position 1160 .met
  let h ← h.event (.report position ⟨2, 2, .negative, 1150, 1300, 1150⟩) probe
  let h ← h.status position 1160 .inconsistent
  -- A later revision clears the conflict; a report naming a version not yet announced is
  -- inconsistent; an empty lifetime is inconsistent.
  let h ← h.event (.report position ⟨3, 2, .positive, 1150, 1300, 1155⟩) probe
  let h ← h.status position 1160 .met
  let h ← h.event (.report position ⟨4, 5, .positive, 1150, 1300, 1155⟩) probe
  let h ← h.status position 1160 .inconsistent
  let h ← h.event (.report position ⟨5, 2, .positive, 1300, 1150, 1155⟩) probe
  discard <| h.status position 1160 .inconsistent

/-- A delayed change of a request's dependency to a lower version restarts the exchange and leaves
the dependency disordered: a full new exchange permits no advisory, and the advisory that follows
is improper.
A change to a greater version restarts the exchange again, and after another full exchange the
pilot may be advised at own risk although no recovery of the dependency was observed. -/
def disorder (ids : IO.Ref UInt64) : IO Unit := do
  let full : List PilotStep := [.informed, .persisted, .denied, .insisted, .judged]
  let h ← (TestHost.new ids).events (probe := probe)
    [.change operations 1, .change dependency 2, .recover operations 1,
     .report usable ⟨1, 1, .negative, 1200, 2000, 1200⟩]
  let h ← h.events (probe := probe) (exchange first (.requested :: full))
  let h ← h.pilotStatus first [0, 0, 1, 0, 0]
  let h ← h.event (.change dependency 1) probe
  let h ← h.pilotStatus first [1, 0, 0, 0, 0]
  let h ← h.events (probe := probe) (exchange first full)
  let h ← h.pilotStatus first [0, 0, 0, 0, 0]
  let h ← h.event (.pilot first .advised) probe
  let h ← h.pilotStatus first [0, 0, 0, 1, 0]
  let h ← h.event (.change dependency 3) probe
  let h ← h.pilotStatus first [1, 0, 0, 1, 0]
  let h ← h.events (probe := probe) (exchange first full)
  let h ← h.pilotStatus first [0, 0, 1, 1, 0]
  let h ← h.event (.pilot first .advised) probe
  let h ← h.pilotStatus first [0, 0, 1, 1, 1]
  discard <| h.status usable 1210 .failed

/-- The reply to an advisory step, its acknowledgment, carries status 0, which `TestHost.event`
checks; a query of a timely advisory returns 4. -/
def advisories (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).advisoryStatus earlyAdvisory 1200 .closed
  let h ← h.event (.advisory earlyAdvisory (.issued 1210))
  let h ← h.advisoryStatus earlyAdvisory 1220 .closed
  let h ← h.event (.advisory earlyAdvisory .opened)
  let h ← h.advisoryStatus earlyAdvisory 1220 .due
  let h ← h.event (.advisory earlyAdvisory (.issued 1250))
  let h ← h.advisoryStatus earlyAdvisory 1240 .due
  let h ← h.advisoryStatus earlyAdvisory 1255 .timely
  let h ← h.event (.advisory earlyAdvisory (.issued 1240))
  let h ← h.advisoryStatus earlyAdvisory 1245 .timely
  discard <| h.advisoryStatus earlyAdvisory 1400 .timely

/-! Raw words. -/

def flags : List UInt64 := [0, 1, 2, top]

def condSample : List CondWords := Id.run do
  let mut out := []
  for version in [0, 5, top] do
    for p in flags do
      for d in flags do
        for e in flags do
          out := out ++ [⟨version, p, d, e⟩]
  return out

def sweepCondition (ids : IO.Ref UInt64) : IO Unit := do
  for w in condSample do
    for v in [0, 4, 5, 6, top] do
      for tag in [0, 1, 2, 7, top] do
        let id ← fresh ids
        let r ← callCondition id tag w v
        if !condValid w then
          require (r == ⟨id, 2, w, 0⟩) s!"condition {repr w} tag {tag}: {repr r}"
        else if 1 < tag then
          require (r == ⟨id, 1, w, 0⟩) s!"condition {repr w} tag {tag}: {repr r}"
        else
          let expected := if tag == 0 then w.state.change v else w.state.recover v
          let ever : UInt64 := if tag == 0 && v ≤ w.version then 1 else w.ever
          let dist : UInt64 := if tag == 0 && v ≤ w.version then 1 else 0
          require (r.code == 0 && condValid r.words && r.words.state == expected &&
              r.words.ever == ever && r.disturb == dist)
            s!"condition {repr w} tag {tag} version {v}: {repr r}"

def rowSample : List RowWords :=
  [⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩,
   ⟨3, 2, 1, 1400, 1800, 1400, 0, 0, 1, 0⟩, ⟨3, 2, 2, 1400, 1800, 1400, 1, 0, 1, 0⟩,
   ⟨3, 2, 0, 1400, 1800, 1400, 0, 1, 0, 1⟩, ⟨3, 1, 1, 1400, 1800, 1400, 0, 0, 1, 0⟩,
   ⟨3, 2, 1, 1800, 1400, 1400, 0, 0, 1, 0⟩, ⟨top, top, 1, 0, top, 0, 0, 0, 1, 0⟩,
   ⟨3, 2, 3, 1400, 1800, 1400, 0, 0, 1, 0⟩, ⟨3, 2, top, 1400, 1800, 1400, 0, 0, 1, 0⟩,
   ⟨3, 2, 1, 1400, 1800, 1400, 2, 0, 1, 0⟩, ⟨3, 2, 1, 1400, 1800, 1400, 0, 2, 1, 0⟩,
   ⟨3, 2, 1, 1400, 1800, 1400, 0, 0, 2, 0⟩, ⟨3, 2, 1, 1400, 1800, 1400, 0, 0, 1, top⟩]

def reportSample : List ReportWords :=
  [⟨0, 2, 1, 1400, 1800, 1400⟩, ⟨2, 2, 1, 1400, 1800, 1400⟩, ⟨3, 2, 1, 1400, 1800, 1400⟩,
   ⟨3, 2, 2, 1400, 1800, 1400⟩, ⟨3, 2, 1, 1400, 1900, 1400⟩, ⟨3, 2, 1, 1400, 1800, 1500⟩,
   ⟨4, 2, 2, 1400, 1800, 1410⟩, ⟨4, 3, 1, 1400, 1800, 1410⟩, ⟨4, 1, 0, 1400, 1800, 1410⟩,
   ⟨top, 2, 1, 0, top, 0⟩, ⟨4, 2, 3, 1400, 1800, 1410⟩, ⟨4, 2, top, 1400, 1800, 1410⟩]

def condRows : List CondWords :=
  [⟨2, 0, 0, 0⟩, ⟨2, 1, 0, 0⟩, ⟨2, 0, 1, 1⟩, ⟨1, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨2, 2, 0, 0⟩,
   ⟨2, 0, top, 0⟩, ⟨2, 0, 0, 2⟩]

def sweepRows (ids : IO.Ref UInt64) : IO Unit := do
  for c in condRows do
    for s in rowSample do
      for x in reportSample do
        let id ← fresh ids
        let r ← callReport id c s x
        if condValid c && rowValid s && decide (x.outcome ≤ 2) then
          require (r.code == 0 && rowValid r.words &&
              r.words.state == s.state.step c.state x.report)
            s!"report {repr c} {repr s} {repr x}: {repr r}"
        else
          require (r == ⟨id, 2, s⟩) s!"report {repr c} {repr s} {repr x}: {repr r}"
      for t in [0, 1399, 1400, 1600, 1800, 1801, top] do
        let id ← fresh ids
        let r ← callStatus id c s t
        if condValid c && rowValid s then
          require (r == ⟨id, 0, (s.state.status c.state t).code⟩) s!"status {repr s} at {t}"
        else
          require (r == ⟨id, 2, 0⟩) s!"status {repr c} {repr s} at {t}: {repr r}"
  for s in rowSample do
    let id ← fresh ids
    let r ← callDisturb id s
    if rowValid s then
      require (r.code == 0 && rowValid r.words && r.words.state == s.state.disturb)
        s!"disturb {repr s}: {repr r}"
    else
      require (r == ⟨id, 2, s⟩) s!"disturb {repr s}: {repr r}"

def sweepNotice (ids : IO.Ref UInt64) : IO Unit := do
  let mut words : List NoticeWords := []
  for n in List.range 64 do
    let b (i : Nat) : UInt64 := if n.testBit i then 1 else 0
    words := words ++ [⟨b 0, b 1, b 2, b 3, b 4, b 5⟩]
  words := words ++ [⟨2, 0, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, 1, top⟩, ⟨0, 0, 2, 0, 0, 0⟩]
  for w in words do
    for (au, mi) in [((0 : UInt64), (0 : UInt64)), (1, 0), (0, 1), (2, 0), (0, top)] do
      for tag in [0, 1, 2, 3, 4, 5, 6, 7, top] do
        let id ← fresh ids
        let r ← callNotice id w au mi tag
        if noticeValid w && isFlag au && isFlag mi then
          if 6 < tag then
            require (r == ⟨id, 1, w, 0, 0, 0, 0⟩) s!"notice {repr w} tag {tag}: {repr r}"
          else
            let expected := if tag == 6 then w.state else w.state.step (noticeStepOf tag)
            let n : Notice UInt64 := ⟨0, flag au, flag mi⟩
            require (r.code == 0 && noticeValid r.words && r.words.state == expected &&
                noticeFlags r == duesWords (expected.dues n))
              s!"notice {repr w} tag {tag}: {repr r}"
        else
          require (r == ⟨id, 2, w, 0, 0, 0, 0⟩) s!"notice {repr w} tag {tag}: {repr r}"

def sweepAdvisory (ids : IO.Ref UInt64) : IO Unit := do
  for o in flags do
    for i in flags do
      for earliest in [0, 1250, 1300, 1400, top] do
        let w : AdvisoryWords := ⟨o, i, earliest⟩
        for tag in [0, 1, 2, 3, top] do
          for x in [0, 1200, 1300, 1310, top] do
            let id ← fresh ids
            let r ← callAdvisory id w 1300 tag x
            if !advisoryValid w then
              require (r == ⟨id, 2, w, 0⟩) s!"advisory {repr w} tag {tag}: {repr r}"
            else if 2 < tag then
              require (r == ⟨id, 1, w, 0⟩) s!"advisory {repr w} tag {tag}: {repr r}"
            else if tag == 2 then
              require (r == ⟨id, 0, w, advisoryCodeOf (w.state.status 1300 x)⟩)
                s!"advisory {repr w} at {x}: {repr r}"
            else
              let expected := if tag == 0 then w.state.step .opened else w.state.step (.issued x)
              require (r.code == 0 && r.status == 0 && advisoryValid r.words &&
                  r.words.state == expected) s!"advisory {repr w} tag {tag} at {x}: {repr r}"

def sweepPilot (ids : IO.Ref UInt64) : IO Unit := do
  for stage in [0, 1, 2, 3, 4, 5, 6, 7, 8, top] do
    for rq in [0, 1, 2] do
      for im in [0, 1, top] do
        for ow in [0, 1, 2] do
          let w : PilotWords := ⟨stage, rq, im, ow⟩
          for d in [0, 1, 2] do
            for tag in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, top] do
              let id ← fresh ids
              let r ← callPilot id w d tag
              if !(pilotValid w && isFlag d) then
                require (r == ⟨id, 2, w, 0, 0, 0, 0, 0⟩) s!"pilot {repr w} {d} {tag}: {repr r}"
              else if 8 < tag then
                require (r == ⟨id, 1, w, 0, 0, 0, 0, 0⟩) s!"pilot {repr w} {d} {tag}: {repr r}"
              else
                let c : CondState := ⟨0, true, flag d⟩
                let expected := if tag == 7 then w.state.restart else if tag == 8 then w.state
                  else w.state.step c (pilotStepOf tag)
                let s := r.words.state
                require (r.code == 0 && pilotValid r.words && s == expected &&
                    pilotFlags r == [bit s.informDue, bit s.denyDue, bit (s.mayAdvise c),
                      bit s.improper, bit s.ownRisk])
                  s!"pilot {repr w} {d} {tag}: {repr r}"

def sweepDecision (ids : IO.Ref UInt64) : IO Unit := do
  for acc in [0, 1, 2, 3, 4, top] do
    for st in [0, 1, 2, 3, 4, 5, 6, top] do
      let id ← fresh ids
      let out ← callDecision id acc st
      let expected : UInt64 :=
        if acc = 0 ∨ 3 < acc ∨ st = 0 ∨ 5 < st then 0
        else if acc = 2 ∨ st = 2 then 2
        else if acc = 3 ∨ st ≠ 1 then 3
        else 1
      require (out == expected) s!"decision {acc} {st}: {out}, expected {expected}"

def cases : IO Unit := do
  let ids ← IO.mkRef (1 : UInt64)
  snow ids
  findings ids
  disorder ids
  advisories ids
  sweepCondition ids
  sweepRows ids
  sweepNotice ids
  sweepAdvisory ids
  sweepPilot ids
  sweepDecision ids

end TestSupport.ATC.Conditions
