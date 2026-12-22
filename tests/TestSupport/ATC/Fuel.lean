module

public import Demos.ATC.Fuel

@[expose] public section

/-! Cases of the exports of `atcFuel.wasm`.  A reference host writes each row's words with its own
tables, decodes raw words with its own decoders and checks of the specification's canonical rows,
and takes every expected result from the specification: `Program.finding` and the summary
predicates, `Interval.finding`, `Interval.trainerFinding`, and `Chain.step`, `Record.finding`,
`Supervisor.provision` and `Supervisor.completion` folded with `Finding.better`, and the two
findings of an incident, packed with its own layout.  The module calls the program's functions
only to compare their results with the expected ones before it prints each line.  The cases cover
the scenarios of `Demos/ATC/FuelCases.lean`, every program fact word with several evidence
patterns, every recurring duty with each action before, on, and after its deadline from several
chain states, records on both sides of their last day, supervisors with every completion finding,
action, and enrollment around the start of duties and the 90 days, incidents with every
correctability and action, and malformed words of every call. -/

namespace TestSupport.ATC.Fuel

open Demos.ATC.Fuel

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
  | .notApplicable => 0 | .met => 1 | .pending => 2 | .enrolledOnly => 3 | .failed => 4
  | .unknown => 5 | .inconsistent => 6

def findings : List Finding :=
  [.notApplicable, .met, .pending, .enrolledOnly, .failed, .unknown, .inconsistent]

def evidenceOf? (w : UInt64) : Option Evidence := evidences.find? (evidenceWord · == w)

def actOf? (s t now : UInt64) : Option Act :=
  if s == 0 && t == 0 then some .unknown
  else if s == 1 && t == 0 then some .outstanding
  else if s == 2 && t ≤ now then some (.done t)
  else if s == 3 && t == 0 then some .inconsistent
  else none

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def emit (name kind : String) (ws outs : List UInt64) : IO Unit :=
  IO.println s!"atcFuel|{name}|{kind}|{args ws}|{" ".intercalate (outs.map toString)}|0|0"

def check (label : String) (ws got want : List UInt64) : IO Unit := do
  let arity := match label with
    | "program" => 19 | "interval" => 10 | "record" => 5 | "supervisor" => 7 | _ => 9
  unless ws.length == arity do
    throw <| IO.userError s!"{label} {ws}: {ws.length} words, not {arity}"
  unless got == want do
    throw <| IO.userError s!"{label} {ws}: expected {want}, got {got}"

/-! The program. -/

def factsWord (f : Facts) : UInt64 :=
  (if f.cargo then 1 else 0) + (if f.fuel then 2 else 0) + (if f.holderAgent then 4 else 0) +
    (if f.otherAgents then 8 else 0)

def allFacts : List Facts :=
  (List.range 16).map fun n => ⟨n % 2 == 1, n / 2 % 2 == 1, n / 4 % 2 == 1, n / 8 % 2 == 1⟩

def ofList (f : Facts) (es : List Evidence) : Program :=
  let e (k : Nat) : Evidence := es.getD k .unknown
  ⟨f, ⟨e 0, e 1, e 2, e 3⟩, ⟨e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14⟩,
    ⟨e 15, e 16, e 17⟩⟩

def programWords (p : Program) : List UInt64 :=
  factsWord p.facts :: items.map fun i => evidenceWord (p.evidence i)

/-- The host's check of `Program.Canonical`. -/
def programCanonical (p : Program) : Bool :=
  (!p.facts.holderAgent || p.facts.fuel) && (!p.facts.otherAgents || p.facts.fuel) &&
    items.all fun i => decide (i.Applies p.facts) || p.evidence i == .unknown

def programExpected (p : Program) : List UInt64 :=
  [((items.zip (List.range 18)).foldl
      (fun acc (i, k) => acc + findingCode (p.finding i) * (8 ^ k).toUInt64) 0),
    (if decide p.Failed then 1 else 0) + (if decide p.Unknown then 2 else 0) +
      (if decide p.Inconsistent then 4 else 0) + (if decide p.AllMet then 8 else 0)]

def programDecode (ws : List UInt64) : Option Program := do
  match ws with
  | f :: es =>
    let facts ← allFacts.find? (factsWord · == f)
    let evs ← es.mapM evidenceOf?
    guard (evs.length == 18)
    let p := ofList facts evs
    if programCanonical p then some p else none
  | _ => none

def programCall (ws : List UInt64) : List UInt64 :=
  match ws with
  | [f, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17] =>
    let r := program f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
    [r.1, r.2]
  | _ => [0, 0]

def programWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match programDecode ws with
    | some p => programExpected p
    | none => [0, 0]
  check "program" ws (programCall ws) want
  emit "program" "list:i64,i64" ws want

def programRow (p : Program) : IO Unit := do
  unless programCanonical p && programDecode (programWords p) == some p do
    throw <| IO.userError s!"{repr p} is not canonical or does not decode"
  programWordsCheck (programWords p)

/-- Every fact word with the applicable items all yes, all no, all unknown, all inconsistent, and
cycling through the four, and malformed program words. -/
def programs : IO Unit := do
  for f in allFacts do
    let fill (g : Nat → Evidence) : List Evidence :=
      (items.zip (List.range 18)).map fun (i, k) =>
        if decide (i.Applies f) then g k else .unknown
    let p0 := ofList f (fill fun _ => .yes)
    if programCanonical p0 then
      let patterns : List (Nat → Evidence) :=
        [fun _ => .yes, fun _ => .no, fun _ => .unknown, fun _ => .inconsistent,
          fun k => evidences.getD (k % 4) .unknown, fun k => evidences.getD ((k + 1) % 4) .unknown]
      for g in patterns do
        programRow (ofList f (fill g))
  for ws in [[4] ++ List.replicate 18 0, [8] ++ List.replicate 18 0, [16] ++ List.replicate 18 0,
      [0, 1] ++ List.replicate 17 0, [1, 4] ++ List.replicate 17 0,
      [2, 0, 0, 0, 0, 1] ++ List.replicate 12 0 ++ [top], [top] ++ List.replicate 18 0,
      [0x100000003] ++ List.replicate 18 0, [3, 0x100000001] ++ List.replicate 17 0] do
    programWordsCheck ws

/-! Recurring intervals. -/

def duties : List Duty :=
  [.inspection, .confirmation, .supervisorRecurrent, .employeeInitial, .employeeRecurrent]

def dutyWord (d : Duty) : UInt64 :=
  match d with
  | .inspection => 1 | .confirmation => 2 | .supervisorRecurrent => 3 | .employeeInitial => 4
  | .employeeRecurrent => 5

def chainWords (c : Chain) : List UInt64 :=
  [c.expect.getD 0, if c.expect.isSome then 1 else 0, (c.worst.map findingCode).getD 0]

def chainCanonical (c : Chain) : Bool :=
  match c.worst with
  | some .notApplicable | some .enrolledOnly => false
  | _ => true

def intervalWords (i : Interval) : List UInt64 :=
  [dutyWord i.duty, i.start, i.deadline, (actWords i.act).1, (actWords i.act).2,
    evidenceWord i.trainer]

/-- The host's check of `Interval.Canonical`. -/
def intervalCanonical (i : Interval) (now : UInt64) : Bool :=
  i.start ≤ i.deadline &&
    (match i.act with | .done t => i.start ≤ t && t ≤ now | _ => true) &&
    (match i.act with
      | .done _ => decide i.duty.Training || i.trainer == .unknown
      | _ => i.trainer == .unknown)

def intervalExpected (i : Interval) (c : Chain) (now : UInt64) : List UInt64 :=
  chainWords (c.step i now) ++ [findingCode (i.finding c now), findingCode i.trainerFinding]

def chainDecode (e k w : UInt64) : Option Chain := do
  let expect ← if k == 1 then some (some e) else if k == 0 && e == 0 then some none else none
  let worst ← if w == 0 then some none else (findings.find? (findingCode · == w)).map some
  let c : Chain := ⟨expect, worst⟩
  if chainCanonical c then some c else none

def intervalDecode (ws : List UInt64) : Option (Chain × Interval × UInt64) := do
  match ws with
  | [e, k, w, kind, start, deadline, s, t, tr, now] =>
    let c ← chainDecode e k w
    let duty ← duties.find? (dutyWord · == kind)
    let act ← actOf? s t now
    let trainer ← evidenceOf? tr
    let i : Interval := ⟨duty, start, deadline, act, trainer⟩
    if intervalCanonical i now then some (c, i, now) else none
  | _ => none

def intervalCall (ws : List UInt64) : List UInt64 :=
  match ws with
  | [e, k, w, kind, start, deadline, s, t, tr, now] =>
    let r := interval e k w kind start deadline s t tr now
    [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2]
  | _ => [0, 0, 7, 7, 7]

def intervalWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match intervalDecode ws with
    | some (c, i, now) => intervalExpected i c now
    | none => [0, 0, 7, 7, 7]
  check "interval" ws (intervalCall ws) want
  emit "interval" "list:i64,i64,i64,i64,i64" ws want

/-- A chain of one actor's intervals, each call from the words that the previous call returned,
against the specification's chain, with the worst finding that the scenario intends. -/
def chain (c : Chain) (is : List Interval) (now : UInt64) (intended : Option Finding) :
    IO Unit := do
  let mut state := c
  for i in is do
    unless intervalCanonical i now do
      throw <| IO.userError s!"{repr i} is not canonical"
    intervalWordsCheck (chainWords state ++ intervalWords i ++ [now])
    state := state.step i now
  unless state.worst == intended do
    throw <| IO.userError s!"{repr is}: the chain ends at {repr state.worst}"

/-- Every duty with each action before, on, and after its deadline, from fresh, met, failed,
unknown, and mismatched chain states, with every trainer evidence for employee training. -/
def intervals : IO Unit := do
  let states : List Chain :=
    [⟨some 100, none⟩, ⟨some 100, some .met⟩, ⟨some 100, some .pending⟩,
      ⟨some 100, some .failed⟩, ⟨some 100, some .unknown⟩, ⟨some 100, some .inconsistent⟩,
      ⟨none, none⟩, ⟨some 99, some .met⟩]
  for d in duties do
    for c in states do
      for a in [Act.unknown, .outstanding, .done 100, .done 189, .done 190, .inconsistent] do
        for now in [189, 190] do
          let trainers := match a with
            | .done _ => if decide d.Training then evidences else [.unknown]
            | _ => [.unknown]
          for tr in trainers do
            let i : Interval := ⟨d, 100, 189, a, tr⟩
            if intervalCanonical i now then
              intervalWordsCheck (chainWords c ++ intervalWords i ++ [now])
  -- agent A and agent B under (d)
  chain ⟨some 0, none⟩ [⟨.inspection, 0, 89, .done 80, .unknown⟩,
    ⟨.inspection, 80, 170, .done 170, .unknown⟩, ⟨.inspection, 170, 261, .outstanding, .unknown⟩]
    250 (some .pending)
  chain ⟨some 0, none⟩ [⟨.inspection, 0, 89, .done 95, .unknown⟩,
    ⟨.inspection, 95, 185, .done 150, .unknown⟩, ⟨.inspection, 150, 260, .outstanding, .unknown⟩]
    250 (some .failed)
  chain ⟨some 0, none⟩ [⟨.inspection, 0, 91, .done 91, .unknown⟩] 100 (some .met)
  chain ⟨some 0, none⟩ [⟨.confirmation, 0, 364, .done 300, .unknown⟩,
    ⟨.confirmation, 300, 664, .unknown, .unknown⟩] 500 (some .unknown)
  chain ⟨some 90, none⟩ [⟨.supervisorRecurrent, 90, 819, .done 800, .unknown⟩,
    ⟨.supervisorRecurrent, 800, 1529, .outstanding, .unknown⟩] 900 (some .pending)
  chain ⟨some 0, none⟩ [⟨.employeeInitial, 0, 10, .done 9, .yes⟩,
    ⟨.employeeRecurrent, 9, 739, .outstanding, .unknown⟩] 300 (some .pending)
  chain ⟨some 0, none⟩ [⟨.employeeInitial, 0, 10, .done 9, .no⟩] 300 (some .failed)
  chain ⟨some 0, none⟩ [⟨.employeeInitial, 0, 10, .done 20, .unknown⟩] 300 (some .failed)
  chain ⟨some 5, none⟩ [⟨.employeeInitial, 0, 10, .done 20, .unknown⟩] 300 (some .inconsistent)
  chain ⟨some 9, some .met⟩ [⟨.employeeRecurrent, 9, 739, .done 700, .no⟩] 800 (some .failed)
  chain ⟨some 9, some .met⟩ [⟨.employeeRecurrent, 9, 739, .done 600, .no⟩] 700 (some .pending)
  chain ⟨some 80, some .met⟩ [⟨.inspection, 81, 170, .done 150, .unknown⟩] 200
    (some .inconsistent)
  for ws in [[0, 0, 7, 1, 0, 89, 2, 80, 0, 100], [0, 1, 3, 1, 0, 89, 2, 80, 0, 100],
      [5, 0, 0, 1, 0, 89, 2, 80, 0, 100], [0, 2, 0, 1, 0, 89, 2, 80, 0, 100],
      [0, 1, 0, 6, 0, 89, 2, 80, 0, 100], [0, 1, 0, 0, 0, 89, 2, 80, 0, 100],
      [0, 1, 0, 1, 90, 89, 1, 0, 0, 100], [10, 1, 0, 1, 10, 89, 2, 9, 0, 100],
      [0, 1, 0, 1, 0, 89, 2, 101, 0, 100], [0, 1, 0, 1, 0, 89, 1, 5, 0, 100],
      [0, 1, 0, 1, 0, 89, 4, 0, 0, 100], [0, 1, 0, 1, 0, 89, 2, 80, 1, 100],
      [0, 1, 0, 4, 0, 89, 1, 0, 1, 100], [0, 1, 0, 4, 0, 89, 2, 9, 4, 100],
      [0, 1, 0x100000000, 1, 0, 89, 2, 80, 0, 100], [0, 1, 0, 0x100000001, 0, 89, 2, 80, 0, 100],
      [0, 1, 0, 1, 0, 89, 0x100000002, 80, 0, 100], [0, 1, 0, 4, 0, 89, 2, 9, 0x100000001, 100],
      [0, 0x100000001, 0, 1, 0, 89, 2, 80, 0, 100], [5, 0, 0, 1, 0, 89, 2, 80, 0, 100],
      [0, 1, 0, 1, 0, 89, 1, 0x100000000, 0, 100],
      [0x100000000, 0, 0, 1, 0, 89, 2, 80, 0, 100]] do
    intervalWordsCheck ws
  -- times above bit 31
  let big : UInt64 := 0x100000000
  chain ⟨some big, none⟩ [⟨.inspection, big, big + 5, .done (big + 3), .unknown⟩,
    ⟨.inspection, big + 3, big + 9, .done (big + 10), .unknown⟩] (big + 16) (some .failed)
  chain ⟨some big, none⟩ [⟨.inspection, big, top - 1, .outstanding, .unknown⟩] top (some .failed)
  chain ⟨some big, none⟩ [⟨.inspection, big, top, .outstanding, .unknown⟩] top (some .pending)
  intervalWordsCheck [big + 100, 1, 1, 1, 100, 189, 2, 150, 0, 200]
  chain ⟨some 0, none⟩ [⟨.inspection, 0, 5, .done (big + 3), .unknown⟩] top (some .failed)

/-! Records. -/

def keptWord (k : Kept) : UInt64 := match k with | .inspection => 1 | .confirmation => 2

def holdingWords (h : Holding) : UInt64 × UInt64 :=
  match h with
  | .unknown => (0, 0)
  | .held => (1, 0)
  | .disposed t => (2, t)
  | .inconsistent => (3, 0)

def recordDecode (ws : List UInt64) : Option (Record × UInt64) := do
  match ws with
  | [kind, keep, s, t, now] =>
    let k ← [Kept.inspection, .confirmation].find? (keptWord · == kind)
    let h ← (actOf? s t now).map fun a => match a with
      | .unknown => Holding.unknown | .outstanding => .held | .done t => .disposed t
      | .inconsistent => .inconsistent
    some (⟨k, keep, h⟩, now)
  | _ => none

def recordWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match recordDecode ws with
    | some (r, now) => [findingCode (r.finding now)]
    | none => [7]
  let got := match ws with
    | [kind, keep, s, t, now] => [record kind keep s t now]
    | _ => [7]
  check "record" ws got want
  emit "record" "i64" ws want

def records : IO Unit := do
  for k in [Kept.inspection, .confirmation] do
    for h in [Holding.unknown, .held, .disposed 444, .disposed 445, .inconsistent] do
      for now in [444, 445, 500] do
        recordWordsCheck [keptWord k, 444, (holdingWords h).1, (holdingWords h).2, now]
  for ws in [[0, 444, 1, 0, 500], [3, 444, 1, 0, 500], [1, 444, 4, 0, 500], [1, 444, 1, 5, 500],
      [1, 444, 2, 501, 500], [0x100000001, 444, 1, 0, 500], [1, 444, 0x100000001, 0, 500],
      [1, 444, 1, 0x100000000, 500]] do
    recordWordsCheck ws
  for ws in [[1, 0x100000000, 1, 0, 0xFFFFFFFF], [1, 0x100000000, 1, 0, 0x100000001],
      [2, 0x100000000, 2, 0x100000000, 0x100000001], [2, 0x100000000, 2, 0xFFFFFFFF, top]] do
    recordWordsCheck ws

/-! Supervisors. -/

def supervisorWords (s : Supervisor) : List UInt64 :=
  [s.start, s.ninety, evidenceWord s.enrolled, (actWords s.act).1, (actWords s.act).2]

/-- The host's check of `Supervisor.Canonical`. -/
def supervisorCanonical (s : Supervisor) (now : UInt64) : Bool :=
  s.start ≤ s.ninety && (match s.act with | .done t => t ≤ now | _ => true)

def completionCanonical (f : Finding) : Bool := f != .notApplicable && f != .pending

def supervisorDecode (ws : List UInt64) : Option (Finding × Supervisor × UInt64) := do
  match ws with
  | [acc, start, ninety, en, st, t, now] =>
    let a ← findings.find? (findingCode · == acc)
    let e ← evidenceOf? en
    let act ← actOf? st t now
    let s : Supervisor := ⟨start, ninety, e, act⟩
    if completionCanonical a && supervisorCanonical s now then some (a, s, now) else none
  | _ => none

def supervisorWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match supervisorDecode ws with
    | some (a, s, now) => [findingCode (s.provision now), findingCode (a.better (s.completion now))]
    | none => [7, 7]
  let got := match ws with
    | [acc, start, ninety, en, st, t, now] =>
      let r := supervisor acc start ninety en st t now
      [r.1, r.2]
    | _ => [7, 7]
  check "supervisor" ws got want
  emit "supervisor" "list:i64,i64" ws want

/-- An agent's supervisors, each call from the completion finding that the previous returned,
with the completion finding that the scenario intends. -/
def agent (ss : List Supervisor) (now : UInt64) (intended : Finding) : IO Unit := do
  let mut acc := Finding.failed
  for s in ss do
    supervisorWordsCheck ([findingCode acc] ++ supervisorWords s ++ [now])
    acc := acc.better (s.completion now)
  unless acc == intended && completion ss now == intended do
    throw <| IO.userError s!"{repr ss}: the agent's completion is {repr acc}"

def supervisors : IO Unit := do
  for acc in [Finding.met, .enrolledOnly, .failed, .unknown, .inconsistent] do
    for a in [Act.unknown, .outstanding, .done 90, .done 100, .done 150, .done 189, .done 190,
        .inconsistent] do
      for e in evidences do
        for now in [100, 150, 189, 190, 200] do
          let s : Supervisor := ⟨100, 189, e, a⟩
          if supervisorCanonical s now then
            supervisorWordsCheck ([findingCode acc] ++ supervisorWords s ++ [now])
  agent [⟨100, 189, .unknown, .done 90⟩, ⟨100, 189, .yes, .outstanding⟩] 150 .met
  agent [⟨100, 189, .yes, .outstanding⟩] 150 .enrolledOnly
  agent [⟨100, 189, .no, .outstanding⟩] 150 .failed
  agent [⟨100, 189, .yes, .outstanding⟩, ⟨100, 189, .no, .outstanding⟩] 150 .enrolledOnly
  agent [⟨100, 189, .yes, .outstanding⟩, ⟨100, 189, .unknown, .unknown⟩] 150 .unknown
  for ws in [[2, 100, 189, 1, 1, 0, 150], [0, 100, 189, 1, 1, 0, 150],
      [4, 100, 189, 1, 2, 90, 150], [4, 190, 189, 0, 1, 0, 150], [4, 100, 189, 4, 1, 0, 150],
      [4, 100, 189, 1, 1, 0, 100], [4, 100, 189, 0, 2, 151, 150],
      [0x100000004, 100, 189, 0, 1, 0, 150], [4, 100, 189, 0x100000001, 1, 0, 150],
      [7, 100, 189, 1, 1, 0, 150], [4, 100, 189, 1, 1, 0, 300]] do
    supervisorWordsCheck ws
  let big : UInt64 := 0x100000000
  agent [⟨big, big + 89, .yes, .outstanding⟩] (big + 10) .enrolledOnly
  agent [⟨big, big + 89, .unknown, .outstanding⟩] top .failed
  agent [⟨big, big + 89, .unknown, .done (big + 90)⟩] (big + 95) .met
  agent [⟨0xFFFFFFF0, big + 64, .yes, .outstanding⟩] big .enrolledOnly

/-! Incidents. -/

def incidentWords (g : Incident) : List UInt64 :=
  [if g.excepted then 1 else 0, evidenceWord g.correctable, g.corrective.deadline,
    (actWords g.corrective.act).1, (actWords g.corrective.act).2, g.notice.deadline,
    (actWords g.notice.act).1, (actWords g.notice.act).2]

/-- The host's check of `Incident.Canonical`. -/
def incidentCanonical (g : Incident) : Bool :=
  let blank : Due := ⟨0, .unknown⟩
  (!g.excepted || g.corrective == blank) &&
    (g.correctable != .yes || g.notice == blank)

def incidentDecode (ws : List UInt64) : Option (Incident × UInt64) := do
  match ws with
  | [x, c, cd, cs, ct, nd, ns, nt, now] =>
    let ex ← if x == 0 then some false else if x == 1 then some true else none
    let e ← evidenceOf? c
    let ca ← actOf? cs ct now
    let na ← actOf? ns nt now
    let g : Incident := ⟨ex, ⟨cd, ca⟩, e, ⟨nd, na⟩⟩
    if incidentCanonical g then some (g, now) else none
  | _ => none

def incidentWordsCheck (ws : List UInt64) : IO Unit := do
  let want := match incidentDecode ws with
    | some (g, now) =>
      [findingCode (g.correctiveFinding now), findingCode (g.noticeFinding now)]
    | none => [7, 7]
  let got := match ws with
    | [x, c, cd, cs, ct, nd, ns, nt, now] =>
      let r := incident x c cd cs ct nd ns nt now
      [r.1, r.2]
    | _ => [7, 7]
  check "incident" ws got want
  emit "incident" "list:i64,i64" ws want

def incidents : IO Unit := do
  let acts : List Act := [.unknown, .outstanding, .done 110, .done 121, .done 126, .inconsistent]
  for e in evidences do
    for ca in acts do
      for na in acts do
        for now in [125, 130] do
          let g : Incident := ⟨false, ⟨120, ca⟩, e, ⟨125, na⟩⟩
          let g := if e == .yes then { g with notice := ⟨0, .unknown⟩ } else g
          incidentWordsCheck (incidentWords g ++ [now])
  for c in [Evidence.unknown, .yes, .no, .inconsistent] do
    for n in [Due.mk 0 .unknown, ⟨125, .outstanding⟩, ⟨125, .done 125⟩] do
      incidentWordsCheck (incidentWords ⟨true, ⟨0, .unknown⟩, c, n⟩ ++ [130])
  for ws in [[2, 0, 0, 0, 0, 0, 0, 0, 130], [0, 4, 120, 2, 110, 125, 1, 0, 130],
      [1, 0, 120, 2, 110, 0, 0, 0, 130], [1, 2, 0, 0, 0, 0, 0, 0, 130],
      [0, 1, 120, 2, 110, 125, 1, 0, 130], [0, 2, 120, 2, 131, 125, 1, 0, 130],
      [0, 2, 120, 1, 5, 125, 1, 0, 130], [0x100000000, 0, 120, 2, 110, 125, 1, 0, 130],
      [0, 0x100000002, 120, 2, 110, 125, 1, 0, 130]] do
    incidentWordsCheck ws
  let big : UInt64 := 0x100000000
  incidentWordsCheck (incidentWords ⟨false, ⟨big + 16, .done (big + 15)⟩, .no,
    ⟨big + 32, .outstanding⟩⟩ ++ [top])
  incidentWordsCheck (incidentWords ⟨false, ⟨big + 16, .done (big + 17)⟩, .no,
    ⟨big + 32, .done (big + 32)⟩⟩ ++ [big + 40])
  incidentWordsCheck (incidentWords ⟨false, ⟨big + 5, .done 0xFFFFFFFF⟩, .yes,
    ⟨0, .unknown⟩⟩ ++ [big + 40])
  incidentWordsCheck (incidentWords ⟨false, ⟨120, .done 110⟩, .inconsistent,
    ⟨125, .done 121⟩⟩ ++ [130])

def cases : IO Unit := do
  programs
  intervals
  records
  supervisors
  incidents

end TestSupport.ATC.Fuel
