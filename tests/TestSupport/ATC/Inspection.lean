module

public import Demos.ATC.InspectionExport

@[expose] public section

/-! Cases of the inspection module.  A reference host keeps the history beside the evidence words
of each key of its inventory and, for each event, calls `update` with the evidence words of every
key.  Each reply is compared with the words of the source evidence after the event,
`Demos.ATC.Inspection.run`, which `Demos.ATC.Inspection.run_eq` equates with the specification's
`Evidence.of`.  After each scenario the host calls `assess` for every finding of every key with
its report key, compares each reply with the source criteria, `grade` and `fits`, and compares the
grades that the scenario names with the grades that it intends.  `combine` is called on every pair
of grade words.  Malformed words take their expected results from the word-level rules: the code
of the first failing check, with the evidence words as received or the grade word 3. -/

namespace TestSupport.ATC.Inspection

open Demos.ATC.Inspection Demos.ATC.Inspection.Cases

def top : UInt64 := 18446744073709551615

def kinds (n : Nat) : String :=
  if n = 1 then "i64" else "list:" ++ ",".intercalate (List.replicate n "i64")

def line (name : String) (args results : List UInt64) : String :=
  let a := " ".intercalate (args.map fun v => s!"i64:{v}")
  let r := " ".intercalate (results.map toString)
  s!"atcInspection|{name}|{kinds results.length}|{a}|{r}|0|0"

def check {α : Type} [BEq α] [Repr α] (what : String) (expected result : α) : IO Unit := do
  unless result == expected do
    throw <| IO.userError s!"{what}: expected {repr expected}, got {repr result}"

def updateCase (e : EvidenceWords) (x : ActWords) (expected : EvidenceWords × UInt64) :
    IO Unit := do
  check s!"update {repr x}" expected (update e x)
  IO.println (line "update" (e.list ++ x.list) (expected.1.list ++ [expected.2]))

def assessCase (a : AirportWords) (f : UInt64) (e r : EvidenceWords)
    (expected : UInt64 × UInt64) : IO Unit := do
  check s!"assess {f} {repr e.key}" expected (assess a f e r)
  IO.println (line "assess" (a.list ++ [f] ++ e.list ++ r.list) [expected.1, expected.2])

def combineCase (g h : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  check s!"combine {g} {h}" expected (combine g h)
  IO.println (line "combine" [g, h] [expected.1, expected.2])

def findings : List Finding :=
  [.inspection, .inspectionRecord, .qualification, .instruction, .familiarity, .emergency,
    .notam, .pedestrians, .discrepancy, .trainingRecord, .element, .collection, .dissemination,
    .channel, .disseminationRecord, .removal, .placement, .materials, .commencement,
    .notification]

def grades : List Grade := [.met, .failed, .pending, .unknown, .inconsistent]

/-- The reference host: the airport, its inventory of keys, each with its report key, the
history, newest first, and the evidence words of each key. -/
structure Host where
  airport : Airport
  keys : List (Key × Key)
  history : List Event
  words : Key → EvidenceWords

def start (a : Airport) (keys : List (Key × Key)) : Host :=
  ⟨a, keys, [], fun k => blankWords (encodeKey k)⟩

/-- The calls of one event: `update` with the evidence words of every key of the inventory and
of every report key. -/
def step (h : Host) (f : Event) : IO Host := do
  let x := encodeAct f.act
  let all := (h.keys.map (·.1) ++ h.keys.map (·.2)).eraseDups
  let mut words := h.words
  for k in all do
    let before := h.words k
    check s!"evidence words of {repr k}" (encodeEvidence (run k h.history)) before
    let next := encodeEvidence (advance (run k h.history) f.act)
    updateCase before x (next, 0)
    let k' := k
    words := fun j => if j = k' then next else words j
  let h' : Host := ⟨h.airport, h.keys, f :: h.history, words⟩
  for k in all do
    check s!"evidence words of {repr k} after the event" (encodeEvidence (run k h'.history))
      (h'.words k)
  return h'

def run' (h : Host) (events : List Event) : IO Host := do
  let mut h := h
  for f in events do
    h ← step h f
  return h

/-- The `assess` calls for every finding of every key of the inventory under the airport `air`,
compared with the source criteria. -/
def assessUnder (h : Host) (air : Airport) : IO Unit := do
  let a := encodeAirport air
  for (k, r) in h.keys do
    for f in findings do
      let e := run k h.history
      let er := run r h.history
      let expected := if fits f e er then (gradeWord (grade air f e er), 0) else (3, 6)
      assessCase a (findingWord f) (h.words k) (h.words r) expected

def assessAll (h : Host) : IO Unit := assessUnder h h.airport

/-- The grade that a scenario intends, compared with the source criteria and with the call's
reply. -/
def expect (h : Host) (f : Finding) (k r : Key) (g : Grade) : IO Unit := do
  check s!"source grade of {repr f} for {repr k}" g
    (grade h.airport f (run k h.history) (run r h.history))
  assessCase (encodeAirport h.airport) (findingWord f) (h.words k) (h.words r) (gradeWord g, 0)

/-- An unusual condition after a daily inspection, its lapse, and a late inspection. -/
def unusualCase : IO Unit := do
  let mut h := start field [(day, day), (storm, storm), (day2, day2)]
  h ← run' h morning
  expect h .inspection day day .met
  expect h .inspectionRecord day day .met
  expect h .inspection storm storm .pending
  assessAll h
  h ← run' h [.lapse storm, .discharge storm, .judge storm .content false]
  expect h .inspection storm storm .failed
  expect h .inspectionRecord storm storm .failed
  assessAll h
  let mut g := start field [(day2, day2), (storm, storm)]
  g ← run' g (morning ++ [.raise day2, .discharge day2, .discharge storm])
  expect g .inspection day2 day2 .met
  expect g .inspection storm storm .met

/-- An incident beside the manual's schedule. -/
def incidentCase : IO Unit := do
  let mut h := start manualField [(period, period), (period2, period2), (incident, incident),
    (day, day)]
  h ← run' h ([.raise day, .lapse day] ++ incidentDay)
  expect h .inspection period period .met
  expect h .inspection day day .met
  expect h .inspection incident incident .pending
  h ← run' h [.raise period2, .discharge period2, .lapse incident]
  expect h .inspection incident incident .failed
  expect h .inspection period2 period2 .met
  h ← run' h [.raise period]
  expect h .inspection period period .inconsistent
  assessAll h

/-- An instruction that omits a topic, and a qualified member. -/
def trainingCase : IO Unit := do
  let mut h := start field [(lesson, lesson), (member, member)]
  h ← run' h (training ++ [.judge member .qualified true])
  expect h .instruction lesson lesson .met
  expect h .familiarity lesson lesson .met
  expect h .discrepancy lesson lesson .failed
  expect h .trainingRecord lesson lesson .met
  expect h .qualification member member .met
  assessAll h

/-- A missing notification after snow removal, and the plan's notification procedure. -/
def snowCase : IO Unit := do
  let mut h := start field [(event, event), (slush, slush), (short 1, slush), (short 2, slush),
    (notifying, notifying)]
  h ← run' h ([.judge notifying .present false] ++ snowDay)
  expect h .removal event event .met
  expect h .notification (short 1) slush .met
  expect h .channel (short 1) slush .met
  expect h .disseminationRecord (short 1) slush .met
  expect h .notification (short 2) slush .failed
  expect h .element notifying notifying .failed
  assessAll h
  let b ← run' (start field [(bank, bank), (short 1, bank), (short 2, bank), (short 3, bank)])
    bankDay
  expect b .notification (short 1) bank .failed
  expect b .notification (short 2) bank .met
  expect b .notification (short 3) bank .unknown
  let mut g := start field [(event, event)]
  g ← run' g [.raise event]
  expect g .placement event event .pending

/-- A condition, its collection, and its disseminations through the report key; a dissemination
reported before the condition counts for nothing. -/
def conditionCase : IO Unit := do
  let mut h := start field [(ice, ice), (iceTo 1, ice), (iceTo 2, ice), (iceTo 3, ice)]
  h ← run' h ([.discharge (iceTo 3)] ++ iceDay ++ [.judge (iceTo 3) .recipient true])
  expect h .collection ice ice .met
  expect h .dissemination (iceTo 1) ice .met
  expect h .dissemination (iceTo 2) ice .failed
  expect h .dissemination (iceTo 3) ice .pending
  assessAll h
  h ← run' h [.raise (iceTo 3)]
  expect h .dissemination (iceTo 3) ice .inconsistent
  h ← run' h [.judge ice .safety false]
  expect h .collection ice ice .inconsistent
  expect h .dissemination (iceTo 1) ice .inconsistent
  assessAll h

/-- Elements with each value of their judgment. -/
def elementCase : IO Unit := do
  let mut h := start field [(equipment, equipment)]
  assessAll h
  expect h .element equipment equipment .unknown
  h ← run' h [.judge equipment .present true]
  expect h .element equipment equipment .met
  h ← run' h [.judge equipment .present false]
  expect h .element equipment equipment .inconsistent
  assessAll h

/-- The snow and condition scenarios under airports with unknown, conflicting, and absent
findings. -/
def airportsCase : IO Unit := do
  let mut h := start field [(event, event), (slush, slush), (short 1, slush), (short 2, slush),
    (ice, ice), (iceTo 1, ice), (storm, storm), (day, day)]
  h ← run' h (morning ++ snowDay ++ iceDay)
  for air in [(⟨.unknown, .conflict, .no⟩ : Airport), ⟨.no, .no, .yes⟩,
      ⟨.conflict, .yes, .unknown⟩, ⟨.yes, .unknown, .unknown⟩] do
    assessUnder h air

/-- Keys whose identifiers are the largest word, and a raise of a condition of another kind that
shares a notification's identifier. -/
def wordsCase : IO Unit := do
  let big : Key := ⟨.contaminant, top, 0⟩
  let bigTo : Key := ⟨.clearing, top, top⟩
  let mut h := start field [(big, big), (bigTo, big), (⟨.lighting, 8, 0⟩, ⟨.lighting, 8, 0⟩),
    (short 1, slush), (slush, slush)]
  h ← run' h ([.raise big, .judge bigTo .available true, .judge bigTo .recipient true,
    .judge bigTo .insufficient true, .lapse bigTo, .raise ⟨.lighting, 8, 0⟩,
    .judge (short 1) .recipient true, .lapse (short 1)])
  expect h .notification bigTo big .failed
  expect h .notification (short 1) slush .met
  assessAll h

/-- Irregular keys: a failure recorded before a second raise stays failed, a second raise after
an inspection and a lapse after it are inconsistent, a raise of an element key makes it
inconsistent, a member judged unqualified before a raise of its key stays failed, a notification
that failed stays failed after a raise of its own key, a dissemination raised itself before its
condition is inconsistent with its channel, and a dissemination raised itself after a lapse turns
failed when its condition is judged applicable afterwards. -/
def irregularCase : IO Unit := do
  let mut h := start field [(day, day), (equipment, equipment)]
  h ← run' h [.raise day, .lapse day, .raise day, .raise equipment,
    .judge equipment .present true]
  expect h .inspection day day .failed
  expect h .element equipment equipment .inconsistent
  assessAll h
  let mut g := start field [(day, day), (member, member)]
  g ← run' g [.raise day, .discharge day, .raise day, .lapse day,
    .judge member .qualified false, .raise member, .judge member .qualified true]
  expect g .inspection day day .inconsistent
  expect g .qualification member member .failed
  assessAll g
  let mut d := start field [(ice, ice), (iceTo 1, ice), (iceTo 2, ice)]
  d ← run' d ([.raise (iceTo 1), .raise ice] ++ yes ice [.category, .safety] ++
    yes (iceTo 1) [.recipient] ++ [.discharge (iceTo 1), .judge (iceTo 1) .channel true,
    .judge (iceTo 2) .recipient true, .lapse (iceTo 2), .raise (iceTo 2)])
  expect d .dissemination (iceTo 1) ice .inconsistent
  expect d .channel (iceTo 1) ice .inconsistent
  expect d .dissemination (iceTo 2) ice .failed
  assessAll d
  let mut c := start field [(ice, ice), (iceTo 2, ice)]
  c ← run' c [.raise ice, .judge (iceTo 2) .recipient true, .lapse (iceTo 2), .raise (iceTo 2)]
  expect c .dissemination (iceTo 2) ice .inconsistent
  c ← run' c (yes ice [.category, .safety])
  expect c .dissemination (iceTo 2) ice .failed
  assessAll c
  let mut n := start field [(slush, slush), (short 2, slush), (short 1, slush)]
  n ← run' n (snowDay ++ [.raise (short 2), .raise slush, .lapse (short 1)])
  expect n .notification (short 2) slush .failed
  expect n .notification (short 1) slush .inconsistent
  assessAll n

/-- `combine` on every pair of grade words. -/
def combineAll' : IO Unit := do
  for g in grades do
    for g' in grades do
      combineCase (gradeWord g) (gradeWord g') (gradeWord (g.worse g'), 0)

/-- Malformed words: the code of the first failing check, with the evidence words as received or
the grade word 3. -/
def malformed : IO Unit := do
  let a := encodeAirport field
  let e := encodeEvidence (run storm (after morning))
  let x := encodeAct (Event.lapse storm).act
  let badEvidence : List EvidenceWords := [{ e with key := { e.key with kind := 30 } },
    { e with key := { e.key with kind := top } },
    { e with values := { e.values with requires := 4 } },
    { e with values := { e.values with insufficient := top } },
    { e with raised := 2 }, { e with acted := top }]
  for b in badEvidence do
    updateCase b x (b, 2)
    updateCase b { x with tag := 9 } (b, 2)
    assessCase a 0 b e (3, 2)
    assessCase a 0 e b (3, 5)
  let badEvents : List ActWords := [{ x with tag := 4 }, { x with tag := top },
    { x with key := { x.key with kind := 30 } }, { x with point := 1 }, { x with value := 1 },
    { encodeAct (Event.judge storm .requires true).act with point := 21 },
    { encodeAct (Event.judge storm .requires true).act with value := 2 }]
  for b in badEvents do
    updateCase e b (e, 3)
  let badAirports : List AirportWords := [{ a with covered := 4 }, { a with manual := top },
    { a with designated := 7 }]
  for b in badAirports do
    assessCase b 0 e e (3, 1)
    assessCase b 20 { e with raised := 2 } e (3, 1)
  for f in [(20 : UInt64), top] do
    assessCase a f e e (3, 4)
    assessCase a f { e with raised := 2 } e (3, 4)
  assessCase a 0 { e with raised := 2 } { e with due := 2 } (3, 2)
  assessCase a (findingWord .dissemination) e { e with missed := 2 } (3, 5)
  assessCase a 20 e { e with missed := 2 } (3, 4)
  for b in [{ e with due := 2 }, { e with missed := top }, { e with irregular := 3 }] do
    updateCase b x (b, 2)
    assessCase a 0 b e (3, 2)
  assessCase a (findingWord .dissemination) e e (3, 6)
  assessCase a (findingWord .element) e e (3, 6)
  for (g, g') in [((5 : UInt64), (0 : UInt64)), (0, 5), (top, top), (1, 9)] do
    combineCase g g' (3, 7)

def cases : IO Unit := do
  unusualCase
  incidentCase
  trainingCase
  snowCase
  conditionCase
  elementCase
  airportsCase
  wordsCase
  irregularCase
  combineAll'
  malformed

end TestSupport.ATC.Inspection
