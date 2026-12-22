module

public import Demos.ATC.TerminalCases

@[expose] public section

/-! Cases of the exports of `atcTerminal.wasm`.  A reference host writes each row's words with its
own tables, decodes raw words with its own decoders and range table, and takes every expected
result from the specification of `Demos/ATC/TerminalSpec.lean`: the findings of `Visual`, `Tower`,
`Pilot`, `Wake`, `Advisory`, `Multiple`, `Overtake`, and `Radar` with `verdictOf`, `Exchange.step`
for the exchange, and `Joint.verdict` for the joint condition, packed with its own shifts.  For
words out of range it computes the mask from its own table.  The module calls the program's
functions only to compare their results with the expected ones before it prints each line.

The cases cover the typed scenario of each call, every value of each argument in turn with the
other arguments at the scenario's, the boundaries at FL180, 500 feet, 1000 feet, 2500 feet, and
1.5 NM, rows drawn from a fixed pseudo-random sequence, words above bit 31, each argument out of
range alone and in pairs, every reachable exchange state with every event, malformed exchange
words, chronological histories whose final paths are compared with `Paths.of`, joint conditions of
both methods from the findings of drawn rows, joint words with each digit set to a finding its
position cannot hold, other malformed joint words, and the scenarios of the request with their
intended verdicts. -/

namespace TestSupport.ATC.Terminal

open Demos.ATC.Terminal

def top : UInt64 := 18446744073709551615

def wide : UInt64 := 0x100000000

def evWord (e : Ev) : UInt64 := match e with | .missing => 0 | .yes => 1 | .no => 2

def evs : List Ev := [.missing, .yes, .no]

def evOf? (w : UInt64) : Option Ev := evs.find? (evWord · == w)

def findingWord (f : Finding) : UInt64 :=
  match f with | .na => 0 | .met => 1 | .failed => 2 | .incomplete => 3 | .outside => 4

def findings : List Finding := [.na, .met, .failed, .incomplete, .outside]

def findingOf? (w : UInt64) : Option Finding := findings.find? (findingWord · == w)

def airspaceWord (a : Airspace) : UInt64 :=
  match a with | .missing => 0 | .classB => 1 | .classC => 2 | .trsa => 3 | .other => 4

def airspaceOf? (w : UInt64) : Option Airspace :=
  [Airspace.missing, .classB, .classC, .trsa, .other].find? (airspaceWord · == w)

def maneuverWord (m : Maneuver) : UInt64 :=
  match m with
  | .missing => 0 | .straightIn => 1 | .turningBase => 2 | .willTurnBase => 3 | .other => 4

def maneuverOf? (w : UInt64) : Option Maneuver :=
  [Maneuver.missing, .straightIn, .turningBase, .willTurnBase, .other].find? (maneuverWord · == w)

def serviceWord (s : Service) : UInt64 :=
  match s with
  | .missing => 0 | .basic => 1 | .trsa => 2 | .classC => 3 | .classB => 4 | .none => 5

def serviceOf? (w : UInt64) : Option Service :=
  [Service.missing, .basic, .trsa, .classC, .classB, .none].find? (serviceWord · == w)

def separationWord (s : Separation) : UInt64 :=
  match s with | .missing => 0 | .visual => 1 | .vertical => 2 | .target => 3

def separationOf? (w : UInt64) : Option Separation :=
  [Separation.missing, .visual, .vertical, .target].find? (separationWord · == w)

def pathsWord (p : Paths) : UInt64 := (if p.controller then 1 else 0) ||| (if p.pilot then 2 else 0)

def pathsOf? (w : UInt64) : Option Paths :=
  [⟨false, false⟩, ⟨true, false⟩, ⟨false, true⟩, ⟨true, true⟩].find? (pathsWord · == w)

/-- Finding `k` at bits `3k` to `3k + 2`. -/
def pack (fs : List Finding) : UInt64 :=
  ((fs.zip (List.range fs.length)).map fun (f, k) => findingWord f <<< (3 * k).toUInt64).foldl
    (· ||| ·) 0

/-- The findings of a word of `n` findings, if it is one. -/
def unpack (w : UInt64) (n : Nat) : Option (List Finding) :=
  if n < 21 && w >>> (3 * n).toUInt64 != 0 then none
  else (List.range n).mapM fun k => findingOf? ((w >>> (3 * k).toUInt64) &&& 7)

/-- Bit `k` for argument `k` above its largest valid value. -/
def mask (ws limits : List UInt64) : UInt64 :=
  ((ws.zip limits).zip (List.range ws.length)).foldl
    (fun m ((w, l), k) => if l < w then m ||| ((1 : UInt64) <<< k.toUInt64) else m) 0

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def emit (name : String) (ws outs : List UInt64) : IO Unit :=
  let res := " ".intercalate (outs.map toString)
  IO.println s!"atcTerminal|{name}|list:i64,i64,i64|{args ws}|{res}|0|0"

def triple (r : UInt64 × UInt64 × UInt64) : List UInt64 := [r.1, r.2.1, r.2.2]

/-- A call on evidence: its argument ranges, the words of a scenario row, the values tried for
each argument, the program's call, and the reference decoding with the specification's
findings. -/
structure Call where
  name : String
  limits : List UInt64
  base : List UInt64
  values : List (List UInt64)
  call : List UInt64 → List UInt64
  decode : List UInt64 → Option (List UInt64 × List Finding)

def expected (c : Call) (ws : List UInt64) : IO (List UInt64) := do
  match c.decode ws with
  | some (words, fs) =>
    unless words == ws do
      throw <| IO.userError s!"{c.name} {ws}: the row's words are {words}"
    return [findingWord (verdictOf fs), pack fs, 0]
  | none => return [7, 0, mask ws c.limits]

def check (c : Call) (ws : List UInt64) : IO (List UInt64) := do
  unless ws.length == c.limits.length do
    throw <| IO.userError s!"{c.name} {ws}: {ws.length} words, not {c.limits.length}"
  let want ← expected c ws
  let got := c.call ws
  unless got == want do
    throw <| IO.userError s!"{c.name} {ws}: expected {want}, got {got}"
  emit c.name ws want
  return want

/-- A case whose verdict the scenario intends. -/
def intended (c : Call) (label : String) (ws : List UInt64) (verdict : UInt64) : IO Unit := do
  let r ← check c ws
  unless r.head? == some verdict do
    throw <| IO.userError s!"{c.name} {label}: the reference verdict is {r.head?}, not {verdict}"

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def pick (s : UInt64) (vs : List UInt64) : UInt64 :=
  vs.getD ((s >>> 33) % vs.length.toUInt64).toNat 0

/-- Rows from the pseudo-random sequence: each argument the scenario's value three times in four
draws, or one of its tried values. -/
def drawn (c : Call) (seed : UInt64) (n : Nat) : List (List UInt64) :=
  ((List.range n).foldl (fun (s, rows) _ =>
    let (s, row) := (c.base.zip c.values).foldl (fun (s, row) (b, vs) =>
      let s := lcg s
      (s, row ++ [pick s (vs ++ [b, b, b] ++ vs.map fun _ => b)])) (s, [])
    (s, rows ++ [row])) (seed, [])).2

def setAt (ws : List UInt64) (k : Nat) (w : UInt64) : List UInt64 := ws.set k w

/-- The scenario row, each argument over its values, drawn rows, and each argument and each pair
of adjacent arguments out of range. -/
def sweep (c : Call) (seed : UInt64) : IO Unit := do
  let _ ← check c c.base
  for (vs, k) in c.values.zip (List.range c.values.length) do
    for v in vs do
      let _ ← check c (setAt c.base k v)
  for ws in drawn c seed 120 do
    let _ ← check c ws
  for (l, k) in c.limits.zip (List.range c.limits.length) do
    if l != top then
      let _ ← check c (setAt c.base k (l + 1))
      let _ ← check c (setAt c.base k top)
      let _ ← check c (setAt c.base k wide)
      if k + 1 < c.limits.length then
        let _ ← check c (setAt (setAt c.base k (l + 1)) (k + 1) top)
  let _ ← check c (c.limits.map fun _ => top)

def evs3 : List UInt64 := [0, 1, 2]

/-! The calls on evidence. -/

def visualCall : Call where
  name := "visual"
  limits := [top, top, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2]
  base := [170, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2]
  values := [[0, 179, 180, 181, wide, top], [0, 179, 180, 181, wide, top]] ++
    List.replicate 10 evs3 ++ [[0, 1, 2, 3, 4]] ++ List.replicate 4 evs3
  call := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q] =>
      triple (visual a b c d e f g h i j k l m n o p q)
    | _ => []
  decode := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q] => do
      let v : Visual := ⟨a, b, ← evOf? c, ← evOf? d, ← evOf? e, ← evOf? f, ← evOf? g, ← evOf? h,
        ← evOf? i, ← evOf? j, ← evOf? k, ← evOf? l, ← airspaceOf? m, ← evOf? n, ← evOf? o,
        ← evOf? p, ← evOf? q⟩
      return ([v.flightA, v.flightB, evWord v.before, evWord v.after, evWord v.performance,
        evWord v.wake, evWord v.closure, evWord v.routes, evWord v.weather, evWord v.position,
        evWord v.sight, evWord v.leaderSuper, airspaceWord v.airspace, evWord v.rotorA,
        evWord v.crossingA, evWord v.rotorB, evWord v.crossingB], v.findings)
    | _ => none

def towerCall : Call where
  name := "tower"
  limits := List.replicate 10 2
  base := [1, 1, 1, 1, 1, 2, 0, 2, 2, 0]
  values := List.replicate 10 evs3
  call := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j] => triple (tower a b c d e f g h i j)
    | _ => []
  decode := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j] => do
      let t : Tower := ⟨← evOf? a, ← evOf? b, ← evOf? c, ← evOf? d, ← evOf? e, ← evOf? f,
        ← evOf? g, ← evOf? h, ← evOf? i, ← evOf? j⟩
      return ([t.communication, t.seesBoth, t.advisories, t.applies, t.instructions, t.successive,
        t.feasible, t.wakeRequired, t.adjacent, t.authorized].map evWord, t.findings)
    | _ => none

def pilotCall : Call where
  name := "pilot"
  limits := [2, 2, 3, 2, 2, 2, 2, 2, top, 2, 2, top]
  base := [1, 1, 1, 2, 0, 2, 0, 2, 0, 0, 2, 0]
  values := [evs3, evs3, [0, 1, 2, 3], evs3, evs3, evs3, evs3, evs3, [0, 499, 500, 501, wide, top],
    evs3, evs3, [0, 499, 500, 501, wide, top]]
  call := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l] => triple (pilot a b c d e f g h i j k l)
    | _ => []
  decode := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l] => do
      let p : Pilot := ⟨← evOf? a, ← evOf? b, ← pathsOf? c, ← evOf? d, ← evOf? e, ← evOf? f,
        ← evOf? g, ← evOf? h, i, ← evOf? j, ← evOf? k, l⟩
      return ([evWord p.communication, evWord p.reachable, pathsWord p.exchange,
        evWord p.converging, evWord p.informed, evWord p.transfer, evWord p.coordinated,
        evWord p.mergeExpected, p.projected, evWord p.instructions, evWord p.merged, p.observed],
        p.findings)
    | _ => none

def wakeCall : Call where
  name := "wake"
  limits := [2, 2]
  base := [1, 1]
  values := [evs3, evs3]
  call := fun ws => match ws with
    | [a, b] => triple (wake a b)
    | _ => []
  decode := fun ws => match ws with
    | [a, b] => do
      let w : Wake := ⟨← evOf? a, ← evOf? b⟩
      return ([evWord w.required, evWord w.provided], w.findings)
    | _ => none

def advisoryCall : Call where
  name := "advisory"
  limits := [2, top, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  base := [1, 1000, 1, 1, 3, 3, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2]
  values := [evs3, [0, 999, 1000, 1001, wide, top], evs3, evs3, [0, 1, 2, 3, 4], [0, 1, 2, 3, 4]] ++
    List.replicate 10 evs3
  call := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] =>
      triple (advisory a b c d e f g h i j k l m n o p)
    | _ => []
  decode := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] => do
      let r : Advisory := ⟨← evOf? a, b, ← evOf? c, ← evOf? d, ← maneuverOf? e, ← maneuverOf? f,
        ← evOf? g, ← evOf? h, ← evOf? i, ← evOf? j, ← evOf? k, ← evOf? l, ← evOf? m, ← evOf? n,
        ← evOf? o, ← evOf? p⟩
      return ([evWord r.classD, r.separation, evWord r.onA, evWord r.onB,
        maneuverWord r.maneuverA, maneuverWord r.maneuverB, evWord r.opposing, evWord r.omitA,
        evWord r.omitB, evWord r.issuedA, evWord r.issuedB, evWord r.judgmentA,
        evWord r.judgmentB, evWord r.frequencyA, evWord r.frequencyB, evWord r.classA],
        r.findings)
    | _ => none

def multipleCall : Call where
  name := "multiple"
  limits := [2, 2, 2, 2, 2, 2, 2, 2, 2, top, 2, 2, 2, 2]
  base := [1, 1, 1, 1, 1, 1, 2, 0, 1, 2400, 1, 1, 1, 1]
  values := List.replicate 9 evs3 ++ [[0, 2499, 2500, 2501, wide, top]] ++ List.replicate 4 evs3
  call := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n] => triple (multiple a b c d e f g h i j k l m n)
    | _ => []
  decode := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n] => do
      let r : Multiple := ⟨← evOf? a, ← evOf? b, ← evOf? c, ← evOf? d, ← evOf? e, ← evOf? f,
        ← evOf? g, ← evOf? h, ← evOf? i, j, ← evOf? k, ← evOf? l, ← evOf? m, ← evOf? n⟩
      return ([evWord r.informedA, evWord r.informedB, evWord r.touched, evWord r.visualApplied,
        evWord r.establishedA, evWord r.establishedB, evWord r.intersect,
        evWord r.separatedUntilVisual, evWord r.parallel, r.separation,
        evWord r.orderIdentified, evWord r.separatedUntilEstablished, evWord r.sightReported,
        evWord r.instructed], r.findings)
    | _ => none

def overtakeCall : Call where
  name := "overtake"
  limits := [2, top, 2, 2, 2, 2, 2, 2]
  base := [1, 2400, 1, 1, 1, 1, 2, 2]
  values := [evs3, [0, 2499, 2500, 2501, wide, top]] ++ List.replicate 6 evs3
  call := fun ws => match ws with
    | [a, b, c, d, e, f, g, h] => triple (overtake a b c d e f g h)
    | _ => []
  decode := fun ws => match ws with
    | [a, b, c, d, e, f, g, h] => do
      let o : Overtake := ⟨← evOf? a, b, ← evOf? c, ← evOf? d, ← evOf? e, ← evOf? f, ← evOf? g,
        ← evOf? h⟩
      return ([evWord o.parallel, o.separation, evWord o.adjacent, evWord o.overtaking,
        evWord o.towerVisual, evWord o.inside, evWord o.past, evWord o.wakeRequired], o.findings)
    | _ => none

def radarCall : Call where
  name := "radar"
  limits := [5, 3, 4, top, 2, 2, 2, top, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  base := [1, 3, 0, 0, 2, 1, 1, 1499, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0]
  values := [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3, 4], [0, 499, 500, 501, wide, top],
    evs3, evs3, evs3, [0, 1499, 1500, 1501, wide, top]] ++ List.replicate 10 evs3
  call := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r] =>
      triple (radar a b c d e f g h i j k l m n o p q r)
    | _ => []
  decode := fun ws => match ws with
    | [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r] => do
      let x : Radar := ⟨← serviceOf? a, ← separationOf? b, ← findingOf? c, d, ← evOf? e,
        ← evOf? f, ← evOf? g, h, ← evOf? i, ← evOf? j, ← evOf? k, ← evOf? l, ← evOf? m,
        ← evOf? n, ← evOf? o, ← evOf? p, ← evOf? q, ← evOf? r⟩
      return ([serviceWord x.service, separationWord x.method, findingWord x.visual, x.vertical,
        evWord x.isr, evWord x.resolved, evWord x.identified, x.lateral, evWord x.courseA,
        evWord x.patternA, evWord x.courseB, evWord x.patternB, evWord x.vfrRotor,
        evWord x.otherRotor, evWord x.advisoryDue, evWord x.advisoryIssued, evWord x.alertDue,
        evWord x.alertIssued], x.findings)
    | _ => none

/-! The scenarios of the request, with the verdicts they intend: 1 met, 2 failed, 3 incomplete,
4 outside. -/

def scenarios : IO Unit := do
  intended visualCall "FL179" [179, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2] 1
  intended visualCall "FL180" [180, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2] 2
  intended visualCall "FL181" [170, 181, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2] 2
  intended visualCall "helicopter crossing an arrival in Class C"
    [170, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2] 2
  intended visualCall "helicopter following in Class C"
    [170, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 2] 1
  intended visualCall "helicopter crossing outside Class B, C, and TRSA airspace"
    [170, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 1, 1, 2, 2] 1
  intended visualCall "crossing not known" [170, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2] 3
  intended visualCall "super leader" [170, 175, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2] 2
  intended towerCall "tower method" [1, 1, 1, 1, 1, 2, 0, 2, 2, 0] 1
  intended towerCall "tower method with wake separation required" [1, 1, 1, 1, 1, 2, 0, 1, 2, 0] 2
  intended pilotCall "pilot method" [1, 1, 1, 2, 0, 2, 0, 2, 0, 0, 2, 0] 1
  intended pilotCall "pilot method without an exchange" [1, 1, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0] 2
  intended pilotCall "merge expected at 499 feet, no instructions"
    [1, 1, 1, 2, 0, 2, 0, 1, 499, 2, 2, 0] 2
  intended pilotCall "merge expected at 500 feet" [1, 1, 1, 2, 0, 2, 0, 1, 500, 2, 2, 0] 1
  intended pilotCall "merge expected at 501 feet" [1, 1, 1, 2, 0, 2, 0, 1, 501, 2, 2, 0] 1
  intended pilotCall "merged at 499 feet" [1, 1, 1, 2, 0, 2, 0, 2, 0, 0, 1, 499] 2
  intended pilotCall "merged at 500 feet" [1, 1, 1, 2, 0, 2, 0, 2, 0, 0, 1, 500] 1
  intended pilotCall "merged at 501 feet" [1, 1, 1, 2, 0, 2, 0, 2, 0, 0, 1, 501] 1
  intended advisoryCall "centerlines 999 feet apart"
    [1, 999, 1, 1, 3, 3, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2] 1
  intended advisoryCall "centerlines 1000 feet apart"
    [1, 1000, 1, 1, 3, 3, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2] 1
  intended advisoryCall "centerlines 1001 feet apart"
    [1, 1001, 1, 1, 3, 3, 1, 2, 2, 2, 2, 2, 2, 1, 1, 2] 0
  intended advisoryCall "advisory omitted to B alone"
    [1, 1000, 1, 1, 3, 3, 1, 2, 2, 1, 2, 2, 2, 1, 1, 2] 2
  intended advisoryCall "B asked to omit advisories"
    [1, 1000, 1, 1, 3, 3, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2] 1
  intended multipleCall "runways 2499 feet apart" [1, 1, 1, 1, 1, 1, 2, 0, 1, 2499, 1, 1, 1, 1] 1
  intended multipleCall "runways 2500 feet apart" [1, 1, 1, 1, 1, 1, 2, 0, 1, 2500, 1, 1, 1, 1] 4
  intended multipleCall "runways 2501 feet apart" [1, 1, 1, 1, 1, 1, 2, 0, 1, 2501, 1, 1, 1, 1] 4
  intended overtakeCall "overtake under tower-applied visual separation"
    [1, 2400, 1, 1, 1, 1, 2, 2] 1
  intended overtakeCall "prohibited overtake under pilot-applied visual separation"
    [1, 2400, 1, 1, 2, 1, 2, 2] 2
  intended overtakeCall "prohibited overtake with wake separation required"
    [1, 2400, 1, 1, 1, 1, 2, 1] 2
  intended overtakeCall "overtake at 2499 feet" [1, 2499, 1, 1, 2, 1, 2, 2] 2
  intended overtakeCall "overtake at 2500 feet" [1, 2500, 1, 1, 2, 1, 2, 2] 4
  intended radarCall "targets 1.499 NM apart"
    [1, 3, 0, 0, 2, 1, 1, 1499, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0] 1
  intended radarCall "targets 1.499 NM apart, A off its pattern"
    [1, 3, 0, 0, 2, 1, 1, 1499, 2, 2, 1, 2, 2, 2, 1, 1, 2, 0] 2
  intended radarCall "targets 1.5 NM apart, A off its pattern"
    [1, 3, 0, 0, 2, 1, 1, 1500, 2, 2, 1, 2, 2, 2, 1, 1, 2, 0] 1
  intended radarCall "targets 1.501 NM apart, A off its pattern"
    [1, 3, 0, 0, 2, 1, 1, 1501, 2, 2, 1, 2, 2, 2, 1, 1, 2, 0] 1
  intended radarCall "vertical 499 feet"
    [1, 2, 0, 499, 2, 1, 1, 1499, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0] 2
  intended radarCall "vertical 500 feet"
    [1, 2, 0, 500, 2, 1, 1, 1499, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0] 1
  intended radarCall "vertical 501 feet"
    [1, 2, 0, 501, 2, 1, 1, 1499, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0] 1
  intended radarCall "helicopter pair under §7-6-3, advisory not issued"
    [1, 3, 0, 0, 2, 1, 1, 1499, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0] 2

/-! The exchange. -/

def bools : List Bool := [false, true]

def events : List Event :=
  (bools.flatMap fun p => bools.flatMap fun d => bools.flatMap fun t => bools.map fun i =>
    Event.traffic p d t i) ++ [.sight, .instruct] ++
  (bools.flatMap fun a => bools.map fun c => Event.ack a c) ++
  (bools.flatMap fun s => bools.map fun u => Event.statement s u) ++ [.approve]

def bit (b : Bool) : UInt64 := if b then 1 else 0

def eventWord (e : Event) : UInt64 :=
  match e with
  | .traffic p d t i =>
    (1 : UInt64) ||| (bit p <<< 4) ||| (bit d <<< 5) ||| (bit t <<< 6) ||| (bit i <<< 7)
  | .sight => 2
  | .instruct => 3
  | .ack a c => (4 : UInt64) ||| (bit a <<< 4) ||| (bit c <<< 5)
  | .statement s u => (5 : UInt64) ||| (bit s <<< 4) ||| (bit u <<< 5)
  | .approve => 6

def states : List Exchange :=
  (List.range 5).flatMap fun c => (List.range 3).map fun p => ⟨c, p⟩

def stateWord (x : Exchange) : UInt64 := x.controller.toUInt64 ||| (x.pilot.toUInt64 <<< 3)

def exchangeCheck (s e : UInt64) : IO (List UInt64) := do
  let want := match states.find? (stateWord · == s), events.find? (eventWord · == e) with
    | some x, some ev => [stateWord (x.step ev), pathsWord (x.step ev).paths, 0]
    | x, ev => [0, 7, (if x.isSome then 0 else 1) ||| (if ev.isSome then 0 else 2)]
  let got := triple (exchange s e)
  unless got == want do
    throw <| IO.userError s!"exchange {s} {e}: expected {want}, got {got}"
  emit "exchange" [s, e] want
  return want

/-- A chronological history through the calls from state 0, whose final paths must be those of
`Paths.of`. -/
def history (label : String) (hs : List Event) : IO Unit := do
  let mut s : UInt64 := 0
  let mut paths : UInt64 := 0
  for e in hs do
    let r ← exchangeCheck s (eventWord e)
    s := r.headD 0
    paths := r.getD 1 0
  unless paths == pathsWord (Paths.of hs) do
    throw <| IO.userError s!"history {label}: paths {paths}, not {pathsWord (Paths.of hs)}"

def exchanges : IO Unit := do
  for x in states do
    for e in events do
      let _ ← exchangeCheck (stateWord x) (eventWord e)
  for s in [5, 6, 7, 13, 14, 15, 21, 22, 23, 24, 100, wide, top] do
    for e in [241, 2, 52, 53, 6] do
      let _ ← exchangeCheck s e
  for e in [0, 7, 8, 15, 18, 19, 22, 100, 257, 1 + 16 * 16, wide, top] do
    for s in [0, 3, 8, 20] do
      let _ ← exchangeCheck s e
  let _ ← exchangeCheck top top
  history "controller path" Demos.ATC.Terminal.Cases.controllerHistory
  history "acknowledgment before the instruction"
    [.traffic true true true true, .sight, .ack true true, .instruct]
  history "unaddressed acknowledgment"
    [.traffic true true true true, .sight, .instruct, .ack false true]
  history "acknowledgment without the call sign"
    [.traffic true true true true, .sight, .instruct, .ack true false]
  history "traffic information without the type"
    [.traffic true true false true, .sight, .instruct, .ack true true]
  history "pilot path" [.statement true true, .approve]
  history "approval before the statement" [.approve, .statement true true]
  history "statement without the undertaking" [.statement true false, .approve]
  history "both paths" [.statement true true, .traffic true true true true, .sight, .approve,
    .instruct, .ack true true]
  let mut seed : UInt64 := 7
  for n in List.range 60 do
    let mut hs : List Event := []
    for _ in List.range (n % 9) do
      seed := lcg seed
      hs := hs ++ [events.getD ((seed >>> 33) % events.length.toUInt64).toNat .approve]
    history s!"drawn {n}" hs

/-! The joint condition. -/

/-- The findings each position of a call's findings word can hold: `need` gives met, failed, or
incomplete; `need` of a comparison gives met or failed; a gate gives not applicable, met, failed,
or incomplete. -/
def needs : List Finding := [.met, .failed, .incomplete]

def compared : List Finding := [.met, .failed]

def gated : List Finding := [.na, .met, .failed, .incomplete]

def visualShape : List (List Finding) := compared :: List.replicate 11 needs

def towerShape : List (List Finding) := [needs, needs, needs, needs, needs, gated, needs, gated]

def pilotShape : List (List Finding) := [needs, needs, compared, gated, gated, gated, gated]

/-- The findings of a word that holds what each position can hold. -/
def shaped (w : UInt64) (shape : List (List Finding)) : Option (List Finding) := do
  let fs ← unpack w shape.length
  if (fs.zip shape).all fun (f, s) => s.contains f then some fs else none

def jointCheck (common method kind : UInt64) : IO (List UInt64) := do
  let c? := shaped common visualShape
  let m? := if kind == 1 then shaped method towerShape
    else if kind == 2 then shaped method pilotShape else none
  let want := match c?, m?, kind == 1 || kind == 2 with
    | some cs, some ms, true =>
      [findingWord (verdictOf (cs ++ ms)),
        findingWord (verdictOf cs) ||| (findingWord (verdictOf ms) <<< 3), 0]
    | c, m, k =>
      [7, 0, (if c.isSome then 0 else 1) ||| (if m.isSome then 0 else 2) ||| (if k then 0 else 4)]
  let got := triple (joint common method kind)
  unless got == want do
    throw <| IO.userError s!"joint {common} {method} {kind}: expected {want}, got {got}"
  emit "joint" [common, method, kind] want
  return want

def decoded (c : Call) (ws : List UInt64) : List Finding :=
  match c.decode ws with | some (_, fs) => fs | none => []

def joints : IO Unit := do
  let vs := (drawn visualCall 11 40).map (decoded visualCall)
  let ts := (drawn towerCall 12 40).map (decoded towerCall)
  let ps := (drawn pilotCall 13 40).map (decoded pilotCall)
  for (v, t) in vs.zip ts do
    let _ ← jointCheck (pack v) (pack t) 1
  for (v, p) in vs.zip ps do
    let _ ← jointCheck (pack v) (pack p) 2
  let v0 := decoded visualCall visualCall.base
  let t0 := decoded towerCall towerCall.base
  let p0 := decoded pilotCall pilotCall.base
  let r ← jointCheck (pack v0) (pack t0) 1
  unless r.head? == some 1 do throw <| IO.userError "the scenario pair under the tower method"
  let r ← jointCheck (pack v0) (pack p0) 2
  unless r.head? == some 1 do throw <| IO.userError "the scenario pair under the pilot method"
  let v1 := decoded visualCall (setAt visualCall.base 0 180)
  let r ← jointCheck (pack v1) (pack t0) 1
  unless r.head? == some 2 do throw <| IO.userError "FL180 under the tower method"
  let r ← jointCheck (pack v1) (pack p0) 2
  unless r.head? == some 2 do throw <| IO.userError "FL180 under the pilot method"
  for (vs, k) in visualCall.values.zip (List.range visualCall.values.length) do
    for w in vs do
      let v := decoded visualCall (setAt visualCall.base k w)
      let _ ← jointCheck (pack v) (pack t0) 1
      let _ ← jointCheck (pack v) (pack p0) 2
  for (vs, k) in towerCall.values.zip (List.range towerCall.values.length) do
    for w in vs do
      let _ ← jointCheck (pack v0) (pack (decoded towerCall (setAt towerCall.base k w))) 1
  for (vs, k) in pilotCall.values.zip (List.range pilotCall.values.length) do
    for w in vs do
      let _ ← jointCheck (pack v0) (pack (decoded pilotCall (setAt pilotCall.base k w))) 2
  for k in List.range 12 do
    for d in [5, 7] do
      let shift := (3 * k).toUInt64
      let w := (pack v0 &&& ~~~((7 : UInt64) <<< shift)) ||| (d <<< shift)
      let _ ← jointCheck w (pack t0) 1
  for k in List.range 8 do
    let shift := (3 * k).toUInt64
    let _ ← jointCheck (pack v0) ((pack t0 &&& ~~~((7 : UInt64) <<< shift)) ||| (5 <<< shift)) 1
    let _ ← jointCheck (pack v0) ((pack p0 &&& ~~~((7 : UInt64) <<< shift)) ||| (6 <<< shift)) 2
  for k in List.range 12 do
    for d in [0, 3, 4] do
      let shift := (3 * k).toUInt64
      let _ ← jointCheck ((pack v0 &&& ~~~((7 : UInt64) <<< shift)) ||| (d <<< shift)) (pack t0) 1
  for k in List.range 8 do
    for d in [0, 4] do
      let shift := (3 * k).toUInt64
      let _ ← jointCheck (pack v0) ((pack t0 &&& ~~~((7 : UInt64) <<< shift)) ||| (d <<< shift)) 1
  for k in List.range 7 do
    for d in [0, 3, 4] do
      let shift := (3 * k).toUInt64
      let _ ← jointCheck (pack v0) ((pack p0 &&& ~~~((7 : UInt64) <<< shift)) ||| (d <<< shift)) 2
  let _ ← jointCheck (pack v0) 0 1
  let _ ← jointCheck 0 (pack t0) 1
  let _ ← jointCheck (pack v0) 0 2
  let _ ← jointCheck (pack v0) (pack t0) 2
  for common in [5, 7, 8 * 5, 68719476736, wide * 16, top] do
    let _ ← jointCheck common (pack t0) 1
  for method in [5, 16777216, 2097152, 2097152 * 3, top] do
    let _ ← jointCheck (pack v0) method 1
    let _ ← jointCheck (pack v0) method 2
  for kind in [0, 3, 4, wide, top] do
    let _ ← jointCheck (pack v0) (pack t0) kind
  let _ ← jointCheck top top top

def cases : IO Unit := do
  sweep visualCall 1
  sweep towerCall 2
  sweep pilotCall 3
  sweep wakeCall 4
  sweep advisoryCall 5
  sweep multipleCall 6
  sweep overtakeCall 7
  sweep radarCall 8
  scenarios
  exchanges
  joints

end TestSupport.ATC.Terminal
