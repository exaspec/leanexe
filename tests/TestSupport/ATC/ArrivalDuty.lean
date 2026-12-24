module

public import Demos.ATC.ArrivalDuty
public import Demos.ATC.ArrivalDutyWords

@[expose] public section

/-! Cases of the arrival duty exports.  A reference host builds each case as typed facts, derives
the words of each call by its own tables (`factWord`, `wakeWordOf`, `triggerWords`, `kindWord`),
and takes the expected replies from the specification's predicates through `codeWhere`, which
requires exactly one judgment: `Triggered`, the four `Advisory` items, `Separation.Radar`, `Visual`,
`Wind`, and `Assist.Duty`.  The interval method's judgment comes from the host's own reading of
the required interval against the range (`intervalOf`), and the interval and duty replies from
`Judged` of the specification's rules on it.  None of these reads the export functions.  The raw
cases send malformed words, whose replies are 0. -/

namespace TestSupport.ATC.ArrivalDuty

open Demos.ATC (WakeClass)
open Demos.ATC.ArrivalDuty

def judgments : List Judgment := [.met, .failed, .pending, .unknown, .inconsistent, .notApplicable]

def codeOf : Judgment → UInt64
  | .met => 1 | .failed => 2 | .pending => 3 | .unknown => 4 | .inconsistent => 5
  | .notApplicable => 6

/-- The code of the one judgment that `P` gives, and 0 when it gives none or several. -/
def codeWhere (P : Judgment → Prop) [DecidablePred P] : UInt64 :=
  match judgments.filter fun j => decide (P j) with
  | [j] => codeOf j
  | _ => 0

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def results (ws : List UInt64) : String := " ".intercalate (ws.map toString)

def check (what : String) (expected result : List UInt64) : IO Unit := do
  unless expected == result do
    throw <| IO.userError s!"{what}: expected {expected}, got {result}"

def top : UInt64 := 18446744073709551615

def facts : List Fact := [.unknown, .yes, .no, .conflict]

def factWord : Fact → UInt64
  | .unknown => 0 | .yes => 1 | .no => 2 | .conflict => 3

def wakes : List WakeClass := [.A, .B, .C, .D, .E, .F, .G, .H, .I]

def wakeWordOf : WakeClass → UInt64
  | .A => 1 | .B => 2 | .C => 3 | .D => 4 | .E => 5 | .F => 6 | .G => 7 | .H => 8 | .I => 9

def line (name kind : String) (ws expected : List UInt64) : String :=
  s!"atcArrivalDuty|{name}|{kind}|{args ws}|{results expected}|0|0"

/-! ## Triggers -/

def relationWord : Relation → UInt64
  | .unknown => 0 | .same => 1 | .parallel => 2 | .other => 3

/-- The tag and the three words of a trigger. -/
def triggerWords : Trigger → List UInt64
  | .sameOrClose r none => [1, relationWord r, 0, 0]
  | .sameOrClose r (some g) => [1, relationWord r, g.toUInt64, 1]
  | .crossingDeparture c r w => [2, factWord c, factWord r, factWord w]
  | .vfrCrossing v i => [3, factWord v, factWord i, 0]

def triggerCall (ws : List UInt64) (expected : UInt64) : IO Unit := do
  let result := match ws with
    | [t, f, l, a, b, c] => Demos.ATC.ArrivalDuty.Words.trigger t f l a b c
    | _ => 0
  check s!"trigger {ws}" [expected] [result]
  IO.println (line "trigger" "i64" ws [expected])

/-- A trigger for the follower `f` behind the leader `l`, with the reply that the case intends
when given. -/
def trigger (f l : WakeClass) (t : Trigger) (intended : Option UInt64 := none) : IO UInt64 := do
  let tw := triggerWords t
  let expected := codeWhere (Triggered f l t)
  if let some i := intended then
    unless i == expected do
      throw <| IO.userError s!"{repr t} {repr f} {repr l}: the specification gives {expected}"
  triggerCall ([tw[0]!, wakeWordOf f, wakeWordOf l] ++ tw.drop 1) expected
  return expected

def triggers : IO Unit := do
  for f in wakes do
    for l in wakes do
      for t in [Trigger.sameOrClose .same none, .sameOrClose .parallel (some 2499),
          .sameOrClose .parallel (some 2500), .sameOrClose .parallel none,
          .sameOrClose .unknown none, .sameOrClose .other none,
          .crossingDeparture .yes .yes .yes, .vfrCrossing .yes .yes] do
        discard <| trigger f l t
  for c in facts do
    for r in facts do
      for w in facts do
        discard <| trigger .A .B (.crossingDeparture c r w)
  for v in facts do
    for i in facts do
      discard <| trigger .I .E (.vfrCrossing v i)
  -- Boundaries and groups that the cases name.
  discard <| trigger .B .A (.sameOrClose .parallel (some 2499)) (some 1)
  discard <| trigger .B .A (.sameOrClose .parallel (some 2500)) (some 6)
  discard <| trigger .D .C (.sameOrClose .same none) (some 6)
  discard <| trigger .A .B (.crossingDeparture .yes .yes .yes) (some 1)
  discard <| trigger .H .E (.vfrCrossing .yes .yes) (some 6)

/-! ## The advisory -/

def advisoryWords (app : Judgment) (m : Advisory) : List UInt64 :=
  [codeOf app, factWord m.toFollower, factWord m.aboutLeader, factWord m.caution,
    factWord m.position, factWord m.altitude, factWord m.direction, factWord m.altitudeKnown,
    factWord m.complete, factWord m.closed]

def advisoryCall (ws expected : List UInt64) : IO Unit := do
  let result := match ws with
    | [a, b, c, d, e, f, g, h, i, j] =>
      let r := Demos.ATC.ArrivalDuty.Words.advisory a b c d e f g h i j
      [r.1, r.2.1, r.2.2.1, r.2.2.2]
    | _ => []
  check s!"advisory {ws}" expected result
  IO.println (line "advisory" "list:i64,i64,i64,i64" ws expected)

/-- The four items under the trigger's judgment `app`. -/
def advisory (app : Judgment) (m : Advisory) (intended : Option (List UInt64) := none) :
    IO Unit := do
  let a := app.fact
  let expected := [codeWhere (m.Caution a), codeWhere (m.Position a), codeWhere (m.Altitude a),
    codeWhere (m.Direction a)]
  if let some i := intended then
    unless i == expected do
      throw <| IO.userError s!"{repr m}: the specification gives {expected}"
  advisoryCall (advisoryWords app m) expected

def full : Advisory := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

def advisories : IO Unit := do
  for app in [Judgment.met, .notApplicable, .unknown, .inconsistent] do
    for c in facts do
      for complete in facts do
        for closed in facts do
          advisory app { full with caution := c, complete := complete, closed := closed }
    for alt in facts do
      for known in facts do
        for complete in [Fact.yes, .no] do
          for closed in [Fact.yes, .no] do
            let m := { full with altitude := alt, altitudeKnown := known }
            advisory app { m with complete := complete, closed := closed }
    for tf in facts do
      for ab in facts do
        advisory app { full with toFollower := tf, aboutLeader := ab }
  -- An advisory to the other aircraft, about the wrong traffic, and missing items.
  advisory .met { full with toFollower := .no } (some [2, 2, 2, 2])
  advisory .met { full with aboutLeader := .no } (some [2, 2, 2, 2])
  advisory .met { full with position := .no, complete := .no } (some [1, 4, 1, 1])
  advisory .met { full with altitude := .no, altitudeKnown := .no } (some [1, 1, 6, 1])
  advisory .met { full with altitude := .no, altitudeKnown := .unknown } (some [1, 1, 4, 1])
  -- The advisory on the reply of a real trigger call.
  for (f, l, t) in [(WakeClass.B, WakeClass.A, Trigger.sameOrClose .same none),
      (.A, .B, .crossingDeparture .yes .yes .unknown), (.H, .E, .vfrCrossing .yes .yes)] do
    let reply ← trigger f l t
    let app := judgments.find? (fun j => codeOf j == reply) |>.getD .unknown
    advisory app { full with direction := .no }

/-! ## Separation on a crossing runway -/

/-- The host's own reading of the interval method: whether every interval in the range is at least
the required one, every one is below it, or neither, by testing each second of the range, which
`separation` requires to be nonempty. -/
def intervalOf (f l : WakeClass) (range : Option (Nat × Nat)) : Judgment :=
  match Required f l with
  | none => .notApplicable
  | some s =>
    match range with
    | none => .unknown
    | some (lo, hi) =>
      let ts := List.range' lo (hi + 1 - lo)
      if ts.all (s ≤ ·) then .met else if ts.all (· < s) then .failed else .unknown

def separationWords (s : Separation) : List UInt64 :=
  let (timed, lo, hi) := match s.range with
    | none => ((0 : UInt64), (0 : UInt64), (0 : UInt64))
    | some (lo, hi) => (1, lo.toUInt64, hi.toUInt64)
  [factWord s.applies, factWord s.radar, factWord s.closed, wakeWordOf s.follower,
    wakeWordOf s.leader, timed, lo, hi]

def separationCall (ws expected : List UInt64) : IO Unit := do
  let result := match ws with
    | [a, b, c, d, e, f, g, h] =>
      let r := Demos.ATC.ArrivalDuty.Words.separation a b c d e f g h
      [r.1, r.2.1, r.2.2]
    | _ => []
  check s!"separation {ws}" expected result
  IO.println (line "separation" "list:i64,i64,i64" ws expected)

def separation (s : Separation) (intended : Option (List UInt64) := none) : IO Unit := do
  if let some (lo, hi) := s.range then
    unless lo ≤ hi do
      throw <| IO.userError s!"{repr s}: a typed range needs its low end at most its high end"
  let iv := intervalOf s.follower s.leader s.range
  let expected := [codeWhere s.Radar, codeWhere (Judged (intervalRule iv) [s.applies]),
    codeWhere (Judged (separationRule iv) [s.applies, s.radar, s.closed])]
  if let some i := intended then
    unless i == expected do
      throw <| IO.userError s!"{repr s}: the specification gives {expected}"
  separationCall (separationWords s) expected

def separations : IO Unit := do
  for f in wakes do
    for l in wakes do
      for range in [none, some (119, 119), some (120, 120), some (179, 179), some (180, 180),
          some (170, 190), some (119, 120), some (179, 180), some (180, 181)] do
        separation ⟨.yes, .no, .yes, f, l, range⟩
  for a in facts do
    for r in facts do
      for c in facts do
        for range in [some (60, 60), some (200, 200), some (170, 190), none] do
          separation ⟨a, r, c, .B, .A, range⟩
  -- Boundaries, the two methods, and an unlisted pair.
  separation ⟨.yes, .no, .yes, .B, .A, some (179, 179)⟩ (some [2, 2, 2])
  separation ⟨.yes, .no, .yes, .B, .A, some (180, 180)⟩ (some [2, 1, 1])
  separation ⟨.yes, .no, .yes, .C, .B, some (119, 119)⟩ (some [2, 2, 2])
  separation ⟨.yes, .no, .yes, .C, .B, some (120, 120)⟩ (some [2, 1, 1])
  separation ⟨.yes, .no, .yes, .B, .A, some (170, 190)⟩ (some [2, 4, 4])
  separation ⟨.yes, .yes, .yes, .B, .A, some (60, 60)⟩ (some [1, 2, 1])
  separation ⟨.yes, .no, .yes, .A, .B, some (500, 500)⟩ (some [2, 6, 2])
  separation ⟨.yes, .no, .yes, .B, .A, some (179, 180)⟩ (some [2, 4, 4])
  separation ⟨.yes, .no, .no, .B, .A, some (170, 190)⟩ (some [3, 4, 4])

/-! ## Visual separation -/

def visualCall (ws expected : List UInt64) : IO Unit := do
  let result := match ws with
    | [a, b, c, d, e] =>
      let r := Demos.ATC.ArrivalDuty.Words.visual a b c d e
      [r.1, r.2]
    | _ => []
  check s!"visual {ws}" expected result
  IO.println (line "visual" "list:i64,i64" ws expected)

def visuals : IO Unit := do
  for a in facts do
    for i in facts do
      for adv in facts do
        for c in facts do
          for l in [Fact.yes, .no] do
            let v : Visual := ⟨a, i, adv, c, l⟩
            visualCall [factWord a, factWord i, factWord adv, factWord c, factWord l]
              [codeWhere v.Instructions, codeWhere v.Advisories]

/-! ## Runway and wind on a military clearance -/

def kinds : List Kind :=
  [.unknown, .land, .touchAndGo, .stopAndGo, .lowApproach, .option, .continue, .other]

def kindWord : Kind → UInt64
  | .unknown => 0 | .land => 1 | .touchAndGo => 2 | .stopAndGo => 3 | .lowApproach => 4
  | .option => 5 | .continue => 6 | .other => 7

def windWords (w : Wind) : List UInt64 :=
  [factWord w.military, kindWord w.kind, factWord w.addressed, factWord w.runway,
    factWord w.direction, factWord w.velocity, factWord w.calm, factWord w.calmCounts,
    factWord w.complete]

def windCall (ws expected : List UInt64) : IO Unit := do
  let result := match ws with
    | [a, b, c, d, e, f, g, h, i] =>
      let r := Demos.ATC.ArrivalDuty.Words.wind a b c d e f g h i
      [r.1, r.2.1, r.2.2]
    | _ => []
  check s!"wind {ws}" expected result
  IO.println (line "wind" "list:i64,i64,i64" ws expected)

def wind (w : Wind) : IO Unit :=
  windCall (windWords w) [codeWhere w.Runway, codeWhere w.Direction, codeWhere w.Velocity]

def windAll : Wind := ⟨.yes, .land, .yes, .yes, .yes, .yes, .no, .no, .yes⟩

def winds : IO Unit := do
  for m in facts do
    for k in kinds do
      for a in [Fact.yes, .no, .unknown] do
        wind { windAll with military := m, kind := k, addressed := a, velocity := .no }
  for d in facts do
    for calm in facts do
      for counts in facts do
        for c in [Fact.yes, .no] do
          let w := { windAll with direction := d, velocity := .no, complete := c }
          wind { w with calm := calm, calmCounts := counts }
  for r in facts do
    for v in facts do
      wind { windAll with runway := r, velocity := v }

/-! ## Assistance -/

def assistCall (ws : List UInt64) (expected : UInt64) : IO Unit := do
  let result := match ws with
    | [a, b, c, d, e] => Demos.ATC.ArrivalDuty.Words.assist a b c d e
    | _ => 0
  check s!"assist {ws}" [expected] [result]
  IO.println (line "assist" "i64" ws [expected])

def assists : IO Unit := do
  for w in facts do
    for e in facts do
      for p in facts do
        for l in facts do
          for v in [Fact.yes, .no] do
            let a : Assist := ⟨w, e, p, l, v⟩
            assistCall [factWord w, factWord e, factWord p, factWord l, factWord v]
              (codeWhere a.Duty)

/-! ## Malformed words -/

def malformed : IO Unit := do
  for ws in [[0, 2, 1, 1, 0, 0], [4, 2, 1, 1, 0, 0], [top, 2, 1, 1, 0, 0], [1, 0, 1, 1, 0, 0],
      [1, 2, 10, 1, 0, 0], [1, top, 1, 1, 0, 0], [1, 2, 1, 4, 0, 0], [1, 2, 1, 1, 100, 1],
      [1, 2, 1, 2, 100, 0], [1, 2, 1, 2, 100, 2], [2, 1, 2, 4, 1, 1], [2, 1, 2, 1, top, 1],
      [3, 9, 5, 1, 1, 1], [3, 9, 5, 1, 4, 0]] do
    triggerCall ws 0
  for ws in [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [3, 1, 1, 1, 1, 1, 1, 1, 1, 1], [7, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      [top, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 4, 1, 1, 1, 1, 1, 1, 1, 1],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, top]] do
    advisoryCall ws [0, 0, 0, 0]
  for ws in [[4, 2, 1, 2, 1, 1, 180, 180], [1, 2, 1, 0, 1, 1, 180, 180],
      [1, 2, 1, 2, 10, 1, 180, 180], [1, 2, 1, 2, 1, 2, 180, 180], [1, 2, 1, 2, 1, 0, 180, 180],
      [1, 2, 1, 2, 1, 1, 190, 170], [1, 2, 1, 2, 1, 1, top, 0]] do
    separationCall ws [0, 0, 0]
  for ws in [[4, 1, 1, 1, 1], [1, 1, 1, 1, top]] do
    visualCall ws [0, 0]
  for ws in [[1, 8, 1, 1, 1, 1, 2, 2, 1], [1, top, 1, 1, 1, 1, 2, 2, 1],
      [1, 1, 4, 1, 1, 1, 2, 2, 1], [1, 1, 1, 1, 1, 1, 2, 2, 4]] do
    windCall ws [0, 0, 0]
  for ws in [[4, 1, 1, 1, 1], [1, 1, 1, 1, 4], [1, 1, 1, 1, top]] do
    assistCall ws 0

def cases : IO Unit := do
  triggers
  advisories
  separations
  visuals
  winds
  assists
  malformed

end TestSupport.ATC.ArrivalDuty
