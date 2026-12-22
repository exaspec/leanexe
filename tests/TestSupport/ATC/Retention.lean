module

public import Demos.ATC.Retention

@[expose] public section

/-! Cases of the retention export.  A reference host writes each row's words with its own tables,
takes the expected findings word from the specification's `finding` for each rule and the
expected disposition word from `Retain`, `Undetermined`, `Contradictory`, `Incomplete`, and
`TermsEnded`, and packs both with its own layout.  The reference host uses none of the program's
functions or encoders, and the module calls `retention` only to compare its result with the
expected one before it prints each line.  A raw word list is valid when the host's decoder reads
it as a row that passes the host's check of `Row.Canonical`, and every other list expects 0 and
0.  The cases cover the scenarios of `Demos/ATC/RetentionCases.lean`, every class with each
canonical setting of its facts and each clock at unknown, running, 0, one interval short of its
term, its term, the largest count, and inconsistent, the evidence of maintenance, content,
request, and inventory in every combination on three rows, malformed words in every position, and
words that differ from valid ones only above bit 31. -/

namespace TestSupport.ATC.Retention

open Demos.ATC.Retention

def kinds : List Kind :=
  [.personnel, .rescue, .fuelInspection, .fuelTraining, .selfInspection, .access, .incident,
    .condition, .risk, .communication]

def kindWord (k : Kind) : UInt64 :=
  match k with
  | .personnel => 1 | .rescue => 2 | .fuelInspection => 3 | .fuelTraining => 4
  | .selfInspection => 5 | .access => 6 | .incident => 7 | .condition => 8 | .risk => 9
  | .communication => 10

def factsWord (f : Facts) : UInt64 :=
  (if f.aircraft then 1 else 0) + (if f.vehicle then 2 else 0) + (if f.pedestrian then 4 else 0) +
    (if f.recent then 8 else 0) + (if f.mitigations then 16 else 0)

def allFacts : List Facts :=
  (List.range 32).map fun n =>
    ⟨n % 2 == 1, n / 2 % 2 == 1, n / 4 % 2 == 1, n / 8 % 2 == 1, n / 16 % 2 == 1⟩

def evidences : List Evidence := [.unknown, .yes, .no, .inconsistent]

def evidenceWord (e : Evidence) : UInt64 :=
  match e with | .unknown => 0 | .yes => 1 | .no => 2 | .inconsistent => 3

def clockWords (c : Clock) : UInt64 × UInt64 :=
  match c with
  | .unknown => (0, 0) | .running => (1, 0) | .elapsed n => (2, n) | .inconsistent => (3, 0)

def requests : List Request :=
  [.absent, .outstanding, .furnished, .refused, .unknown, .inconsistent]

def requestWord (q : Request) : UInt64 :=
  match q with
  | .absent => 0 | .outstanding => 1 | .furnished => 2 | .refused => 3 | .unknown => 4
  | .inconsistent => 5

def inventories : List Inventory := [.incomplete, .complete, .other]

def inventoryWord (v : Inventory) : UInt64 :=
  match v with | .incomplete => 0 | .complete => 1 | .other => 2

def findingCode (f : Finding) : UInt64 :=
  match f with
  | .notApplicable => 0 | .met => 1 | .pending => 2 | .elapsed => 3 | .failed => 4
  | .unknown => 5 | .inconsistent => 6

def words (r : Row) : List UInt64 :=
  [kindWord r.kind, factsWord r.facts, evidenceWord r.held, evidenceWord r.content,
    (clockWords r.primary).1, (clockWords r.primary).2, (clockWords r.secondary).1,
    (clockWords r.secondary).2, requestWord r.request, inventoryWord r.inventory]

/-- The host's check of `Row.Canonical`. -/
def canonical (r : Row) : Bool :=
  (!(r.facts.aircraft || r.facts.vehicle || r.facts.pedestrian) || r.kind == .incident) &&
    (!r.facts.recent || r.kind == .access || r.kind == .incident) &&
    (!r.facts.mitigations || r.kind == .risk) &&
    (decide (Applies r .trainingContent) || decide (Applies r .incidentContent) ||
      r.content == .unknown) &&
    (decide (Applies r .general) || r.primary == .unknown) &&
    (decide (Applies r .trainingTerm) || decide (Applies r .incidentTerm) ||
      (r.kind == .risk && r.facts.mitigations) || r.secondary == .unknown)

/-- The expected findings word and disposition word from the specification. -/
def expected (r : Row) : UInt64 × UInt64 :=
  let rules : List Rule :=
    [.general, .trainingContent, .trainingTerm, .incidentContent, .incidentTerm, .furnish]
  let findings := (rules.zip (List.range 6)).foldl
    (fun acc (rule, i) => acc + findingCode (finding r rule) * (8 ^ i).toUInt64) 0
  let disposition := (if decide (Retain r) then 1 else 0) +
    (if decide (Undetermined r) then 2 else 0) + (if decide (Contradictory r) then 4 else 0) +
    (if decide (Incomplete r) then 8 else 0) + (if decide (TermsEnded r) then 16 else 0)
  (findings, disposition)

def clockOf (s n : UInt64) : Option Clock :=
  if s == 0 && n == 0 then some .unknown
  else if s == 1 && n == 0 then some .running
  else if s == 2 then some (.elapsed n)
  else if s == 3 && n == 0 then some .inconsistent
  else none

/-- The host's decoder: the row whose words these are, if it is canonical. -/
def decodeRow (ws : List UInt64) : Option Row :=
  match ws with
  | [k, f, h, c, p, pc, s, sc, q, v] => do
    let kind ← kinds.find? (kindWord · == k)
    let facts ← allFacts.find? (factsWord · == f)
    let held ← evidences.find? (evidenceWord · == h)
    let content ← evidences.find? (evidenceWord · == c)
    let primary ← clockOf p pc
    let secondary ← clockOf s sc
    let request ← requests.find? (requestWord · == q)
    let inventory ← inventories.find? (inventoryWord · == v)
    let r : Row := ⟨kind, facts, held, content, primary, secondary, request, inventory⟩
    if canonical r then some r else none
  | _ => none

def line (ws : List UInt64) (out : UInt64 × UInt64) : String :=
  let args := " ".intercalate (ws.map fun w => s!"i64:{w}")
  s!"atcRetention|retention|list:i64,i64|{args}|{out.1} {out.2}|0|0"

def call (ws : List UInt64) : UInt64 × UInt64 :=
  match ws with
  | [k, f, h, c, p, pc, s, sc, q, v] => retention k f h c p pc s sc q v
  | _ => (0, 0)

/-- One raw word list against the host's expectation. -/
def checkWords (ws : List UInt64) : IO Unit := do
  let want := match decodeRow ws with
    | some r => expected r
    | none => (0, 0)
  let got := call ws
  unless got == want do
    throw <| IO.userError s!"{ws}: expected {want}, got {got}"
  IO.println (line ws want)

/-- One typed row, which must be canonical and decode from its words, with an optional intended
result. -/
def checkRow (r : Row) (intended : Option (UInt64 × UInt64) := none) : IO Unit := do
  unless canonical r do
    throw <| IO.userError s!"{repr r} is not canonical"
  unless decodeRow (words r) == some r do
    throw <| IO.userError s!"{repr r} does not decode from its words"
  if let some i := intended then
    unless expected r == i do
      throw <| IO.userError s!"{repr r}: the specification gives {expected r}, not {i}"
  checkWords (words r)

def bare : Facts := ⟨false, false, false, false, false⟩

def plain (k : Kind) (c : Clock) : Row := ⟨k, bare, .yes, .unknown, c, .unknown, .absent, .complete⟩

def top : UInt64 := 18446744073709551615

/-- The scenarios of the cases module, with the results that they intend. -/
def scenarios : IO Unit := do
  for k in kinds.filter (· != .incident) do
    checkRow (plain k (.elapsed (k.months - 1).toUInt64)) (some (2, 1))
    checkRow (plain k (.elapsed k.months.toUInt64)) (some (3, 16))
  checkRow { plain .incident (.elapsed 11) with facts := { bare with aircraft := true } }
    (some (2562, 1))
  checkRow { plain .incident (.elapsed 12) with facts := { bare with aircraft := true } }
    (some (2563, 16))
  let mit : Facts := { bare with mitigations := true }
  checkRow { plain .risk (.elapsed 36) with facts := mit, secondary := .elapsed 11 } (some (2, 1))
  checkRow { plain .risk (.elapsed 36) with facts := mit, secondary := .elapsed 12 } (some (3, 16))
  checkRow { plain .risk (.elapsed 40) with facts := mit, secondary := .elapsed 5 } (some (2, 1))
  checkRow { plain .risk (.elapsed 10) with facts := mit, secondary := .elapsed 20 } (some (2, 1))
  checkRow { plain .risk (.elapsed 40) with facts := mit, secondary := .unknown } (some (5, 2))
  checkRow { plain .risk (.elapsed 10) with facts := mit, secondary := .unknown } (some (2, 1))
  checkRow { plain .risk .inconsistent with facts := mit, secondary := .running } (some (6, 5))
  checkRow { plain .risk .inconsistent with facts := mit, secondary := .unknown } (some (6, 4))
  let access : Row := { plain .access (.elapsed 30) with
    facts := { bare with recent := true }, content := .yes }
  checkRow { access with secondary := .running } (some (139, 1))
  checkRow { access with secondary := .elapsed 23 } (some (139, 1))
  checkRow { access with secondary := .elapsed 24 } (some (203, 16))
  checkRow { access with secondary := .unknown } (some (331, 2))
  checkRow { access with secondary := .inconsistent } (some (395, 4))
  checkRow { access with content := .no, secondary := .running } (some (163, 1))
  checkRow (plain .access (.elapsed 23)) (some (2, 1))
  let ped : Row := { plain .incident .unknown with
    facts := { bare with pedestrian := true, recent := true }, content := .yes }
  checkRow { ped with secondary := .elapsed 11 } (some (8704, 1))
  checkRow { ped with secondary := .elapsed 12 } (some (12800, 16))
  checkRow { plain .incident .unknown with facts := { bare with pedestrian := true } }
    (some (2560, 16))
  checkRow { plain .incident .unknown with
    facts := { bare with pedestrian := true }, content := .no } (some (2048, 16))
  checkRow { plain .incident .unknown with facts := { bare with recent := true } } (some (0, 16))
  checkRow { plain .incident (.elapsed 11) with facts := { bare with vehicle := true } }
    (some (2562, 1))
  checkRow { plain .incident (.elapsed 12) with
    facts := { bare with vehicle := true, recent := true }, content := .yes,
    secondary := .elapsed 12 } (some (12803, 16))
  checkRow { plain .incident (.elapsed 12) with
    facts := { bare with aircraft := true, recent := true }, content := .yes,
    secondary := .elapsed 11 } (some (8707, 1))
  checkRow { plain .condition (.elapsed 12) with request := .outstanding } (some (65539, 16))
  checkRow { plain .condition (.elapsed 5) with request := .furnished } (some (32770, 1))
  checkRow { plain .condition (.elapsed 5) with request := .refused } (some (131074, 1))
  checkRow { plain .condition (.elapsed 5) with held := .no } (some (4, 1))
  checkRow { plain .condition (.elapsed 5) with held := .unknown } (some (5, 1))
  checkRow { plain .condition (.elapsed 12) with held := .unknown } (some (3, 16))
  checkRow { plain .condition (.elapsed 5) with held := .inconsistent } (some (6, 1))
  checkRow (plain .condition .inconsistent) (some (6, 4))
  checkRow (plain .condition .unknown) (some (5, 2))
  checkRow { plain .condition (.elapsed 12) with inventory := .incomplete } (some (3, 8))
  checkRow { plain .condition (.elapsed 12) with inventory := .other } (some (3, 1))
  checkRow (plain .condition (.elapsed top)) (some (3, 16))
  checkRow (plain .condition (.elapsed 0x100000003)) (some (3, 16))
  checkRow { plain .incident .unknown with
    facts := { bare with pedestrian := true }, held := .no, request := .outstanding }
    (some (68096, 16))

/-- The clock values that the sweep gives a clock with the term `t`. -/
def clockValues (t : Nat) : List Clock :=
  [.unknown, .running, .elapsed 0, .elapsed (t - 1).toUInt64, .elapsed t.toUInt64,
    .elapsed top, .inconsistent]

/-- Every class with each canonical setting of its facts and every pair of clock values that its
rules read, with the record maintained and its content present. -/
def sweep : IO Unit := do
  for k in kinds do
    for f in allFacts do
      let base : Row := ⟨k, f, .yes, .unknown, .unknown, .unknown, .absent, .complete⟩
      if canonical base then
        let r0 : Row := { base with
          content := if decide (Applies base .trainingContent) ||
            decide (Applies base .incidentContent) then .yes else .unknown }
        let primaries := if decide (Applies r0 .general) then clockValues k.months else [.unknown]
        let secondTerm := if k == .access then 24 else 12
        let reads := decide (Applies r0 .trainingTerm) || decide (Applies r0 .incidentTerm) ||
          (k == .risk && f.mitigations)
        let secondaries := if reads then clockValues secondTerm else [.unknown]
        for p in primaries do
          for s in secondaries do
            checkRow { r0 with primary := p, secondary := s }

/-- Every combination of the evidence of maintenance, content, request, and inventory on three
rows: a class 8 record with a running term, class 6 training under 139.329(f)(1) during access,
and an incident with a pedestrian alone at its last month. -/
def evidenceSweep : IO Unit := do
  let rows : List Row :=
    [plain .condition (.elapsed 5),
      { plain .access (.elapsed 30) with
        facts := { bare with recent := true }, secondary := .running },
      { plain .incident .unknown with
        facts := { bare with pedestrian := true, recent := true }, secondary := .elapsed 11 }]
  for r in rows do
    for h in evidences do
      for c in (if decide (Applies r .trainingContent) || decide (Applies r .incidentContent)
          then evidences else [.unknown]) do
        for q in requests do
          for v in inventories do
            checkRow { r with held := h, content := c, request := q, inventory := v }

/-- Malformed words in every position of three valid rows, and words that no applicable rule
reads. -/
def malformed : IO Unit := do
  let valid : List (List UInt64) :=
    [[8, 0, 1, 0, 2, 5, 0, 0, 0, 1], [6, 8, 1, 1, 2, 30, 1, 0, 1, 1],
      [7, 12, 1, 1, 0, 0, 2, 11, 2, 2]]
  let bad : List (List UInt64) :=
    [[0, 11, top], [32, 1, 2, 4, 16, top], [4, top], [4, top], [4, 5, top], [1, top],
      [4, 5, top], [1, top], [6, top], [3, top]]
  for ws in valid do
    checkWords ws
    for i in List.range 10 do
      for b in bad[i]! do
        checkWords (ws.set i b)
  for ws in [[1, 0, 1, 1, 2, 5, 0, 0, 0, 1], [1, 0, 1, 0, 2, 5, 2, 3, 0, 1],
      [1, 0, 1, 0, 2, 5, 1, 0, 0, 1], [7, 4, 1, 0, 2, 5, 0, 0, 0, 1],
      [7, 12, 1, 1, 2, 5, 2, 11, 0, 1], [6, 0, 1, 1, 2, 5, 0, 0, 0, 1],
      [6, 0, 1, 0, 2, 5, 1, 0, 0, 1], [9, 0, 1, 0, 2, 40, 1, 0, 0, 1],
      [9, 16, 1, 0, 2, 40, 2, 3, 0, 1], [9, 8, 1, 0, 2, 40, 0, 0, 0, 1],
      [2, 8, 1, 0, 2, 5, 0, 0, 0, 1], [7, 3, 1, 0, 0, 0, 0, 0, 0, 1],
      [8, 0, 1, 0, 0, 7, 0, 0, 0, 1], [8, 0, 1, 0, 3, 1, 0, 0, 0, 1],
      [0x100000008, 0, 1, 0, 2, 5, 0, 0, 0, 1], [8, 0x100000000, 1, 0, 2, 5, 0, 0, 0, 1],
      [8, 0, 0x100000001, 0, 2, 5, 0, 0, 0, 1], [8, 0, 1, 0, 0x100000002, 5, 0, 0, 0, 1],
      [8, 0, 1, 0, 2, 5, 0, 0, 0x100000001, 1], [8, 0, 1, 0, 2, 5, 0, 0, 0, 0x100000001],
      [8, 0, 1, 0x100000000, 2, 5, 0, 0, 0, 1], [8, 0, 1, 0, 2, 5, 0x100000000, 0, 0, 1],
      [8, 0, 1, 0, 2, 5, 0, 0x100000000, 0, 1]] do
    checkWords ws

def cases : IO Unit := do
  scenarios
  sweep
  evidenceSweep
  malformed

end TestSupport.ATC.Retention
