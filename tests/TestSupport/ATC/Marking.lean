module

public import Demos.ATC.MarkingWords

@[expose] public section

/-! Cases of the physical crossing exports.  A reference host draws every call's identity word from
one counter, calls `observe` for each report of a record from the zero state, and calls `conclude`
with the entry interval and the completeness word.  Each expected reply comes from the Lean word
functions.  The host checks each state against flags that it computes over the reports already
sent, and each status against a policy that decides the specification's answer by enumerating the
entry's time and, for each report, its time and tie order.  The policy's candidate times are the
interval ends and their neighbours, which realize every relation between a report's time and the
entry's.  Each scenario states its intended status.  Sweeps cover every record of one or two
reports on small clocks, and raw calls with tags, state words, and completeness words outside
their ranges and words at the top of the range. -/

namespace TestSupport.ATC.Marking

open Demos.ATC.Marking

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def line (name : String) (ws res : List UInt64) : String :=
  let types := ",".intercalate (List.replicate res.length "i64")
  s!"atcMarking|{name}|list:{types}|{args ws}|{" ".intercalate (res.map toString)}|0|0"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- The next identity word of the counter. -/
def fresh (ids : IO.Ref UInt64) : IO UInt64 := ids.modifyGet fun n => (n, n + 1)

def stateList (s : StateWords) : List UInt64 := [s.inverted, s.sure, s.possible]

def queryList (q : QueryWords) : List UInt64 :=
  [q.operation, q.airport, q.strip, q.point, q.lo, q.hi]

def reportList (r : ReportWords) : List UInt64 :=
  [r.tag, r.operation, r.airport, r.strip, r.point, r.lo, r.hi]

def callObserve (id : UInt64) (s : StateWords) (q : QueryWords) (r : ReportWords) :
    IO ObserveReply := do
  let out := observe id s q r
  IO.println (line "observe" ([id] ++ stateList s ++ queryList q ++ reportList r)
    ([out.id, out.code] ++ stateList out.state))
  return out

def callConclude (id : UInt64) (s : StateWords) (lo hi complete : UInt64) :
    IO ConcludeReply := do
  let out := conclude id s lo hi complete
  IO.println (line "conclude" ([id] ++ stateList s ++ [lo, hi, complete])
    [out.id, out.code, out.status])
  return out

/-! The independent policy. -/

/-- The report names the designated operation on the designated physical runway, and a passage
also the named point. -/
def qualifies (q : QueryWords) (r : ReportWords) : Bool :=
  r.operation == q.operation && r.airport == q.airport && r.strip == q.strip &&
    (r.tag == 0 || r.point == q.point)

/-- The state's flags over the reports sent: some interval is inverted, some matching report ends
before the entry begins, and some matching report begins no later than the entry ends. -/
def flags (q : QueryWords) (sent : List ReportWords) : StateWords :=
  ⟨bit (sent.any fun r => r.hi < r.lo), bit (sent.any fun r => qualifies q r && r.hi < q.lo),
    bit (sent.any fun r => qualifies q r && r.lo ≤ q.hi)⟩

def within (lo hi t : UInt64) : Bool := lo ≤ t && t ≤ hi

/-- The interval ends of the record and their neighbours. -/
def candidates (q : QueryWords) (l : List ReportWords) : List UInt64 :=
  let ends := [q.lo, q.hi] ++ l.flatMap fun r => [r.lo, r.hi]
  (ends.flatMap fun v =>
    [v] ++ (if v = 0 then [] else [v - 1]) ++ (if v = top then [] else [v + 1])).eraseDups

/-- The specification's status code.  An assignment chooses the entry's time, each report's time
and tie order, and, for an incomplete record, whether a missing observation preceded the entry.
The reports' choices are independent, so the policy enumerates the entry's time and, for each
report, whether some choice puts it before the entry and whether some choice does not. -/
def policy (q : QueryWords) (l : List ReportWords) (complete : Bool) : UInt64 :=
  let c := candidates q l
  let entries := c.filter (within q.lo q.hi)
  let times (r : ReportWords) := c.filter (within r.lo r.hi)
  let can (r : ReportWords) (e : UInt64) (before : Bool) : Bool :=
    (times r).any fun t => [false, true].any fun first => (t < e || (t == e && first)) == before
  if entries.isEmpty || l.any (fun r => (times r).isEmpty) then 4
  else
    let holds := entries.any fun e => !complete || l.any fun r => qualifies q r && can r e true
    let fails := entries.any fun e => l.all fun r => !qualifies q r || can r e false
    if holds && fails then 3 else if holds then 1 else 2

/-! The reference host. -/

/-- Calls `observe` for each report from state `s`, after the reports `sent`, and checks each reply
against the flags. -/
def fold (ids : IO.Ref UInt64) (q : QueryWords) (s : StateWords) (sent l : List ReportWords) :
    IO StateWords := do
  let mut s := s
  let mut sent := sent
  for r in l do
    let id ← fresh ids
    let out ← callObserve id s q r
    sent := sent ++ [r]
    require (out == ⟨id, 0, flags q sent⟩) s!"observe {repr s} {repr q} {repr r}: {repr out}"
    s := out.state
  return s

/-- Calls `conclude` on the state of a record and checks the status against the policy. -/
def review (ids : IO.Ref UInt64) (q : QueryWords) (s : StateWords) (l : List ReportWords)
    (complete : Bool) : IO UInt64 := do
  let id ← fresh ids
  let out ← callConclude id s q.lo q.hi (bit complete)
  let expected := policy q l complete
  require (out == ⟨id, 0, expected⟩)
    s!"conclude {repr q} {repr l} {complete}: {repr out}, the policy answers {expected}"
  return expected

/-- A record from the zero state, whose status must also be the intended one. -/
def record (ids : IO.Ref UInt64) (q : QueryWords) (l : List ReportWords) (complete : Bool)
    (intended : UInt64) : IO Unit := do
  let s ← fold ids q ⟨0, 0, 0⟩ [] l
  let st ← review ids q s l complete
  require (st == intended) s!"{repr q} {repr l} {complete}: the policy answers {st}, not {intended}"

/-! Scenarios.  Departure operation 7 uses the runway of airport 1 and strip 4, and the crossing
waits at point 8.  Status codes: 1 met, 2 failed, 3 unknown, 4 inconsistent. -/

def query (lo hi : UInt64) : QueryWords := ⟨7, 1, 4, 8, lo, hi⟩

def passage (operation airport strip point lo hi : UInt64) : ReportWords :=
  ⟨1, operation, airport, strip, point, lo, hi⟩

def turn (operation airport strip point lo hi : UInt64) : ReportWords :=
  ⟨0, operation, airport, strip, point, lo, hi⟩

/-- A passage counts only with the designated operation, airport, strip, and point, and a turn
at any point word.  Exchanged operation and point words count for nothing. -/
def identity (ids : IO.Ref UInt64) : IO Unit := do
  let q := query 100 110
  record ids q [passage 7 1 4 8 90 95] true 1
  record ids q [passage 7 1 4 9 90 95] true 2
  record ids q [passage 9 1 4 8 90 95] true 2
  record ids q [passage 7 1 5 8 90 95] true 2
  record ids q [passage 7 2 4 8 90 95] true 2
  record ids q [passage 8 1 4 7 90 95] true 2
  record ids q [turn 7 1 4 9 90 95] true 1
  record ids q [turn 7 1 4 8 90 95] true 1
  record ids q [turn 9 1 4 8 90 95] true 2
  record ids q [turn 7 1 5 8 90 95] true 2
  record ids q [turn 7 2 4 8 90 95] true 2
  record ids q [passage 9 1 4 8 90 95, passage 7 1 4 9 90 95, turn 7 2 4 8 90 95,
    passage 7 1 4 8 120 130] true 2

/-- Intervals before, overlapping, and after the entry's, and their boundaries. -/
def timing (ids : IO.Ref UInt64) : IO Unit := do
  let q := query 100 110
  record ids q [passage 7 1 4 8 99 99] true 1
  record ids q [passage 7 1 4 8 90 100] true 3
  record ids q [passage 7 1 4 8 100 100] true 3
  record ids q [passage 7 1 4 8 95 105] true 3
  record ids q [passage 7 1 4 8 100 110] true 3
  record ids q [passage 7 1 4 8 110 120] true 3
  record ids q [passage 7 1 4 8 111 120] true 2
  record ids q [passage 7 1 4 8 0 top] true 3
  record ids (query 100 100) [passage 7 1 4 8 100 100] true 3
  record ids (query 100 100) [turn 7 1 4 8 99 99] true 1
  record ids (query 100 100) [turn 7 1 4 8 101 101] true 2

/-- A turn alone, observed at 90 before an entry at 100, meets the physical condition. -/
def turnOnly (ids : IO.Ref UInt64) : IO Unit :=
  record ids (query 100 100) [turn 7 1 4 8 90 90] true 1

/-- An incomplete record is unknown unless a matching report surely precedes the entry, also at
time 0. -/
def missing (ids : IO.Ref UInt64) : IO Unit := do
  let q := query 100 110
  record ids q [] true 2
  record ids q [] false 3
  record ids q [passage 7 1 4 8 120 130] false 3
  record ids q [passage 9 1 4 8 90 95] false 3
  record ids q [passage 7 1 4 8 90 95] false 1
  record ids (query 0 0) [] false 3
  record ids (query 0 0) [] true 2
  record ids (query 0 0) [turn 7 1 4 8 0 0] true 3

/-- An inverted interval of the entry or of any report, related or not, in any position, makes
the record inconsistent, also beside a report that meets the condition. -/
def reversed (ids : IO.Ref UInt64) : IO Unit := do
  let q := query 100 110
  record ids q [passage 7 1 4 8 95 90] true 4
  record ids q [passage 9 2 5 3 5 3, passage 7 1 4 8 90 95] true 4
  record ids q [passage 7 1 4 8 90 95, passage 9 2 5 3 5 3] true 4
  record ids q [turn 7 1 4 8 200 90] true 4
  record ids q [passage 7 1 4 8 1 0] false 4
  record ids (query 110 100) [passage 7 1 4 8 90 95] true 4
  record ids (query 110 100) [] false 4
  record ids (query top 0) [] true 4

/-- Words at the top of the range compare without wrapping. -/
def high (ids : IO.Ref UInt64) : IO Unit := do
  record ids (query (top - 1) top) [passage 7 1 4 8 (top - 2) (top - 2)] true 1
  record ids (query (top - 1) top) [passage 7 1 4 8 top top] true 3
  record ids (query 0 top) [passage 7 1 4 8 0 top] true 3
  record ids (query top top) [turn 7 1 4 8 top top] true 3
  record ids (query 1 top) [passage 7 1 4 8 0 0] true 1
  record ids (query top top) [passage 7 1 4 8 (top - 1) (top - 1)] true 1
  record ids ⟨top, top, top, top, 1, 1⟩ [passage top top top top 0 0] true 1
  record ids ⟨top, top, top, top, 1, 1⟩ [passage top top top (top - 1) 0 0] true 2
  record ids ⟨0, 0, 0, 0, 1, 1⟩ [turn 0 0 0 top 0 0] true 1

def orders (l : List ReportWords) : List (List ReportWords) :=
  l.foldr (fun r os => os.flatMap fun o =>
    (List.range (o.length + 1)).map fun i => o.take i ++ [r] ++ o.drop i) [[]]

/-- Every order of a record, with repeated reports, gives the same status. -/
def repeated (ids : IO.Ref UInt64) : IO Unit := do
  let q := query 100 110
  for o in orders [passage 9 1 4 8 90 95, turn 7 1 4 8 120 130, passage 7 1 4 8 90 95] do
    record ids q o true 1
    record ids q (o ++ o) true 1
  for o in orders [turn 7 1 4 8 95 105, passage 7 1 4 8 120 130, passage 9 1 4 8 1 2] do
    record ids q o true 3
    record ids q (o ++ o.reverse) false 3
  record ids q [turn 7 1 4 8 120 130, turn 7 1 4 8 120 130] true 2

/-- Reviews before and after late reports: the host continues from the stored state, and the
answer is the one for the new record. -/
def late (ids : IO.Ref UInt64) : IO Unit := do
  let q := query 100 110
  let first := [passage 7 1 4 8 120 130]
  let s ← fold ids q ⟨0, 0, 0⟩ [] first
  require ((← review ids q s first false) == 3) "late: the first review"
  require ((← review ids q s first true) == 2) "late: the first complete review"
  let both := first ++ [turn 7 1 4 8 50 60]
  let s ← fold ids q s first [turn 7 1 4 8 50 60]
  require ((← review ids q s both false) == 1) "late: the second review"
  require ((← review ids q s both true) == 1) "late: the second complete review"
  let more := both ++ [passage 7 1 4 8 200 210]
  let s ← fold ids q s both [passage 7 1 4 8 200 210]
  require ((← review ids q s more true) == 1) "late: a later report"
  let last := more ++ [passage 9 1 4 8 70 60]
  let s ← fold ids q s more [passage 9 1 4 8 70 60]
  require ((← review ids q s last true) == 4) "late: an inverted report"

/-! Sweeps. -/

/-- Every record of one report with ends from 0 to 3, a turn at another point word, a matching
passage, or a passage at another point, against every entry with ends from 0 to 3. -/
def single (ids : IO.Ref UInt64) : IO Unit := do
  let ends : List UInt64 := [0, 1, 2, 3]
  for elo in ends do
    for ehi in ends do
      for lo in ends do
        for hi in ends do
          for r in [turn 7 1 4 9 lo hi, passage 7 1 4 8 lo hi, passage 7 1 4 9 lo hi] do
            for complete in [false, true] do
              let q := query elo ehi
              let s ← fold ids q ⟨0, 0, 0⟩ [] [r]
              discard <| review ids q s [r] complete

/-- Every record of two reports from a set of intervals on a clock from 0 to 2 and three kinds,
a matching turn, a matching passage, and a passage of another operation. -/
def pairs (ids : IO.Ref UInt64) : IO Unit := do
  let spans : List (UInt64 × UInt64) := [(0, 0), (0, 1), (1, 2), (2, 2), (2, 1)]
  let reports := spans.flatMap fun (lo, hi) =>
    [turn 7 1 4 9 lo hi, passage 7 1 4 8 lo hi, passage 9 1 4 8 lo hi]
  for (elo, ehi) in [((1 : UInt64), (1 : UInt64)), (0, 2), (2, 1)] do
    for a in reports do
      for b in reports do
        for complete in [false, true] do
          let q := query elo ehi
          let s ← fold ids q ⟨0, 0, 0⟩ [] [a, b]
          discard <| review ids q s [a, b] complete

def words : List UInt64 := [0, 1, 2, top]

def states : List StateWords :=
  words.flatMap fun i => words.flatMap fun s => words.map fun p => ⟨i, s, p⟩

/-- Raw `observe` calls: code 2 and the state as received for a state word above 1, code 1 and
the state as received for a tag above 1, and otherwise code 0 and the state with the report's
flags. -/
def rawObserve (ids : IO.Ref UInt64) : IO Unit := do
  let q := query 100 110
  for s in states do
    for tag in words do
      for r in [passage 7 1 4 8 90 95, passage 9 1 4 8 120 90, passage 7 1 4 9 100 top] do
        let r := { r with tag := tag }
        let id ← fresh ids
        let out ← callObserve id s q r
        let expected : ObserveReply :=
          if 1 < s.inverted || 1 < s.sure || 1 < s.possible then ⟨id, 2, s⟩
          else if 1 < tag then ⟨id, 1, s⟩
          else ⟨id, 0, ⟨bit (s.inverted == 1 || r.hi < r.lo),
            bit (s.sure == 1 || (qualifies q r && r.hi < q.lo)),
            bit (s.possible == 1 || (qualifies q r && r.lo ≤ q.hi))⟩⟩
        require (out == expected)
          s!"observe {repr s} {repr r}: {repr out}, expected {repr expected}"

/-- Raw `conclude` calls: code 2 and status 0 for a state or completeness word above 1, and
otherwise the status of the flags and the entry interval. -/
def rawConclude (ids : IO.Ref UInt64) : IO Unit := do
  for s in states do
    for complete in words do
      for (lo, hi) in [((100 : UInt64), (110 : UInt64)), (110, 100), (top, top), (0, top)] do
        let id ← fresh ids
        let out ← callConclude id s lo hi complete
        let expected : ConcludeReply :=
          if 1 < s.inverted || 1 < s.sure || 1 < s.possible || 1 < complete then ⟨id, 2, 0⟩
          else ⟨id, 0, if s.inverted == 1 || hi < lo then 4 else if s.sure == 1 then 1
            else if complete == 1 && s.possible == 0 then 2 else 3⟩
        require (out == expected)
          s!"conclude {repr s} {lo} {hi} {complete}: {repr out}, expected {repr expected}"

def cases : IO Unit := do
  let ids ← IO.mkRef (1 : UInt64)
  identity ids
  timing ids
  turnOnly ids
  missing ids
  reversed ids
  high ids
  repeated ids
  late ids
  single ids
  pairs ids
  rawObserve ids
  rawConclude ids

end TestSupport.ATC.Marking
