module

public import Demos.ATC.TaxiExport

@[expose] public section

/-! Cases of the taxi module.  A reference host keeps the source monitor beside the words, derives
each lookup from the words that the last call returned, and takes the expected words and reply
from the source step on the record (`Demos.ATC.Taxi.step`), encoded as the monitor's view.
Malformed raw inputs take their expected results from the documented rules: a malformed record
is the gap that it denotes, and noncanonical state, lookup words out of range, and a counter at
the largest word return the state as received.  Issuance cases compare the calls of each
clearance log with the checker of `Clears`. -/

namespace TestSupport.ATC.Taxi

open Demos.ATC Demos.ATC.Routing Demos.ATC.Taxi
open Demos.ATC.Taxi.Cases

def top : UInt64 := 18446744073709551615

/-- The words of a view whose values fit. -/
def viewWords (v : View) : Words :=
  ⟨v.number.toUInt64, v.taken.toUInt64, v.present.key.toUInt64, v.crossed.toUInt64,
    if v.due.isSome then 1 else 0, ((v.due.map fun k : Key => k.revision).getD 0).toUInt64,
    ((v.due.map fun k : Key => k.ordinal).getD 0).toUInt64, v.clock.toUInt64, v.count.toUInt64,
    v.status.verdict, v.status.index.toUInt64⟩

def taxiLine (w : Words) (k : Lookup) (e : Entry) (out : Words × UInt64) : String :=
  let args := " ".intercalate ((w.list ++ k.list ++ e.list).map fun v => s!"i64:{v}")
  let res := " ".intercalate ((out.1.list ++ [out.2]).map toString)
  let kinds := ",".intercalate (List.replicate 12 "i64")
  s!"atcTaxi|taxi|list:{kinds}|{args}|{res}|0|0"

def issueLine (x : Issue) (code : UInt64) : String :=
  let args := " ".intercalate (x.list.map fun v => s!"i64:{v}")
  s!"atcTaxi|issue|i64|{args}|{code}|0|0"

/-- The host's binding of revision numbers to routes for a scenario: the route of the first
revision with each number.  The host withholds a later revision of that number with another
route. -/
def bindingOf (rs : List Record) (n : Nat) : List Step × Vertex :=
  match rs.find? fun | .revised r => r.number == n | _ => false with
  | some (.revised r) => (r.steps, r.goal)
  | _ => ([], ramp)

structure Host where
  routes : Nat → List Step × Vertex
  monitor : Monitor
  words : Words

def start (routes : Nat → List Step × Vertex) : Host := ⟨routes, initial config, initialWords 1⟩

/-- One record through the reference host.  `verdict` is the verdict word that the scenario
intends after the record. -/
def call (h : Host) (x : Record) (verdict : UInt64) : IO Host := do
  let e := x.entry
  unless e.decode h.routes == x do
    throw <| IO.userError s!"the entry of {repr x} does not denote it"
  let k := hostLookup config h.routes h.words e
  let next := step config h.monitor x
  let expected := (viewWords next.view, (0 : UInt64))
  let result := taxi h.words k e
  unless result == expected do
    throw <| IO.userError s!"record {repr x}: expected {repr expected}, got {repr result}"
  unless expected.1.verdict == verdict do
    throw <| IO.userError s!"record {repr x}: the policy gives verdict {expected.1.verdict}, not {verdict}"
  IO.println (taxiLine h.words k e expected)
  return ⟨h.routes, next, result.1⟩

def run (rs : List (Record × UInt64)) : IO Host := do
  let mut h := start (bindingOf (rs.map (·.1)))
  for (x, v) in rs do
    h ← call h x v
  return h

/-- A malformed entry denotes a gap: the policy's step on that gap, with reply 1. -/
def malformed (h : Host) (e : Entry) : IO Unit := do
  let x := e.decode h.routes
  unless x matches .gap _ _ do
    throw <| IO.userError s!"entry {repr e} does not denote a gap"
  let k := hostLookup config h.routes h.words e
  let expected := (viewWords (step config h.monitor x).view, (1 : UInt64))
  let result := taxi h.words k e
  unless result == expected do
    throw <| IO.userError s!"entry {repr e}: expected {repr expected}, got {repr result}"
  IO.println (taxiLine h.words k e expected)

/-- Noncanonical state words or lookup words out of range: the state as received with reply 2.  A
counter at the largest word: the state as received with reply 3. -/
def refused (w : Words) (k : Lookup) (e : Entry) (reply : UInt64) : IO Unit := do
  let expected := (w, reply)
  let result := taxi w k e
  unless result == expected do
    throw <| IO.userError s!"words {repr w}: expected {repr expected}, got {repr result}"
  IO.println (taxiLine w k e expected)

/-! Scenarios of `Demos.ATC.Taxi.Cases`, through words. -/

def scenarios : IO Unit := do
  discard <| run (trip.map (·, 0))
  discard <| run (towardJ.zip [0, 2, 2])
  for (label, grant, verdict) in
      [((none : Option Point), Grant.vacant, (3 : UInt64)),
        (some pointJ, .crossing (visit 1 0) pointJ, 4),
        (some pointL, .crossing (visit 1 0) pointL, 5),
        (some foreignK, .crossing (visit 1 0) foreignK, 4),
        (some pointK, grantK 1 0, 0),
        (some pointK, .reservation ⟨r31, other, ⟨7⟩⟩, 8),
        (some pointK, .crossing (visit 1 0) pointL, 8),
        (some pointK, .crossing ⟨other, 1, 0⟩ pointK, 8),
        (some pointK, grantK 1 1, 8),
        (some pointK, .vacant, 8)] do
    discard <| run ((atK label grant).zip [0, 0, verdict])
  discard <| run ((repeated (grantK 1 0)).zip [0, 0, 0, 0, 8])
  discard <| run ((repeated (grantK 1 1)).map (·, 0))
  discard <| run ((restated (grantK 1 0)).zip [0, 0, 0, 8])
  discard <| run ((restated (grantK 2 0)).map (·, 0))
  discard <| run (unreported.zip [0, 0, 0, 0, 7])
  discard <| run ((rerouted (issue 2 farK [.taxi apron] apron 25)).map (·, 0))
  discard <| run ((rerouted (issue 2 ramp [.taxi apron] apron 25)).zip [0, 0, 0, 13, 13])
  discard <| run ((rerouted (issue 2 farK [.taxi apron, .taxi gate] gate 25)).zip
    [0, 0, 0, 13, 13])
  discard <| run ((rerouted (issue 1 ramp route gate 25)).zip [0, 0, 0, 0, 2])
  discard <| run (blind.zip [0, 0, 9, 9])
  discard <| run ((trip.eraseIdx 1).zip [0, 12, 12, 12, 12, 12, 12])
  discard <| run ((trip ++ [seen gate farJ none .vacant 60]).zip [0, 0, 0, 0, 0, 0, 0, 0, 1])
  discard <| run [(issue 1 ramp route gate 0, 0),
    (.moved ⟨other, ⟨ramp, holdK, none⟩, false, .vacant, eye, 10⟩, 10)]
  discard <| run [(issue 1 ramp route gate 5, 0), (seen ramp holdK none .vacant 4, 11)]
  discard <| run [(issue 1 ramp route gate 0, 0), (.reported ⟨other, 1, 0⟩ 5, 10)]
  discard <| run [(issue 1 ramp route gate 0, 0),
    (.moved ⟨aircraft, ⟨ramp, holdK, none⟩, true, .vacant, eye, 10⟩, 6)]

/-! Malformed and refused raw inputs. -/

def rawWords : IO Unit := do
  let h ← run [(issue 1 ramp route gate 0, 0), (seen ramp holdK none .vacant 10, 0)]
  let e := (seen holdK farK (some pointK) (grantK 1 0) 20).entry
  for bad in [{ e with tag := 4 }, { e with tag := top }, { e with flag := 2 },
      { e with closed := 2 }, { e with grant := 3 },
      { (issue 2 holdK [] holdK 15).entry with flag := 2 }] do
    malformed h bad
  let k := hostLookup config h.routes h.words e
  let w := h.words
  for bad in [{ w with verdict := 14 }, { w with verdict := top }, { w with index := 5 },
      { w with due := 2 }, { w with dueRevision := 3 }, { w with dueOrdinal := 1 }] do
    refused bad k e 2
  for bad in [{ k with kind := 3 }, { k with valid := 2 }, { k with kind := top }] do
    refused w bad e 2
  for full in [{ w with count := top }, { w with taken := top }, { w with crossed := top }] do
    refused full k e 3
  let settled ← run [(issue 1 ramp route gate 0, 0), (seen ramp holdJ none .vacant 10, 2)]
  malformed settled { e with tag := 9 }
  discard <| call settled (seen holdJ farJ (some pointJ) .vacant 20) 2
  discard <| run [(issue 1 ramp route gate 0, 0), (.gap ⟨top.toNat⟩ top.toNat, 9),
    (seen ramp holdK none .vacant top.toNat, 9)]

/-! Issuance. -/

/-- The calls of a clearance log: each code is `issue` of the call's words, and all codes are 0
exactly when the checker of `Clears` accepts the log.  `codes` are the codes that the case
intends. -/
def clearanceLog (site : Site) (log : List Clearance) (codes : List UInt64) : IO Unit := do
  let xs := issueCalls aircraft.key.toUInt64 1 site done 0 log crossings
  let results := xs.map Taxi.issue
  unless results == codes do
    throw <| IO.userError s!"log {repr log}: expected codes {codes}, got {results}"
  unless (results.all (· == 0)) == clears site done 0 log crossings do
    throw <| IO.userError s!"log {repr log}: the calls disagree with the checker of Clears"
  for x in xs do
    IO.println (issueLine x (Taxi.issue x))

def issuance : IO Unit := do
  clearanceLog (approved none 0) [⟨15, [pointK]⟩, ⟨21, [pointJ]⟩] [0, 0]
  clearanceLog (approved none 0) [⟨15, [pointK]⟩, ⟨20, [pointJ]⟩] [0, 5]
  clearanceLog (approved none 0) [⟨25, [pointK]⟩, ⟨30, [pointJ]⟩] [6, 0]
  clearanceLog (approved none 0) [⟨20, [pointK]⟩, ⟨21, [pointJ]⟩] [6, 0]
  clearanceLog (approved none 0) [⟨19, [pointK]⟩, ⟨21, [pointJ]⟩] [0, 0]
  clearanceLog (approved (some 5) 1300) [⟨15, [pointK, pointJ]⟩] [0, 0]
  clearanceLog (approved (some 5) 1301) [⟨15, [pointK, pointJ]⟩] [0, 9]
  clearanceLog (approved (some 15) 1300) [⟨15, [pointK, pointJ]⟩] [7, 7]
  clearanceLog (approved (some 14) 1300) [⟨15, [pointK, pointJ]⟩] [0, 0]
  clearanceLog (approved none 1300) [⟨15, [pointK, pointJ]⟩] [7, 7]
  clearanceLog (approved none 0) [⟨15, [pointJ]⟩] [4]
  clearanceLog (approved none 0) [⟨15, []⟩, ⟨15, [pointK]⟩, ⟨21, [pointJ]⟩] [2, 0, 0]
  let pair : Site := ⟨some 5, fun _ _ => some 0⟩
  let x := element aircraft.key.toUInt64 1 pair done 0 ⟨15, [pointK, pointL]⟩ [pointK, pointL] 1
  unless Taxi.issue x == 8 do
    throw <| IO.userError s!"two crossings of 31L: expected 8, got {Taxi.issue x}"
  IO.println (issueLine x 8)
  let y := element aircraft.key.toUInt64 1 (approved none 0) done 0 ⟨15, [pointK]⟩ crossings 0
  for (bad, code) in [({ y with routed := 2 }, (1 : UInt64)), ({ y with priorKnown := top }, 1),
      ({ y with ownKnown := 2 }, 1), ({ y with approved := 2 }, 1), ({ y with measured := 2 }, 1),
      ({ y with position := 1 }, 2), ({ y with holder := 30 }, 3), ({ y with revision := 2 }, 3),
      ({ y with routePoint := 12 }, 4), ({ y with routed := 0 }, 4)] do
    unless Taxi.issue bad == code do
      throw <| IO.userError s!"issue {repr bad}: expected {code}, got {Taxi.issue bad}"
    IO.println (issueLine bad code)

/-- The issuance calls of a log for the trip, with the trip's crossing times, name the visit key
and the point of the grant that each crossing used. -/
def linkCheck : IO Unit := do
  let post := trip.tail
  let times := crossingTimes post
  unless times == done do
    throw <| IO.userError s!"the trip's crossing times are {times}, not {done}"
  let xs := issueCalls aircraft.key.toUInt64 1 (approved none 0) times 0
    [⟨15, [pointK]⟩, ⟨21, [pointJ]⟩] crossings
  for x in xs do
    let named : Grant := .crossing ⟨⟨x.holder.toNat⟩, x.revision.toNat, x.ordinal.toNat⟩
      ⟨⟨⟨x.airport.toNat⟩, ⟨x.strip.toNat⟩⟩, ⟨x.point.toNat⟩⟩
    unless (crossingGrants post)[x.ordinal.toNat]? == some named do
      throw <| IO.userError s!"call {repr x} names {repr named}, not the grant used"
    unless Taxi.issue x == 0 do
      throw <| IO.userError s!"call {repr x}: expected 0, got {Taxi.issue x}"
    IO.println (issueLine x 0)

/-- Two limits of the link that the host checks itself.  A log that names K alone passes every
call while the trip has made two crossings; the host compares the named crossings with the words'
`crossed` and refuses the log.  An identical repetition of revision 1 between the two crossings
leaves `crossed` at 2: the completion times of the last two crossing sightings are those of the
trip, while the sightings after the last revision record give only the crossing at J. -/
def hostChecks : IO Unit := do
  let h ← run (trip.map (·, 0))
  let times := crossingTimes trip.tail
  let log : List Clearance := [⟨15, [pointK]⟩]
  let xs := issueCalls aircraft.key.toUInt64 1 (approved none 0) times 0 log crossings
  unless xs.all (Taxi.issue · == 0) do
    throw <| IO.userError "a log that names K alone should pass every call"
  unless (log.flatMap Clearance.points).length.toUInt64 < h.words.crossed do
    throw <| IO.userError "the host's count should refuse a log that names fewer crossings than made"
  let again := trip.take 4 ++ [issue 1 ramp route gate 27] ++ trip.drop 4
  let h' ← run (again.map (·, 0))
  let last := (crossingTimes again).drop ((crossingTimes again).length - h'.words.crossed.toNat)
  let after := crossingTimes (again.drop 5)
  unless h'.words.crossed == 2 && last == done && after == [40] do
    throw <| IO.userError s!"a repeated revision: crossed {h'.words.crossed}, last {last}, after {after}"

def cases : IO Unit := do
  scenarios
  rawWords
  issuance
  linkCheck
  hostChecks

end TestSupport.ATC.Taxi
