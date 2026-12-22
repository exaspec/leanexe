module

public import Demos.ATC.FacilityPlanWords

@[expose] public section

/-! Cases of the facility exports.  A reference host draws every call's identity word from one
counter and prints one line per call, with the expected results from the Lean word functions.
It checks each reply against an independent policy, written from the requirements: each word must
lie in its range, and each finding is the requirement's proposition over the words that are 1.
Each scenario also states its intended codes.  Sweeps cover every valid combination of the
Boolean and tag words of each export, chosen identifiers for `report`, and malformed words in
each position, including positions that no finding reads.  Identity words 0 and the top word
appear in their own calls. -/

namespace TestSupport.ATC.FacilityPlan

open Demos.ATC.FacilityPlan

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def line (name : String) (ws res : List UInt64) : String :=
  let types := ",".intercalate (List.replicate res.length "i64")
  s!"atcFacilityPlan|{name}|list:{types}|{args ws}|{" ".intercalate (res.map toString)}|0|0"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- The next identity word of the counter. -/
def fresh (ids : IO.Ref UInt64) : IO UInt64 := ids.modifyGet fun n => (n, n + 1)

def r1 (r : Reply1) : List UInt64 := [r.id, r.a]
def r2 (r : Reply2) : List UInt64 := [r.id, r.a, r.b]
def r3 (r : Reply3) : List UInt64 := [r.id, r.a, r.b, r.c]
def r4 (r : Reply4) : List UInt64 := [r.id, r.a, r.b, r.c, r.d]
def r5 (r : Reply5) : List UInt64 := [r.id, r.a, r.b, r.c, r.d, r.e]

/-! The independent policy. -/

/-- A word is 1. -/
def yes (w : UInt64) : Bool := w == 1

/-- The code of a finding: 0 when a word is out of range, 1 when the finding holds, 2 otherwise. -/
def code (valid finding : Bool) : UInt64 := if !valid then 0 else if finding then 1 else 2

/-- If the first holds, the second must. -/
def implies (a b : Bool) : Bool := if a then b else true

/-- An export: its name, its call on the identity word and the other words, its expected codes
from the requirements, and the range of each word. -/
structure Export where
  name : String
  call : UInt64 → List UInt64 → List UInt64
  policy : List UInt64 → List UInt64
  ranges : List (UInt64 × UInt64)

def inRanges (rs : List (UInt64 × UInt64)) (ws : List UInt64) : Bool :=
  rs.length == ws.length && (rs.zip ws).all fun (r, w) => r.1 ≤ w && w ≤ r.2

def bits (n : Nat) : List (UInt64 × UInt64) := List.replicate n (0, 1)

def exports : List Export := [
  ⟨"nonvisibility", fun i ws => match ws with
      | [a, b, c] => r2 (nonvisibility i a b c) | _ => [],
    fun ws => match ws with
      | [covered, coordinated, issued] =>
        let v := inRanges (bits 3) ws
        [code v (implies (yes covered) (yes coordinated)),
          code v (implies (yes covered) (yes issued))]
      | _ => [],
    bits 3⟩,
  ⟨"selection", fun i ws => match ws with
      | [a, b, c, d, e, f, g] => r4 (selection i a b c d e f g) | _ => [],
    fun ws => match ws with
      | [selector, delegation, affected, coordinated, competing, windFirst, compliant] =>
        let v := inRanges ((1, 3) :: bits 6) ws
        [code v (selector == 1 || (selector == 2 && yes delegation)),
          code v (implies (yes affected) (yes coordinated)),
          code v (implies (yes competing) (yes windFirst)), code v (yes compliant)]
      | _ => [],
    (1, 3) :: bits 6⟩,
  ⟨"factor", fun i ws => match ws with
      | [a, b, c] => r1 (factor i a b c) | _ => [],
    fun ws => match ws with
      | [_, known, considered] =>
        [code (inRanges ((1, 7) :: bits 2) ws) (implies (yes known) (yes considered))]
      | _ => [],
    (1, 7) :: bits 2⟩,
  ⟨"authority", fun i ws => match ws with
      | [a] => r1 (authority i a) | _ => [],
    fun ws => match ws with
      | [actor] => [code (inRanges [(0, 5)] ws) (actor == 1 || actor == 2)]
      | _ => [],
    [(0, 5)]⟩,
  ⟨"opening", fun i ws => match ws with
      | [a, b, c, d, e, f, g, h] => r3 (opening i a b c d e f g h) | _ => [],
    fun ws => match ws with
      | [party, authority, responsibility, procedures, checklist, named, aids, mandatory] =>
        let v := inRanges ((0, 5) :: bits 7) ws
        [code v ((party == 1 || party == 2) && yes authority && yes responsibility &&
            yes procedures),
          code v (yes checklist && yes named), code v (yes aids && yes mandatory)]
      | _ => [],
    (0, 5) :: bits 7⟩,
  ⟨"suggestion", fun i ws => match ws with
      | [a, b, c] => r1 (suggestion i a b c) | _ => [],
    fun ws => match ws with
      | [_, relevant, included] =>
        [code (inRanges ((1, 12) :: bits 2) ws) (implies (yes relevant) (yes included))]
      | _ => [],
    (1, 12) :: bits 2⟩,
  ⟨"report", fun i ws => match ws with
      | [a, b, c, d, e, f, g, h] => r1 (report i a b c d e f g h) | _ => [],
    fun ws => match ws with
      | [airport, runway, number, action, airport', runway', number', action'] =>
        let v := inRanges [(0, top), (0, top), (0, top), (1, 2), (0, top), (0, top), (0, top),
          (1, 2)] ws
        [code v (airport == airport' && runway == runway' && number == number' &&
          action == action')]
      | _ => [],
    [(0, top), (0, top), (0, top), (1, 2), (0, top), (0, top), (0, top), (1, 2)]⟩,
  ⟨"waiver", fun i ws => match ws with
      | [a, b, c, d, e, f, g] => r1 (waiver i a b c d e f g) | _ => [],
    fun ws => match ws with
      | [waived, manager, automated, backup, directive, clear, alternatives] =>
        [code (inRanges (bits 7) ws) (implies (yes waived) (yes manager && yes automated &&
          yes backup && yes directive && yes clear && yes alternatives))]
      | _ => [],
    bits 7⟩,
  ⟨"reversion", fun i ws => match ws with
      | [a, b, c] => r1 (reversion i a b c) | _ => [],
    fun ws => match ws with
      | [inEffect, lost, reverted] =>
        [code (inRanges (bits 3) ws) (implies (yes inEffect && yes lost) (yes reverted))]
      | _ => [],
    bits 3⟩,
  ⟨"smgcs", fun i ws => match ws with
      | [a, b, c, d, e] => r3 (smgcs i a b c d e) | _ => [],
    fun ws => match ws with
      | [covered, participated, planned, briefed, contained] =>
        let v := inRanges (bits 5) ws
        [code v (implies (yes covered) (yes participated)),
          code v (implies (yes planned) (yes briefed)),
          code v (implies (yes planned) (yes contained))]
      | _ => [],
    bits 5⟩,
  ⟨"pofz", fun i ws => match ws with
      | [a, b, c, d, e] => r2 (pofz i a b c d e) | _ => [],
    fun ws => match ws with
      | [applies, airports, standards, within, relocated] =>
        let v := inRanges (bits 5) ws
        [code v (implies (yes applies) (yes airports && yes standards)),
          code v (implies (yes applies && yes within) (yes relocated))]
      | _ => [],
    bits 5⟩,
  ⟨"deicePlan", fun i ws => match ws with
      | [a, b, c, d, e, f, g, h] => r5 (deicePlan i a b c d e f g h) | _ => [],
    fun ws => match ws with
      | [requested, participates, center, annual, triggers, notices, atcTrigger, submitted] =>
        let v := inRanges (bits 8) ws
        [code v (implies (yes requested) (yes participates)),
          code v (implies (yes requested) (yes center)),
          code v (implies (yes requested) (yes annual)),
          code v (implies (yes requested) (yes triggers && yes notices)),
          code v (implies (yes requested && yes atcTrigger) (yes submitted))]
      | _ => [],
    bits 8⟩,
  ⟨"deiceContent", fun i ws => match ws with
      | [a, b, c] => r2 (deiceContent i a b c) | _ => [],
    fun ws => match ws with
      | [requested, strategies, feedback] =>
        let v := inRanges (bits 3) ws
        [code v (implies (yes requested) (yes strategies)),
          code v (implies (yes requested) (yes feedback))]
      | _ => [],
    bits 3⟩,
  ⟨"deiceTraining", fun i ws => match ws with
      | [a, b, c, d, e, f] => r1 (deiceTraining i a b c d e f) | _ => [],
    fun ws => match ws with
      | [requested, _, delivered, operations, icing, queue] =>
        [code (inRanges ((0, 1) :: (1, 2) :: bits 4) ws)
          (implies (yes requested) (yes delivered && yes operations && yes icing && yes queue))]
      | _ => [],
    (0, 1) :: (1, 2) :: bits 4⟩,
  ⟨"deiceEvent", fun i ws => match ws with
      | [a, b, c, d, e, f] => r3 (deiceEvent i a b c d e f) | _ => [],
    fun ws => match ws with
      | [requested, _, coordinated, forwarded, imbalance, adjusted] =>
        let v := inRanges ((0, 1) :: (1, 3) :: bits 4) ws
        [code v (implies (yes requested) (yes coordinated)),
          code v (implies (yes requested) (yes forwarded)),
          code v (implies (yes requested && yes imbalance) (yes adjusted))]
      | _ => [],
    (0, 1) :: (1, 3) :: bits 4⟩,
  ⟨"deiceRelease", fun i ws => match ws with
      | [a, b, c, d, e, f, g, h] => r3 (deiceRelease i a b c d e f g h) | _ => [],
    fun ws => match ws with
      | [requested, edct, compliant, treated, stopped, released, believes, notified] =>
        let v := inRanges (bits 8) ws
        [code v (implies (yes requested && yes edct) (yes compliant)),
          code v (implies (yes requested && yes treated && !yes stopped) (yes released)),
          code v (implies (yes requested && yes believes) (yes notified))]
      | _ => [],
    bits 8⟩,
  ⟨"deiceCapacity", fun i ws => match ws with
      | [a, b, c, d] => r2 (deiceCapacity i a b c d) | _ => [],
    fun ws => match ws with
      | [requested, reduced, allocated, automatic] =>
        let v := inRanges (bits 4) ws
        [code v (implies (yes requested && yes reduced) (yes allocated)), code v (!yes automatic)]
      | _ => [],
    bits 4⟩,
  ⟨"deiceAdvice", fun i ws => match ws with
      | [a, b, c, d, e] => r2 (deiceAdvice i a b c d e) | _ => [],
    fun ws => match ws with
      | [covered, developed, requested, gateInPlan, gateHeld] =>
        let v := inRanges (bits 5) ws
        [code v (implies (yes covered) (yes developed)),
          code v (implies (yes requested && yes gateInPlan) (yes gateHeld))]
      | _ => [],
    bits 5⟩]

def find (name : String) : Export :=
  (exports.find? (·.name == name)).getD ⟨name, fun _ _ => [], fun _ => [], []⟩

/-- One call: prints its line and checks the reply against the policy, and against the intended
codes when the caller gives them. -/
def run (ids : IO.Ref UInt64) (e : Export) (ws : List UInt64)
    (intended : Option (List UInt64) := none) : IO Unit := do
  let id ← fresh ids
  let got := e.call id ws
  IO.println (line e.name (id :: ws) got)
  let expected := id :: e.policy ws
  require (got == expected) s!"{e.name} {ws}: {got}, policy {expected}"
  if let some c := intended then
    require (expected == id :: c) s!"{e.name} {ws}: the policy answers {expected}, not {c}"

def call (ids : IO.Ref UInt64) (name : String) (ws : List UInt64) (intended : List UInt64) :
    IO Unit :=
  run ids (find name) ws (some intended)

/-! Scenarios. -/

/-- The supervisor selects the active runway but has no authority to open it, airport management
and the military operations office have that authority, and an aircraft report has none. -/
def actors (ids : IO.Ref UInt64) : IO Unit := do
  call ids "selection" [1, 0, 0, 0, 0, 0, 1] [1, 1, 1, 1]
  call ids "selection" [2, 1, 0, 0, 0, 0, 1] [1, 1, 1, 1]
  call ids "selection" [2, 0, 0, 0, 0, 0, 1] [2, 1, 1, 1]
  call ids "selection" [3, 1, 0, 0, 0, 0, 1] [2, 1, 1, 1]
  call ids "selection" [1, 0, 1, 0, 1, 0, 0] [1, 2, 2, 2]
  call ids "authority" [3] [2]
  call ids "authority" [1] [1]
  call ids "authority" [2] [1]
  call ids "authority" [4] [2]
  call ids "authority" [0] [2]
  call ids "opening" [3, 1, 1, 1, 1, 1, 1, 1] [2, 1, 1]
  call ids "opening" [2, 1, 1, 1, 1, 1, 1, 1] [1, 1, 1]

/-- For a covered area, coordination without a letter fails the letter finding and a letter
without prior coordination fails the coordination finding.  A refresher not delivered before this
winter or one that leaves out a subject, no reversion at a loss of backup under a waiver, and a
waiver by someone other than the manager fail, while the training program delivered in time is
met.  Without a request, the trainings and the plan's strategies and feedback are met. -/
def timing (ids : IO.Ref UInt64) : IO Unit := do
  call ids "nonvisibility" [1, 1, 1] [1, 1]
  call ids "nonvisibility" [1, 1, 0] [1, 2]
  call ids "nonvisibility" [1, 0, 1] [2, 1]
  call ids "nonvisibility" [1, 0, 0] [2, 2]
  call ids "nonvisibility" [0, 0, 0] [1, 1]
  call ids "deiceTraining" [1, 2, 0, 1, 1, 1] [2]
  call ids "deiceTraining" [1, 1, 1, 1, 1, 1] [1]
  call ids "deiceTraining" [1, 2, 1, 1, 0, 1] [2]
  call ids "deiceTraining" [0, 2, 0, 0, 0, 0] [1]
  call ids "deiceContent" [1, 0, 1] [2, 1]
  call ids "deiceContent" [0, 0, 0] [1, 1]
  call ids "reversion" [1, 1, 0] [2]
  call ids "reversion" [0, 1, 0] [1]
  call ids "waiver" [1, 0, 1, 1, 1, 1, 1] [2]
  call ids "waiver" [0, 0, 0, 0, 0, 0, 0] [1]

/-- Under a request, the release finding during a ground stop requires no release and grants none,
the operator's expected departure clearance time is its own finding, and without a request
neither applies. -/
def release (ids : IO.Ref UInt64) : IO Unit := do
  call ids "deiceRelease" [1, 0, 0, 1, 0, 1, 0, 0] [1, 1, 1]
  call ids "deiceRelease" [1, 0, 0, 1, 0, 0, 0, 0] [1, 2, 1]
  call ids "deiceRelease" [1, 0, 0, 1, 1, 0, 0, 0] [1, 1, 1]
  call ids "deiceRelease" [1, 0, 0, 1, 1, 1, 0, 0] [1, 1, 1]
  call ids "deiceRelease" [1, 1, 0, 1, 0, 1, 1, 0] [2, 1, 2]
  call ids "deiceRelease" [0, 1, 0, 1, 0, 0, 1, 0] [1, 1, 1]

/-- A report for airport 10, runway 4, change 7, action open: exact, then a wrong airport,
runway, change, and action, and malformed action words. -/
def readiness (ids : IO.Ref UInt64) : IO Unit := do
  call ids "report" [10, 4, 7, 1, 10, 4, 7, 1] [1]
  call ids "report" [10, 4, 7, 1, 11, 4, 7, 1] [2]
  call ids "report" [10, 4, 7, 1, 10, 5, 7, 1] [2]
  call ids "report" [10, 4, 7, 1, 10, 4, 8, 1] [2]
  call ids "report" [10, 4, 7, 1, 10, 4, 7, 2] [2]
  call ids "report" [10, 4, 7, 1, 10, 4, 7, 0] [0]
  call ids "report" [10, 4, 7, 3, 10, 4, 7, 3] [0]
  call ids "report" [top, top, top, 2, top, top, top, 2] [1]
  call ids "report" [top, top, top, 2, top, top, top - 1, 2] [2]

/-- Recommendations for the checklist (items 1 to 8) and for the agreement (items 9 to 11) and
other content (item 12) in both directions, malformed item tags 0 and 13, exemptions, approval,
the separate participation of the two managers, the annual review against the plan's content,
scope, and a malformed word in a position that is irrelevant at the other words. -/
def recommendations (ids : IO.Ref UInt64) : IO Unit := do
  call ids "suggestion" [2, 1, 0] [2]
  call ids "suggestion" [8, 1, 1] [1]
  call ids "suggestion" [9, 1, 0] [2]
  call ids "suggestion" [9, 0, 0] [1]
  call ids "suggestion" [10, 1, 1] [1]
  call ids "suggestion" [10, 1, 0] [2]
  call ids "suggestion" [11, 1, 0] [2]
  call ids "suggestion" [11, 1, 1] [1]
  call ids "suggestion" [12, 1, 0] [2]
  call ids "suggestion" [12, 1, 1] [1]
  call ids "suggestion" [0, 0, 0] [0]
  call ids "suggestion" [13, 0, 0] [0]
  call ids "opening" [1, 1, 1, 1, 0, 1, 1, 1] [1, 2, 1]
  call ids "deiceAdvice" [1, 0, 0, 0, 0] [2, 1]
  call ids "deiceAdvice" [0, 0, 0, 1, 0] [1, 1]
  call ids "deiceAdvice" [0, 0, 1, 1, 0] [1, 2]
  call ids "deiceCapacity" [0, 0, 0, 1] [1, 2]
  call ids "deiceCapacity" [1, 0, 0, 1] [1, 2]
  call ids "deiceCapacity" [1, 1, 0, 0] [2, 1]
  call ids "deiceCapacity" [0, 1, 0, 0] [1, 1]
  call ids "deicePlan" [1, 1, 1, 1, 1, 1, 1, 0] [1, 1, 1, 1, 2]
  call ids "deicePlan" [1, 0, 1, 1, 1, 1, 0, 0] [2, 1, 1, 1, 1]
  call ids "deicePlan" [1, 1, 0, 1, 1, 1, 0, 0] [1, 2, 1, 1, 1]
  call ids "deicePlan" [1, 1, 1, 0, 1, 1, 0, 0] [1, 1, 2, 1, 1]
  call ids "deicePlan" [1, 1, 1, 1, 0, 1, 0, 0] [1, 1, 1, 2, 1]
  call ids "deicePlan" [0, 0, 0, 0, 0, 0, 0, 0] [1, 1, 1, 1, 1]
  call ids "deicePlan" [0, 0, 0, 0, 0, 0, 0, 2] [0, 0, 0, 0, 0]
  call ids "deiceEvent" [0, 2, 0, 0, 1, 0] [1, 1, 1]
  call ids "deiceEvent" [1, 2, 1, 0, 1, 1] [1, 2, 1]
  call ids "smgcs" [0, 0, 0, 0, 0] [1, 1, 1]
  call ids "smgcs" [1, 0, 1, 0, 0] [2, 2, 2]
  call ids "pofz" [0, 0, 0, 1, 0] [1, 1]
  call ids "pofz" [1, 1, 1, 1, 0] [1, 2]

/-- Calls of every export with identity words 0 and the top word, at the lowest valid words, and
with the first word whose range ends below the top word replaced by the top word. -/
def extremeIds : IO Unit := do
  for e in exports do
    let ws := e.ranges.map (·.1)
    for id in [(0 : UInt64), top] do
      let got := e.call id ws
      IO.println (line e.name (id :: ws) got)
      require (got == id :: e.policy ws && (e.policy ws).all (· != 0)) s!"{e.name} {id} {ws}: {got}"
      let p := (e.ranges.findIdx? (·.2 < top)).getD 0
      let bad := ws.set p top
      let got := e.call id bad
      IO.println (line e.name (id :: bad) got)
      require (got == id :: e.policy bad && (e.policy bad).all (· == 0))
        s!"{e.name} {id} {bad}: {got}"

/-- The facility's coordination of each event's time and its forwarding by the en route center's
traffic management unit, each missing alone, for the expected start, the actual start, and the
end, and malformed event tags. -/
def notices (ids : IO.Ref UInt64) : IO Unit := do
  for event in [1, 2, 3] do
    call ids "deiceEvent" [1, event, 1, 0, 0, 0] [1, 2, 1]
    call ids "deiceEvent" [1, event, 0, 1, 0, 0] [2, 1, 1]
    call ids "deiceEvent" [1, event, 1, 1, 0, 0] [1, 1, 1]
    call ids "deiceEvent" [1, event, 1, 1, 1, 0] [1, 1, 2]
    call ids "deiceEvent" [0, event, 0, 0, 1, 0] [1, 1, 1]
  call ids "deiceEvent" [1, 0, 1, 1, 0, 0] [0, 0, 0]
  call ids "deiceEvent" [1, 4, 1, 1, 0, 0] [0, 0, 0]

/-! Sweeps. -/

def product : List (List UInt64) → List (List UInt64)
  | [] => [[]]
  | vs :: rest => vs.flatMap fun v => (product rest).map (v :: ·)

def values (r : UInt64 × UInt64) : List UInt64 :=
  (List.range (r.2 - r.1 + 1).toNat).map fun k => r.1 + k.toUInt64

/-- Every valid combination of the words of each export but `report`, and for `report` every
combination of a target and a claim that agree or differ in each field. -/
def sweepValid (ids : IO.Ref UInt64) : IO Unit := do
  for e in exports do
    unless e.name == "report" do
      for ws in product (e.ranges.map values) do
        run ids e ws
  let e := find "report"
  for x in [1, 2] do
    for a in [10, 11] do for r in [4, 5] do for n in [7, 8] do for y in [(1 : UInt64), 2] do
      run ids e [10, 4, 7, x, a, r, n, y]

/-- In each position, the word one above its range, the words 2^32, 2^63, and the top word, and
the word one below a range that starts above 0, with the other words at their lowest valid
values. -/
def sweepMalformed (ids : IO.Ref UInt64) : IO Unit := do
  for e in exports do
    let base := e.ranges.map (·.1)
    for p in List.range e.ranges.length do
      let r := e.ranges[p]!
      let bad := (if r.2 < top then [r.2 + 1, 4294967296, 9223372036854775808, top] else []) ++
        (if 0 < r.1 then [r.1 - 1] else [])
      for w in bad do
        run ids e (base.set p w)

def cases : IO Unit := do
  extremeIds
  let ids ← IO.mkRef (1 : UInt64)
  actors ids
  timing ids
  release ids
  readiness ids
  recommendations ids
  notices ids
  sweepValid ids
  sweepMalformed ids

end TestSupport.ATC.FacilityPlan
