module

public import TestSupport.ATC.Ground
public import Demos.ATC.ArrivalCases

@[expose] public section

/-! Cases of the arrival export.  A reference host keeps the history of each key.  The expected
reply of each `observe` call comes from `reply`, the expected assessment after each call from
`reference`, both decided through the splits of the record, and the expected state word from
`layout`, which writes in the flag layout of `pack` the properties of the record that the flags
state.  None of these reads `advance`.  Each scenario also states the replies and the final
assessment that it intends, and the raw cases cover every state word below 2048, words above
it, and invalid tags. -/

namespace TestSupport.ATC.Arrival

open Demos.ATC.Arrival
open Demos.ATC.Arrival.Fact

abbrev Result := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def words (r : Result) : List UInt64 := [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2]

/-- An occurrence of `x` before any marking crossing. -/
def early (x : Fact) (fs : List Fact) : Bool := decide (Occurs x (.marking ∉ ·) fs)

/-- The state word that the record `fs` of one key means, in the layout of `pack`. -/
def layout (fs : List Fact) : UInt64 :=
  if Malformed fs then pack ⟨false, false, false, false, false, false, false, false, false, false,
    true⟩
  else pack ⟨decide (.marking ∈ fs), decide (.completion ∈ fs), decide (.threshold ∈ fs),
    decide (Occurs .completion (.threshold ∉ ·) fs), early .passed fs, early .rollout fs,
    early .exitAck fs || early .holdAck fs || early .exitSeen fs, early .lahsoAck fs,
    early .beyond fs, early .informed fs, false⟩

def allFacts : List Fact :=
  [marking, completion, threshold, passed, rollout, exitAck, holdAck, exitSeen, lahsoAck, beyond,
    informed, clearance, readback, motion, touchdown, stop, instructed]

def checkObserve (key state subject fact : UInt64) (expected : UInt64 × UInt64) : IO Unit := do
  let out := observe key state subject fact
  verifyWords "atcArrival" "observe" [key, state, subject, fact] [expected.1, expected.2]
    [out.1, out.2]

def checkAssess (state : UInt64) (expected : Result) : IO Unit :=
  verifyWords "atcArrival" "assess" [state] (words expected) (words (assess state))

/-- The calls of key `k` for the observations `rest` after `past`, from the word `state`. -/
def feed (k : UInt64) : UInt64 → List Observation → List Observation → IO UInt64
  | state, _, [] => pure state
  | state, past, o :: rest => do
    let next := layout (facts k (past ++ [o]))
    checkObserve k state o.key (tag o.fact) (next, reply k (facts k past) o)
    checkAssess next (reference (facts k (past ++ [o])))
    feed k next (past ++ [o]) rest

/-- The replies that `reply` specifies for the calls of key `k`. -/
def specReplies (k : UInt64) : List Observation → List Observation → List UInt64
  | _, [] => []
  | past, o :: rest => reply k (facts k past) o :: specReplies k (past ++ [o]) rest

/-- A stream that every key of `keys` receives in full, with the replies and the final
assessment that the scenario intends for each key. -/
def scenario (name : String) (stream : List Observation)
    (intended : List (UInt64 × List UInt64 × Result)) : IO Unit := do
  unless layout [] == 0 do
    throw <| IO.userError s!"{name}: the empty record does not mean the word 0"
  for (k, replies, final) in intended do
    unless specReplies k [] stream == replies do
      throw <| IO.userError s!"{name}, key {k}: the specification replies \
        {specReplies k [] stream}, not {replies}"
    unless reference (facts k stream) == final do
      throw <| IO.userError s!"{name}, key {k}: the specification assesses \
        {words (reference (facts k stream))}, not {words final}"
    checkAssess 0 (reference [])
    let last ← feed k 0 [] stream
    unless assess last == final do
      throw <| IO.userError s!"{name}, key {k}: the checker assesses {words (assess last)}"

def one (fs : List Fact) : List Observation := fs.map fun f => ⟨1, f⟩

/-! ## Scenarios -/

def scenarios : IO Unit := do
  -- A crossing instruction, its readback, and the start of motion do not cross the marking.
  scenario "clearance without entry" (one [clearance, readback, motion, threshold])
    [(1, [1, 1, 1, 1], (1, 2, 3, 3, 3, 3))]
  scenario "entry after clearance" (one [clearance, readback, motion, marking])
    [(1, [1, 1, 1, 1], (2, 3, 2, 2, 2, 3))]
  -- A reported stop on the runway is no completion, and an observation that the participant
  -- has left the runway on the far side is.
  scenario "reported stop" (one [clearance, readback, motion, marking, stop, threshold])
    [(1, [1, 1, 1, 1, 1, 1], (2, 2, 2, 2, 2, 2))]
  scenario "observed clear of the runway"
    (one [clearance, readback, motion, marking, completion, threshold])
    [(1, [1, 1, 1, 1, 1, 1], (3, 1, 2, 2, 2, 1))]
  scenario "stop short of the marking" (one [clearance, readback, motion, stop, threshold])
    [(1, [1, 1, 1, 1, 1], (1, 2, 3, 3, 3, 3))]
  -- An acknowledgment after the marking crossing repairs nothing; before it, it meets (c).
  scenario "late acknowledgment" (one [threshold, rollout, marking, holdAck])
    [(1, [1, 1, 1, 4], (2, 2, 2, 2, 2, 2))]
  scenario "early acknowledgment" (one [threshold, rollout, holdAck, marking])
    [(1, [1, 1, 1, 1], (2, 2, 2, 1, 2, 1))]
  scenario "late antecedents" (one [marking, passed, informed, beyond, lahsoAck, exitSeen])
    [(1, [1, 4, 4, 4, 4, 4], (2, 3, 2, 2, 2, 3))]
  -- An early threshold closes (a); a completion first meets it.  An observed exact tie is
  -- placed with the threshold first.
  scenario "threshold before completion" (one [marking, threshold, completion])
    [(1, [1, 1, 1], (3, 2, 2, 2, 2, 2))]
  scenario "completion before threshold" (one [marking, completion, threshold])
    [(1, [1, 1, 1], (3, 1, 2, 2, 2, 1))]
  scenario "threshold before entry" (one [threshold, marking, completion])
    [(1, [1, 1, 1], (3, 2, 2, 2, 2, 2))]
  -- Land and hold short: acknowledged clearance, the point beyond its hold-short point, and the
  -- crossing participant informed, all before the marking crossing.
  scenario "land and hold short"
    (one [instructed, lahsoAck, beyond, informed, clearance, readback, motion, marking, threshold,
      touchdown, completion])
    [(1, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], (3, 2, 2, 2, 1, 1))]
  scenario "land and hold short, participant not informed"
    (one [instructed, lahsoAck, beyond, clearance, readback, motion, marking, threshold,
      touchdown, completion])
    [(1, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], (3, 2, 2, 2, 2, 2))]
  scenario "land and hold short, threshold ahead" (one [lahsoAck, beyond, informed, marking])
    [(1, [1, 1, 1, 1], (2, 3, 2, 2, 1, 1))]
  -- Passage and a completed landing roll with an exit instruction or an observed exit.
  scenario "arrival passed" (one [threshold, touchdown, passed, marking])
    [(1, [1, 1, 1, 1], (2, 2, 1, 2, 2, 1))]
  scenario "roll and exit instruction" (one [threshold, touchdown, exitAck, rollout, marking])
    [(1, [1, 1, 1, 1, 1], (2, 2, 2, 1, 2, 1))]
  scenario "touchdown alone" (one [threshold, touchdown, holdAck, marking])
    [(1, [1, 1, 1, 1], (2, 2, 2, 2, 2, 2))]
  -- The dated record, in both orders of entry and touchdown.
  scenario "dated record" (one Demos.ATC.Arrival.Cases.dated)
    [(1, [1, 1, 1, 1, 1, 1], (2, 2, 2, 2, 2, 2))]
  scenario "dated record, touchdown first" (one Demos.ATC.Arrival.Cases.datedSwapped)
    [(1, [1, 1, 1, 1, 1, 1], (2, 2, 2, 2, 2, 2))]
  -- Two members of a convoy, keys 1 and 2, crossing ahead of one arrival, and a separate
  -- aircraft, key 3, crossing ahead of another arrival.  Neither the other member nor the
  -- separate aircraft updates key 1.
  scenario "convoy and separate aircraft"
    [⟨1, marking⟩, ⟨2, marking⟩, ⟨2, completion⟩, ⟨3, marking⟩, ⟨3, completion⟩,
      ⟨1, threshold⟩, ⟨2, threshold⟩]
    [(1, [1, 2, 2, 2, 2, 1, 2], (2, 2, 2, 2, 2, 2)),
      (2, [2, 1, 1, 2, 2, 2, 1], (3, 1, 2, 2, 2, 1)),
      (3, [2, 2, 2, 1, 1, 2, 2], (3, 1, 2, 2, 2, 1))]
  -- Malformed evidence: the record is rejected and stays so.
  scenario "repeated marking" (one [marking, marking, passed, completion])
    [(1, [1, 3, 3, 3], (4, 0, 0, 0, 0, 0))]
  scenario "completion without entry" (one [completion, marking])
    [(1, [3, 3], (4, 0, 0, 0, 0, 0))]
  scenario "repeated threshold" (one [threshold, marking, threshold])
    [(1, [1, 1, 3], (4, 0, 0, 0, 0, 0))]
  scenario "repeated completion" (one [marking, completion, completion])
    [(1, [1, 1, 3], (4, 0, 0, 0, 0, 0))]

/-! ## Raw words -/

/-- Layouts that some record reaches, each with one record, by breadth-first search over the
records of key 7 through `layout` alone. -/
def reachable : List (UInt64 × List Fact) :=
  let step (acc : List (UInt64 × List Fact) × List (List Fact)) (fs : List Fact) :=
    allFacts.foldl (fun (acc : List (UInt64 × List Fact) × List (List Fact)) f =>
      let g := fs ++ [f]
      let w := layout g
      if acc.1.any (·.1 == w) then acc else ((w, g) :: acc.1, g :: acc.2)) acc
  let rec go : Nat → List (UInt64 × List Fact) → List (List Fact) → List (UInt64 × List Fact)
    | 0, seen, _ => seen
    | _, seen, [] => seen
    | n + 1, seen, frontier =>
      let next := frontier.foldl step (seen, [])
      go n next.1 next.2
  go 32 [(layout [], [])] [[]]

def top : UInt64 := 18446744073709551615

def raw : IO Unit := do
  let known := reachable
  let record (w : UInt64) : Option (List Fact) := (known.find? (·.1 == w)).map (·.2)
  let k : UInt64 := 7
  for i in List.range 2048 do
    let w := i.toUInt64
    match record w with
    | some fs =>
      unless valid w do
        throw <| IO.userError s!"state {w}: reached by {repr fs} but refused"
      checkAssess w (reference fs)
      let fact : UInt64 := (i % 19).toUInt64
      let subject : UInt64 := if i % 5 = 0 then 8 else k
      let past : List Observation := fs.map fun f => ⟨k, f⟩
      match allFacts.find? (tag · == fact) with
      | some f =>
        let o : Observation := ⟨subject, f⟩
        checkObserve k w subject fact (layout (facts k (past ++ [o])), reply k fs o)
      | none => checkObserve k w subject fact (w, 0)
    | none =>
      if valid w then
        throw <| IO.userError s!"state {w}: accepted but reached by no record"
      checkAssess w (0, 0, 0, 0, 0, 0)
      checkObserve k w k ((i % 17 + 1).toUInt64) (w, 0)
  for w in ([2048, 4095, 4294967296, 9223372036854775808, top] : List UInt64) do
    checkAssess w (0, 0, 0, 0, 0, 0)
    for fact in ([1, 4, 17] : List UInt64) do
      checkObserve k w k fact (w, 0)
      checkObserve k w 8 fact (w, 0)
  for (w, _) in known.filter (fun p => p.2.length ≤ 2) do
    for fact in ([0, 18, 19, 255, 4294967296, 9223372036854775808, top] : List UInt64) do
      checkObserve k w k fact (w, 0)
      checkObserve k w 8 fact (w, 0)
  for (w, fs) in known.filter (fun p => p.2.length ≤ 1) do
    for f in allFacts do
      for subject in [k, 8, top] do
        let o : Observation := ⟨subject, f⟩
        let past : List Observation := fs.map fun g => ⟨k, g⟩
        checkObserve k w subject (tag f) (layout (facts k (past ++ [o])), reply k fs o)

def cases : IO Unit := do
  scenarios
  raw

end TestSupport.ATC.Arrival
