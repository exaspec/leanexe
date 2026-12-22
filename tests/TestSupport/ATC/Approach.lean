module

public import Demos.ATC.ApproachCases

@[expose] public section

/-! Cases of the arrival export.  A reference host keeps the history of the well-formed records
and takes the expected results from the independent specification, deciding each predicate of
`Demos/ATC/ApproachSpec.lean` on that history: the flags of the state word, the code from
`Permitted`, the failure word from `Meets` and `Test.index`, and the status word from the
predicates after the record.  Each scenario call also states the reply code that the scenario
intends.  Further cases cover the state words of witness histories with every mode and act and
several masks, keys that differ in one word, malformed words of every kind, and state words that
no history produces, where the specification gives no meaning and the cases check the results
that hold for every word.  The reference host uses the module's encoders for state and record
words, so the literal cases decode raw words into records written out by hand and compare a
raw-word series with result words written out from the documented layout. -/

namespace TestSupport.ATC.Approach

open Demos.ATC
open Demos.ATC.Approach
open Demos.ATC.Approach.Cases (kA kB kC kD toCall)

/-- The flags that the specification gives the history, each decided from its predicate. -/
def specFlags (v : Visit) (h : List Record) : Flags :=
  ⟨⟨decide (Cleared h v), decide (GoAround h v), decide (Spent h v)⟩,
    ⟨decide (Crossed h v), decide (Landed h v), decide (Decelerated h v), decide (Blocked h v),
      decide (Occupied h v), decide (Incursion h v), decide (Ended h v)⟩,
    ⟨decide (Reevaluate h v), decide (AlignInform h v), decide (AlignControl h v),
      decide (TurnDue h v), decide (HoldDue h v), decide (TaxiDue h v), decide (EnterDue h v),
      decide (GroundDue h v), decide (LocalDue h v), decide (ReadbackDue h v),
      decide (RequestDue h v), decide (AckDue h v)⟩,
    ⟨decide (Failed h v .fresh), decide (Failed h v .runway), decide (Failed h v .runwayFirst),
      decide (Failed h v .shortened), decide (Failed h v .change), decide (Failed h v .unseen),
      decide (Failed h v .traffic), decide (Failed h v .alignment),
      decide (Failed h v .separation), decide (Failed h v .luaw), decide (Failed h v .wake),
      decide (Failed h v .geometry), decide (Failed h v .thresholdAuthority),
      decide (Failed h v .threshold), decide (Failed h v .authority),
      decide (Failed h v .goAround), decide (Failed h v .crossed), decide (Failed h v .surface),
      decide (Failed h v .hold), decide (Failed h v .ident), decide (Failed h v .readback),
      decide (Failed h v .exitDuties), decide (Failed h v .transfer)⟩⟩

/-- The status word that the specification gives the history. -/
def specStatus (v : Visit) (h : List Record) : UInt64 :=
  Status.word ⟨decide (Cleared h v), decide (Occupied h v), decide (Incursion h v),
    decide (DutyDue h v), decide (Released h v), decide (Evidence h v)⟩

/-- The failure word that the specification gives a record: bit `t.index` for each failed test. -/
def specFailed (h : List Record) (v : Visit) (j : Judgment) (a : Act) : UInt64 :=
  Test.all.foldl (fun w t => if decide (Meets h v j a t) then w else w + (1 <<< t.index)) 0

/-- The results that the specification gives one call on the state word of the history `h`. -/
def expected (k : Key) (h : List Record) (c : Call) : Out :=
  let state := pack (specFlags k.visit h)
  match c.record? with
  | none => ⟨state, 0, 0, 0⟩
  | some r =>
    if r.visit = k.visit then
      let code := (if r.mode = .observe then 2 else 0) +
        (if decide (Permitted h k.visit r.act r.judgment) then 1 else 2)
      let after := if r.mode = .observe then h ++ [r] else h
      ⟨pack (specFlags k.visit after), code, specFailed h k.visit r.judgment r.act,
        specStatus k.visit after⟩
    else ⟨state, if c.key.operation = k.operation then 6 else 5, 0, specStatus k.visit h⟩

def words (k : Key) (state : UInt64) (c : Call) : List UInt64 :=
  [k.airport, k.strip, k.aircraft, k.controller, k.operation, state, c.key.airport, c.key.strip,
    c.key.aircraft, c.key.controller, c.key.operation, c.mode, c.act, c.needs, c.says, c.checks]

def results (o : Out) : List UInt64 := [o.state, o.code, o.failed, o.status]

def line (k : Key) (state : UInt64) (c : Call) (out : Out) : String :=
  let args := " ".intercalate ((words k state c).map fun v => s!"i64:{v}")
  let kind := "list:" ++ ",".intercalate (List.replicate 4 "i64")
  s!"atcApproach|approach|{kind}|{args}|{" ".intercalate ((results out).map toString)}|0|0"

/-- One call on a state word, against the expected results. -/
def check (k : Key) (state : UInt64) (c : Call) (want : Out) : IO Unit := do
  let got := approach k state c.key c.mode c.act c.needs c.says c.checks
  unless got == want do
    throw <| IO.userError s!"{words k state c}: expected {results want}, got {results got}"
  IO.println (line k state c want)

/-- A series of calls for the visit `k` from the state word 0.  Each entry gives the call and
the code that the scenario intends. -/
def series (k : Key) (cs : List (Call × UInt64)) : IO Unit := do
  let mut h : List Record := []
  let mut state : UInt64 := 0
  for (c, intended) in cs do
    unless state == pack (specFlags k.visit h) do
      throw <| IO.userError s!"state word {state} differs from the specification"
    let want := expected k h c
    unless want.code == intended do
      throw <| IO.userError
        s!"{words k state c}: the specification replies {want.code}, not {intended}"
    check k state c want
    state := want.state
    h := h ++ c.record?.toList

/-- A scenario's records as calls, each with its intended code. -/
def calls (h : List Record) (codes : List UInt64) : List (Call × UInt64) :=
  (h.map toCall).zip codes

/-- The runway 4 sequence for the three keys over the whole interleaved stream: A ends
inconclusive, and B and C are released. -/
def runway4 : IO Unit := do
  let h := Cases.runway4Sequence
  series kA (calls h [5, 5, 5, 5, 5, 5, 3, 3, 2, 3, 3, 5, 5, 5, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
    5, 5, 5, 5, 5, 5, 5, 5])
  series kB (calls h [3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 3, 3, 4, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5,
    5, 5, 5, 5, 5, 5, 5, 5])
  series kC (calls h [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 3,
    3, 3, 3, 3, 3, 3, 3, 3])

/-- The key words of A's approach to runway 31. -/
def kA31 : Key := ⟨1, 31, 10, 1, 6⟩

/-- The other scenarios of the cases module, each for the key of its visit. -/
def scenarios : IO Unit := do
  series kA31 (calls Cases.affirmative [5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
  series kA (calls Cases.affirmative [3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5])
  series kA (calls Cases.misalignment [3, 2, 3, 3, 3, 2, 3, 1])
  series kA (calls Cases.runwayChange [3, 3, 3, 3, 3, 5, 5, 3])
  series kA31 (calls Cases.runwayChange [5, 5, 5, 5, 5, 2, 1, 5])
  series kD (calls Cases.unclearedLanding [4, 4, 4, 3, 3])
  series kD (calls Cases.lateClearance [4, 3, 3, 3])
  series kD (calls Cases.continueThenLand [3, 3, 4, 4, 3])
  series kD (calls Cases.ignoredGoAround [3, 3, 3, 3, 3, 4, 3])
  series kD (calls Cases.clearAfterGoAround [3, 3, 3, 3, 4, 4])
  series kD (calls Cases.pilotGoAround [3, 3, 3, 4, 3, 3])
  series kD (calls Cases.withheldGoAround [3, 3, 3, 3])
  series kD (calls Cases.anticipation [4, 3, 4, 3])
  series kD (calls Cases.wrongRunway [3, 4, 4, 4])
  series kD (calls Cases.missingHold [3, 3, 3, 3, 3, 4, 3, 4])
  series kD (calls Cases.taxiHold [3, 3, 3, 3, 3, 4, 3, 3, 3, 3])
  series kD (calls Cases.readbacks [3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 3])
  series kD (calls Cases.taxiAfterExit [3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
  series kD (calls Cases.lateTaxi [3, 3, 3, 3, 3, 3, 4, 3, 3, 3])
  series kD (calls Cases.enterAfterExit [3, 3, 3, 3, 3, 4, 3, 3])
  series kD (calls Cases.noThreshold [3, 3, 4])
  series kD (calls Cases.lowGoAround [3, 3, 3, 3, 3, 3])
  series kD (calls Cases.lateContinue [3, 3, 3, 3, 3, 4, 3])
  series kD (calls Cases.otherSurface [3, 3, 4, 3])
  series kD (calls Cases.unidentified [3, 4, 3])
  series kA (calls Cases.staleClear [3, 3, 3, 3, 3, 4, 3])
  series kD (calls Cases.continueAfterClear [3, 3, 3, 3])
  series kD (calls Cases.misalignedIntent [3, 3, 3, 3])
  series kD (calls Cases.wrongReadback [3, 4, 3, 3])
  series kD (calls Cases.rogerAfterWrong [3, 4, 4])
  series kD (calls Cases.overflight [3, 3, 3, 3, 3, 3])
  series kD (calls Cases.unseparatedContinued [3, 3, 3, 3, 4, 4])
  series kD (calls Cases.entryMissing [3, 3, 3, 3, 3, 3, 3, 4])
  series kA (calls Cases.changeAfterGoAround [3, 3, 3, 3, 3, 5, 5, 5, 5, 5])
  series ⟨1, 4, 10, 1, 4⟩ (calls Cases.changeAfterGoAround [5, 5, 5, 5, 5, 3, 3, 3, 5, 5])
  series kA31 (calls Cases.changeAfterGoAround [5, 5, 5, 5, 5, 5, 5, 5, 3, 3])

def top : UInt64 := 18446744073709551615

/-- Keys that differ from the addressed key in one word each, and keys at the top of the word
range. -/
def keys : IO Unit := do
  let clear : Call := ⟨kD, 1, 0, 0, 3, 29⟩
  series kD [(clear, 3), ({ clear with key := ⟨2, 4, 13, 1, 5⟩ }, 6),
    ({ clear with key := ⟨1, 31, 13, 1, 5⟩ }, 6), ({ clear with key := ⟨1, 4, 10, 1, 5⟩ }, 6),
    ({ clear with key := ⟨1, 4, 13, 2, 5⟩ }, 6), ({ clear with key := ⟨1, 4, 13, 1, 6⟩ }, 5),
    (⟨kD, 1, 13, 0, 128, 0⟩, 3)]
  let k : Key := ⟨top, top, top, top, top⟩
  series k [(⟨k, 1, 0, 0, 3, 29⟩, 3), (⟨⟨top, top, top, top, top - 1⟩, 1, 17, 0, 0, 32⟩, 5),
    (⟨⟨0, top, top, top, top⟩, 1, 17, 0, 0, 32⟩, 6),
    (⟨⟨top, top, top, 0, top⟩, 1, 17, 0, 0, 32⟩, 6),
    (⟨k, 1, 17, 0, 0, 32⟩, 3), (⟨k, 0, 18, 0, 0, 0⟩, 1)]

/-- Malformed words in a series record nothing, and the series continues. -/
def malformed : IO Unit :=
  series kD [(⟨kD, 1, 0, 0, 3, 29⟩, 3), (⟨kD, 2, 13, 0, 128, 0⟩, 0), (⟨kD, 1, 26, 0, 128, 0⟩, 0),
    (⟨kD, 1, 13, 512, 128, 0⟩, 0), (⟨kD, 1, 13, 0, 1024, 0⟩, 0), (⟨kD, 1, 13, 0, 128, 64⟩, 0),
    (⟨kD, top, top, top, top, top⟩, 0), (⟨⟨1, 4, 13, 1, 6⟩, 2, 13, 0, 128, 0⟩, 0),
    (⟨⟨1, 4, 13, 1, 6⟩, 1, 13, 0, 128, top⟩, 0), (⟨kD, 1, 13, 0, 128, 0⟩, 3)]

/-- The histories whose state words the `states` cases use: every prefix of the scenarios of
arrival D. -/
def witnesses : List (List Record) :=
  ([Cases.unclearedLanding, Cases.lateClearance, Cases.continueThenLand, Cases.ignoredGoAround,
    Cases.clearAfterGoAround, Cases.pilotGoAround, Cases.withheldGoAround, Cases.anticipation,
    Cases.wrongRunway, Cases.missingHold, Cases.taxiHold, Cases.readbacks, Cases.lateTaxi,
    Cases.enterAfterExit, Cases.lowGoAround, Cases.otherSurface, Cases.continueAfterClear,
    Cases.misalignedIntent, Cases.wrongReadback, Cases.rogerAfterWrong, Cases.overflight,
    Cases.entryMissing].map fun h =>
      (List.range (h.length + 1)).map h.take).flatten

/-- The masks of the `states` cases: none, a clearance with every check, every flag, a hold
short with its read back and separation at the threshold, a reply with only the
identification, a correct read back without it, and directions with the runway entry. -/
def masks : List (UInt64 × UInt64 × UInt64) :=
  [(0, 0, 0), (0, 3, 29), (511, 1023, 63), (32, 448, 32), (0, 128, 0), (0, 256, 0),
    (192, 512, 0)]

/-- The state word of each witness history with each mode, act, and mask, on the matching key, a
key with another operation word, and a key with another strip, against the specification on that
history.  Each word appears once. -/
def states : IO Unit := do
  let mut seen : List UInt64 := []
  for h in witnesses do
    let x := pack (specFlags kD.visit h)
    if seen.contains x then continue
    seen := x :: seen
    for mode in [0, 1] do
      for act in (List.range 26).map Nat.toUInt64 do
        for (n, s, c) in masks do
          check kD x ⟨kD, mode, act, n, s, c⟩ (expected kD h ⟨kD, mode, act, n, s, c⟩)
    check kD x ⟨⟨1, 4, 13, 1, 6⟩, 1, 18, 0, 0, 0⟩ ⟨x, 5, 0, specStatus kD.visit h⟩
    check kD x ⟨⟨1, 31, 13, 1, 5⟩, 1, 18, 0, 0, 0⟩ ⟨x, 6, 0, specStatus kD.visit h⟩

/-- State words below 2^45 that no history produces: each single bit, every bit, and the
patterns of every field.  The specification gives them no meaning, so these cases check what
`approach_invariants` states for every word: a code from 1 to 4 on the addressed key, odd
exactly when the failure word is 0, a failure word below 2^23 with no bit of a test that does
not concern the act, a status word below 64, a proposal that returns the word, and an
observation that keeps every evidence bit and adds the failed tests.  The printed results are
the module's, which the compiled module must reproduce.  Words of 2^45 and above are
malformed. -/
def unreachable : IO Unit := do
  let singles := (List.range 45).map fun i => (1 : UInt64) <<< i.toUInt64
  let fields : List UInt64 := [7, 1016, 4193280, 17592182177792, 35184367894528, 35184372088831,
    12345678901234, 1 + 1024 + 4194304]
  for x in singles ++ fields do
    for mode in [0, 1] do
      for act in (List.range 26).map Nat.toUInt64 do
        let c : Call := ⟨kD, mode, act, 511, 1023, 63⟩
        let got := approach kD x kD mode act 511 1023 63
        unless 1 ≤ got.code ∧ got.code ≤ 4 ∧ got.failed < 8388608 ∧ got.status < 64 do
          throw <| IO.userError s!"{words kD x c}: results {results got} out of range"
        unless (got.code == 1 || got.code == 3) == (got.failed == 0) do
          throw <| IO.userError s!"{words kD x c}: the code disagrees with the failure word"
        for t in Test.all do
          if !decide (Applies (actOf act) t) && bitAt got.failed t.index != 0 then
            throw <| IO.userError s!"{words kD x c}: a test that does not concern the act failed"
          if mode = 1 && (unpack got.state).evidence.get t !=
              ((unpack x).evidence.get t || bitAt got.failed t.index == 1) then
            throw <| IO.userError s!"{words kD x c}: the evidence lost or missed a failure"
        if mode = 0 ∧ got.state ≠ x then
          throw <| IO.userError s!"{words kD x c}: a proposal changed the state word"
        IO.println (line kD x c got)
  for x in [35184372088832, 35184372088833, 70368744177663, top] do
    for act in [0, 18, 22] do
      check kD x ⟨kD, 1, act, 0, 3, 29⟩ ⟨x, 0, 0, 0⟩
    check kD x ⟨⟨1, 4, 13, 1, 6⟩, 1, 18, 0, 0, 0⟩ ⟨x, 0, 0, 0⟩

/-- Arrival D's visit, written out. -/
def visitD : Visit := ⟨⟨⟨1⟩, ⟨4⟩⟩, ⟨13⟩, ⟨1⟩, ⟨5⟩⟩

def noNeeds : Needs := ⟨false, false, false, false, false, false, false, false, false⟩
def saysNothing : Says := ⟨false, false, false, false, false, false, false, false, false, false⟩
def noChecks : Checks := ⟨false, false, false, false, false, false⟩

/-- Raw words decoded against records written out by hand: each act code, each bit of each mask,
and a clearance's masks. -/
def literals : IO Unit := do
  let acts : List Act := [.clear, .withhold, .goAround, .inform, .verify, .turnOff, .taxi,
    .request, .change, .require, .protectGround, .protectLocal, .readback, .acknowledge, .intent,
    .misaligned, .aligned, .threshold, .touchdown, .wrongSurface, .decelerate, .blocked, .exit,
    .left, .transfer, .noReply]
  let needs : List Needs := [{ noNeeds with shortened := true }, { noNeeds with change := true },
    { noNeeds with unseen := true }, { noNeeds with traffic := true },
    { noNeeds with turn := true }, { noNeeds with hold := true }, { noNeeds with taxi := true },
    { noNeeds with enter := true }, { noNeeds with intersection := true }]
  let says : List Says := [{ saysNothing with runwayFirst := true },
    { saysNothing with runway := true }, { saysNothing with shortened := true },
    { saysNothing with change := true }, { saysNothing with unseen := true },
    { saysNothing with traffic := true }, { saysNothing with hold := true },
    { saysNothing with ident := true }, { saysNothing with correct := true },
    { saysNothing with enter := true }]
  let checks : List Checks := [{ noChecks with separated := true },
    { noChecks with anticipated := true }, { noChecks with luaw := true },
    { noChecks with wake := true }, { noChecks with geometry := true },
    { noChecks with threshold := true }]
  let mut decoded : List (Call × Record) := []
  for (a, i) in acts.zip (List.range 26) do
    decoded := decoded ++ [(⟨kD, 1, i.toUInt64, 0, 0, 0⟩,
      ⟨visitD, .observe, a, ⟨noNeeds, saysNothing, noChecks⟩⟩)]
  for (n, i) in needs.zip (List.range 9) do
    decoded := decoded ++ [(⟨kD, 0, 9, (1 : UInt64) <<< i.toUInt64, 0, 0⟩,
      ⟨visitD, .propose, .require, ⟨n, saysNothing, noChecks⟩⟩)]
  for (s, i) in says.zip (List.range 10) do
    decoded := decoded ++ [(⟨kD, 0, 0, 0, (1 : UInt64) <<< i.toUInt64, 0⟩,
      ⟨visitD, .propose, .clear, ⟨noNeeds, s, noChecks⟩⟩)]
  for (c, i) in checks.zip (List.range 6) do
    decoded := decoded ++ [(⟨kD, 1, 17, 0, 0, (1 : UInt64) <<< i.toUInt64⟩,
      ⟨visitD, .observe, .threshold, ⟨noNeeds, saysNothing, c⟩⟩)]
  decoded := decoded ++ [(⟨kD, 1, 0, 0, 3, 29⟩, ⟨visitD, .observe, .clear,
    ⟨noNeeds, { saysNothing with runwayFirst := true, runway := true },
      ⟨true, false, true, true, true, false⟩⟩⟩)]
  for (c, r) in decoded do
    unless c.record? == some r do
      throw <| IO.userError s!"{words kD 0 c}: the words do not decode to the written record"
  let raw : List (Call × Out) :=
    [(⟨kD, 1, 0, 0, 3, 29⟩, ⟨2097153, 3, 0, 9⟩), (⟨kD, 1, 13, 0, 128, 0⟩, ⟨1, 3, 0, 1⟩),
      (⟨kD, 1, 17, 0, 0, 32⟩, ⟨137, 3, 0, 3⟩), (⟨kD, 0, 18, 0, 0, 0⟩, ⟨137, 1, 0, 3⟩),
      (⟨kD, 1, 18, 0, 0, 0⟩, ⟨157, 3, 0, 3⟩), (⟨kD, 1, 9, 48, 0, 0⟩, ⟨24733, 3, 0, 11⟩),
      (⟨kD, 1, 5, 0, 64, 0⟩, ⟨2621597, 3, 0, 11⟩),
      (⟨kD, 1, 13, 0, 128, 0⟩, ⟨4398048084125, 4, 1048576, 43⟩),
      (⟨kD, 1, 25, 0, 0, 0⟩, ⟨4398048084125, 3, 0, 43⟩),
      (⟨kD, 1, 7, 0, 0, 0⟩, ⟨4398049132701, 3, 0, 43⟩),
      (⟨kD, 1, 12, 0, 384, 0⟩, ⟨4398046511261, 3, 0, 35⟩),
      (⟨kD, 1, 22, 0, 0, 0⟩, ⟨4398046511644, 3, 0, 48⟩),
      (⟨⟨1, 4, 13, 1, 6⟩, 1, 22, 0, 0, 0⟩, ⟨4398046511644, 5, 0, 48⟩)]
  let mut h : List Record := []
  let mut state : UInt64 := 0
  for (c, want) in raw do
    unless expected kD h c == want do
      throw <| IO.userError
        s!"{words kD state c}: the specification gives {results (expected kD h c)}"
    check kD state c want
    state := want.state
    h := h ++ c.record?.toList

def cases : IO Unit := do
  literals
  runway4
  scenarios
  keys
  malformed
  states
  unreachable

end TestSupport.ATC.Approach
