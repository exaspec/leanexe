module

public import Demos.ATC.ApronExport

@[expose] public section

/-! Cases of the apron module.  A reference host keeps the source board beside the board words and
makes the calls of `Demos.ATC.Apron.WordBoard.apply` for each fact: `grantVerdict` for a grant,
`escortView` and `proposal` for an entry, `updateCell` for every party and place, and `updateStatus`
for every party.  Each reply is compared with the source functions on the source board
(`Board.judge`, `Board.escort`, `decide`, `cellStep`, and `statusStep`), the board words after each
fact with the words of the source board and with the words of
`Demos.ATC.Apron.WordBoard.applyTouched`, which makes only the calls of the cells and statuses that
the fact can change, and the findings of the proposals and the verdicts that a scenario names with
the findings and verdicts that it intends.  The theorems `Demos.ATC.Apron.run_represents`,
`decide_iff`, and `judged` give the source functions their meaning in the specification.  Malformed
words take their expected results from the word-level rules: the code of the first failing check,
with the cell or status words as received, the untrusted verdict, the empty view, or every finding.
-/

namespace TestSupport.ATC.Apron

open Demos.ATC.Apron Demos.ATC.Apron.Cases

def top : UInt64 := 18446744073709551615

def parties : List Party := [.aircraft, .traffic, .tug, .escort, .inspection, .crew]

def places : List Place := [.outside, .parking, .ramp, .movement, .safety]

def kinds (n : Nat) : String :=
  if n = 1 then "i64" else "list:" ++ ",".intercalate (List.replicate n "i64")

def line (name : String) (args results : List UInt64) : String :=
  let a := " ".intercalate (args.map fun v => s!"i64:{v}")
  let r := " ".intercalate (results.map toString)
  s!"atcApron|{name}|{kinds results.length}|{a}|{r}|0|0"

def check {α : Type} [BEq α] [Repr α] (what : String) (expected result : α) : IO Unit := do
  unless result == expected do
    throw <| IO.userError s!"{what}: expected {repr expected}, got {repr result}"

def verdictCase (a : AirportWords) (g : GrantWords) (located here : UInt64) (leader : CellWords)
    (expected : UInt64 × UInt64) : IO Unit := do
  check s!"grantVerdict {repr g}" expected (grantVerdict a g located here leader)
  IO.println (line "grantVerdict" (a.list ++ g.list ++ [located, here] ++ leader.list)
    [expected.1, expected.2])

def viewCase (a : AirportWords) (pl : UInt64) (c : CellWords) (s : StatusWords)
    (disputed : UInt64) (expected : EscortWords × UInt64) : IO Unit := do
  check s!"escortView {pl}" expected (escortView a pl c s disputed)
  IO.println (line "escortView" (a.list ++ [pl] ++ c.list ++ s.list ++ [disputed])
    (expected.1.list ++ [expected.2]))

def proposalCase (a : AirportWords) (p pl : UInt64) (c : CellWords) (s : StatusWords)
    (e : EscortWords) (disputed : UInt64) (expected : FindingsWords × UInt64) : IO Unit := do
  check s!"proposal {p} {pl}" expected (proposal a p pl c s e disputed)
  IO.println (line "proposal" (a.list ++ [p, pl] ++ c.list ++ s.list ++ e.list ++ [disputed])
    (expected.1.list ++ [expected.2]))

def cellCase (a : AirportWords) (p pl : UInt64) (c : CellWords) (here : UInt64) (x : ActWords)
    (v clean : UInt64) (expected : CellWords × UInt64) : IO Unit := do
  check s!"updateCell {p} {pl} {repr x}" expected (updateCell a p pl c here x v clean)
  IO.println (line "updateCell" (a.list ++ [p, pl] ++ c.list ++ [here] ++ x.list ++ [v, clean])
    (expected.1.list ++ [expected.2]))

def statusCase (p : UInt64) (s : StatusWords) (x : ActWords) (expected : StatusWords × UInt64) :
    IO Unit := do
  check s!"updateStatus {p} {repr x}" expected (updateStatus p s x)
  IO.println (line "updateStatus" ([p] ++ s.list ++ x.list) (expected.1.list ++ [expected.2]))

/-- The reference host: the airport, the source board, and the board words. -/
structure Host where
  airport : Airport
  board : Board
  words : WordBoard

def start (a : Airport) : Host := ⟨a, Board.empty, WordBoard.empty⟩

/-- The board words are the words of the source board. -/
def same (h : Host) : IO Unit := do
  for q in parties do
    check s!"status words of {repr q}" (encodeStatus (h.board.status q)) (h.words.status q)
    for r in places do
      check s!"cell words of {repr q} at {repr r}" (encodeCell (h.board.cell q r))
        (h.words.cell q r)

/-- The calls of a proposal of the entry of `p` into `pl` on the current board: the escort's view
and the findings, compared with the source board's view and findings. -/
def propose (h : Host) (p : Party) (pl : Place) : IO Findings := do
  let a := encodeAirport h.airport
  let w := h.words
  viewCase a (placeWord pl) (w.cell .escort pl) (w.status .escort) (w.disputed .escort pl)
    (encodeEscort (h.board.escort h.airport pl), 0)
  let f := decide h.airport h.board p pl
  proposalCase a (partyWord p) (placeWord pl) (w.cell p pl) (w.status p) (w.view a pl)
    (w.disputed p pl) (encodeFindings f, 0)
  return f

/-- A proposal whose findings the scenario intends. -/
def expect (h : Host) (p : Party) (pl : Place) (intended : Findings) : IO Unit := do
  let f ← propose h p pl
  check s!"intended findings of {repr p} at {repr pl}" intended f

/-- The calls of one fact through the reference host. -/
def fact (h : Host) (f : Fact) : IO Host := do
  same h
  let a := encodeAirport h.airport
  let x := encodeAct f.act
  let w := h.words
  match f with
  | .grant _ =>
    verdictCase a x.grant (w.status (partyOf x.grant.party)).located
      (w.status (partyOf x.grant.leader)).present.movement
      (w.cell (partyOf x.grant.leader) .movement) (verdictWord (h.board.judge h.airport f.act), 0)
  | .enter p pl => discard <| propose h p pl
  | _ => pure ()
  let v := w.verdict a x
  let clean := w.clean a x
  check "verdict word" (verdictWord (h.board.judge h.airport f.act)) v
  check "clean word" (bit (h.board.entered h.airport f.act)) clean
  let next := step h.airport h.board f
  for q in parties do
    for r in places do
      cellCase a (partyWord q) (placeWord r) (w.cell q r) ((w.status q).present.at r) x v clean
        (encodeCell (next.cell q r), 0)
    statusCase (partyWord q) (w.status q) x (encodeStatus (next.status q), 0)
  let h' : Host := ⟨h.airport, next, w.apply a x⟩
  same h'
  let sparse := w.applyTouched h.airport f
  for q in parties do
    check s!"status of {repr q} with the touched calls" (h'.words.status q) (sparse.status q)
    for r in places do
      check s!"cell of {repr q} at {repr r} with the touched calls" (h'.words.cell q r)
        (sparse.cell q r)
  return h'

/-- The facts of `events`, oldest first, through the reference host. -/
def run (h : Host) (events : List Fact) : IO Host := do
  let mut h := h
  for f in events do
    h ← fact h f
  return h

/-- The trip: the gate, the pushback, the crossing into the movement area under the tower's
instruction, the return to the ramp, and the tow to the gate.  The crossing has the instruction
finding before the instruction and no finding after it, and at the end the aircraft is at its
gate. -/
def trip : IO Unit := do
  let mut h := start field
  h ← run h gate
  expect h .aircraft .ramp (only .permission |> fun f =>
    { f with availability := true, readiness := true })
  h ← run h pushback
  expect h .aircraft .movement (only .instruction)
  h ← run h [.locate .aircraft, .grant (instruct .aircraft .ramp)]
  expect h .aircraft .movement ok
  h ← run h [.enter .aircraft .movement, .clear .aircraft .ramp]
  h ← run h taxiIn
  expect h .aircraft .movement (only .instruction)
  h ← run h towIn
  check "aircraft at its gate" true ((h.board.status .aircraft).present.has .parking)
  check "aircraft off the movement area" false
    ((h.board.status .aircraft).present.has .movement)

/-- The escort, the work party, and the inspection vehicle; the escort's clear and return without a
fresh report of accompaniment; a loss of accompaniment; measures without and with evidence that
radio is impractical; a lapse of the escort's training. -/
def crewsCase : IO Unit := do
  let mut h := start field
  h ← run h crews
  expect h .crew .movement ok
  expect h .inspection .movement ok
  let base := h
  h ← run h escortReturns
  expect h .crew .movement (only .control)
  h ← run h [.accompany .crew .movement]
  expect h .crew .movement ok
  h ← run base [.loseEscort .crew]
  expect h .crew .movement (only .control)
  h ← run h [.grant (basic .crew .movement .measures .administrator)]
  expect h .crew .movement (only .control)
  h ← run h [.grant (basic .crew .movement .impractical .airport)]
  expect h .crew .movement ok
  h ← run base [.trained .escort false]
  expect h .crew .movement (only .escortTraining)

/-- A following instruction behind another aircraft, the leader's dispute and its resolution, the
leader's departure, the withdrawal of the leader's instruction, and a new instruction to the
leader. -/
def followingCase : IO Unit := do
  let mut h := start field
  h ← run h followed
  expect h .aircraft .movement ok
  let base := h
  h ← run h [.dispute .traffic .movement .instruction]
  expect h .aircraft .movement (only .instruction)
  h ← run h [.resolve .traffic .movement .instruction]
  expect h .aircraft .movement ok
  h ← run base [.enter .traffic .ramp, .clear .traffic .movement]
  expect h .aircraft .movement (only .instruction)
  h ← run base [.revoke .traffic .movement .instruction]
  expect h .aircraft .movement (only .instruction)
  h ← run base [.locate .traffic, .grant (instruct .traffic .movement)]
  expect h .aircraft .movement (only .instruction)

/-- A conflicting instruction from the ramp tower withholds the movement authority until a
resolution; the presence stays, and every other cell and every status keeps its words.  An
unresolved entry stays unresolved under a conflicting instruction. -/
def disputeCase : IO Unit := do
  let mut h := start field
  h ← run h onMovement
  let before := h.words
  h ← run h [.grant { instruct .aircraft .ramp with source := .rampTower }]
  expect h .aircraft .movement (only .instruction)
  check "aircraft present" true ((h.board.status .aircraft).present.has .movement)
  for q in parties do
    check s!"status of {repr q} after the conflict" (before.status q) (h.words.status q)
    for r in places do
      unless q == .aircraft && r == .movement do
        check s!"cell of {repr q} at {repr r} after the conflict" (before.cell q r)
          (h.words.cell q r)
  h ← run h [.resolve .aircraft .movement .instruction]
  expect h .aircraft .movement ok
  let mut u := start field
  u ← run u (gate ++ pushback ++ [.enter .aircraft .movement, .locate .aircraft,
    .grant { instruct .aircraft .ramp with source := .rampTower }])
  check "unresolved word under the conflict" (1 : UInt64)
    (u.words.cell .aircraft .movement).unresolved
  check "presence word under the conflict" (1 : UInt64)
    ((u.words.status .aircraft).present.at .movement)

/-- An instruction at the gate that applies from the ramp, and one that applies from the gate,
with and without fresh scope evidence; a withdrawal. -/
def scopeCase : IO Unit := do
  let mut h := start field
  h ← run h (gate ++ [.locate .aircraft, .grant (instruct .aircraft .parking)] ++ pushback)
  expect h .aircraft .movement (only .instruction)
  h ← run h [.locate .aircraft, .grant (instruct .aircraft .ramp)]
  expect h .aircraft .movement ok
  h ← run h [.revoke .aircraft .movement .instruction]
  expect h .aircraft .movement (only .instruction)
  let mut g := start field
  g ← run g (gate ++ [.locate .aircraft, .grant (instruct .aircraft .ramp)] ++ pushback)
  expect g .aircraft .movement ok

/-- An entry without its evidence stays unresolved after a late instruction, and a following
instruction behind a ground vehicle rests on a basis outside the model. -/
def recordsCase : IO Unit := do
  let mut h := start field
  h ← run h (gate ++ pushback ++ [.enter .aircraft .movement, .locate .aircraft,
    .grant (instruct .aircraft .ramp)])
  check "unresolved word" (1 : UInt64) (h.words.cell .aircraft .movement).unresolved
  h ← run h [.clear .aircraft .movement]
  check "unresolved word after the clear" (0 : UInt64)
    (h.words.cell .aircraft .movement).unresolved
  let mut g := start field
  g ← run g (crews ++ [.compliance .escort true] ++ gate ++ pushback ++
    [.locate .aircraft, .grant (behind .escort true)])
  expect g .aircraft .movement { only .instruction with unknown := true }

/-- The escort's radio loss and its return, the escort's withdrawn instruction, the work party's
lapsed training, and the tug's evidence for the movement area and a safety area. -/
def evidenceCase : IO Unit := do
  let mut h := start field
  h ← run h crews
  let base := h
  h ← run h [.loseRadio .escort]
  expect h .crew .movement { only .control with escortAuthority := true }
  h ← run h [.radio .escort]
  expect h .crew .movement ok
  h ← run base [.revoke .escort .movement .instruction]
  expect h .crew .movement (only .escortAuthority)
  h ← run base [.trained .crew false]
  expect h .crew .movement (only .training)
  let mut t := start field
  t ← run t (local3 .tug .ramp .rampTower ++ [.enter .tug .ramp, .locate .tug,
    .grant (instruct .tug .ramp)])
  expect t .tug .movement
    ⟨false, false, false, false, false, true, true, true, false, false, false⟩
  t ← run t [.trained .tug true, .radio .tug, .grant (basic .tug .movement .necessity .airport)]
  expect t .tug .movement ok
  t ← run t [.loseRadio .tug]
  expect t .tug .movement (only .control)
  expect t .tug .safety
    ⟨false, false, false, false, false, true, false, true, false, false, false⟩
  t ← run t [.radio .tug, .grant (basic .tug .safety .necessity .airport)]
  expect t .tug .safety ok
  t ← run t [.enter .tug .safety, .clear .tug .ramp]
  check "tug in the safety area" true ((t.board.status .tug).present.has .safety)
  check "tug entry resolved" (0 : UInt64) (t.words.cell .tug .safety).unresolved

/-- A following instruction behind an aircraft not observed operating in accordance with its
instruction is refused, and a later observation does not make it valid. -/
def refusedCase : IO Unit := do
  let mut h := start field
  h ← run h (traffic.filter (· != .compliance .traffic true) ++ gate ++ pushback ++ [.locate .aircraft])
  check "verdict of the following instruction" Verdict.refused
    (h.board.judge field (Fact.grant (behind .traffic true)).act)
  h ← run h [.grant (behind .traffic true)]
  expect h .aircraft .movement (only .instruction)
  h ← run h [.compliance .traffic true]
  expect h .aircraft .movement (only .instruction)
  check "verdict after the observation" Verdict.valid
    (h.board.judge field (Fact.grant (behind .traffic true)).act)
  h ← run h [.compliance .traffic false]
  check "verdict after loss of evidence" Verdict.refused
    (h.board.judge field (Fact.grant (behind .traffic true)).act)
  h ← run h [.grant (behind .traffic true)]
  expect h .aircraft .movement (only .instruction)

/-- Verdicts and findings for an ambiguous leader, a light direction and an agreement as no
control, an airfield check without the vehicle's own radio, an instruction before the tower
determined the position, a ramp permission from the control tower, and a chained following
instruction. -/
def edgesCase : IO Unit := do
  let mut h := start field
  h ← run h (traffic ++ gate ++ pushback ++ [.locate .aircraft])
  check "verdict behind an ambiguous leader" Verdict.refused
    (h.board.judge field (Fact.grant (behind .traffic false)).act)
  h ← run h [.grant (behind .traffic false)]
  expect h .aircraft .movement (only .instruction)
  let mut c := start field
  c ← run c (crews ++ [.loseEscort .crew])
  let lost := c
  c ← run c [.locate .crew, .grant { instruct .crew .movement with medium := .light }]
  expect c .crew .movement (only .control)
  c ← run lost [.grant (basic .crew .movement .agreement .airport)]
  expect c .crew .movement (only .control)
  let mut i := start field
  i ← run i (inspect (instruct .inspection .outside) true)
  check "inspection vehicle without radio" false (i.board.status .inspection).radio
  expect i .inspection .movement ok
  let mut t := start field
  check "verdict before the position" Verdict.untrusted
    (t.board.judge field (Fact.grant (instruct .tug .ramp)).act)
  t ← run t ([.grant (instruct .tug .ramp)] ++ tugReady)
  expect t .tug .movement (only .instruction)
  let mut g := start field
  g ← run g gate
  check "verdict of a ramp permission from the control tower" Verdict.untrusted
    (g.board.judge field (Fact.grant (basic .aircraft .ramp .permission .tower)).act)
  g ← run g [.grant (basic .aircraft .ramp .permission .tower),
    .grant (basic .aircraft .ramp .available .rampTower),
    .grant (basic .aircraft .ramp .ready .operator)]
  expect g .aircraft .ramp (only .permission)
  let mut k := start field
  k ← run k chained
  check "verdict of a chained following instruction" Verdict.outside
    (k.board.judge field (Fact.grant (follows .tug .traffic)).act)
  k ← run k [.grant (follows .tug .traffic)]
  expect k .tug .movement { only .instruction with unknown := true }

/-- Airports without an operating tower, without part 139 coverage, and without airport
procedures, where the escort's own entry lacks the procedures as well, and an aircraft's entry
into a safety area. -/
def airportsCase : IO Unit := do
  let noTower : Airport := { field with tower := false }
  let mut h := start noTower
  h ← run h [.trained .crew true, .grant (basic .crew .movement .necessity .airport)]
  expect h .crew .movement (only .control)
  h ← run h [.grant (basic .crew .movement .signals .airport)]
  expect h .crew .movement ok
  h ← run h (gate ++ pushback)
  expect h .aircraft .movement (only .unknown)
  let mut e := start noTower
  e ← run e crews
  expect e .crew .movement (only .control)
  let mut u := start { field with covered := false }
  u ← run u (tugReady ++ [.grant (instruct .tug .ramp)])
  expect u .tug .movement (only .unknown)
  let mut n := start { field with procedures := false }
  n ← run n crews
  expect n .crew .movement { only .procedures with escortAuthority := true }
  let mut f := start field
  f ← run f (gate ++ pushback)
  expect f .aircraft .safety (only .unknown)

/-- Malformed words: the code of the first failing check, with the cell or status words as
received, the untrusted verdict, the empty view, or every finding. -/
def malformed : IO Unit := do
  let a := encodeAirport field
  let c := encodeCell default
  let s := encodeStatus default
  let x := encodeAct (Fact.enter .aircraft .ramp).act
  let g := encodeGrant (instruct .aircraft .ramp)
  let badAirports : List AirportWords := [{ a with covered := 2 }, { a with gate := 5 },
    { a with lasting := { a.lasting with escort := top } },
    { a with checks := { a.checks with crew := 2 } }]
  for b in badAirports do
    cellCase b 0 2 c 0 x 0 0 (c, 1)
    verdictCase b g 1 0 c (0, 1)
    viewCase b 2 c s 0 (⟨0, 0, 0, 0⟩, 1)
    proposalCase b 0 2 c s ⟨0, 0, 0, 0⟩ 0 (everyFinding, 1)
  for (p, pl) in [((6 : UInt64), (2 : UInt64)), (0, 5), (top, 0), (0, top)] do
    cellCase a p pl c 0 x 0 0 (c, 2)
    proposalCase a p pl c s ⟨0, 0, 0, 0⟩ 0 (everyFinding, 2)
  let badCells : List CellWords := [{ c with unresolved := 2 },
    { c with on := { c.on with positive := 7 } }, { c with terms := { c.terms with leader := 6 } },
    { c with terms := { c.terms with scope := 5 } }, { c with foreign := top }]
  for b in badCells do
    cellCase a 0 2 b 0 x 0 0 (b, 3)
    verdictCase a g 1 0 b (0, 3)
    viewCase a 2 b s 0 (⟨0, 0, 0, 0⟩, 3)
    proposalCase a 0 2 b s ⟨0, 0, 0, 0⟩ 0 (everyFinding, 3)
  let badStatuses : List StatusWords := [{ s with radio := 2 },
    { s with present := { s.present with safety := 9 } }]
  for b in badStatuses do
    statusCase 0 b x (b, 4)
    viewCase a 2 c b 0 (⟨0, 0, 0, 0⟩, 4)
    proposalCase a 0 2 c b ⟨0, 0, 0, 0⟩ 0 (everyFinding, 4)
  let badFacts : List ActWords := [{ x with kind := 13 }, { x with kind := top },
    { x with item := 3 }, { x with current := 1 }, { x with grant := g },
    { encodeAct (Fact.grant (instruct .aircraft .ramp)).act with party := 1 },
    { encodeAct (Fact.radio .tug).act with place := 2 },
    { encodeAct (Fact.trained .tug true).act with current := 2 },
    { encodeAct (Fact.compliance .traffic true).act with current := top },
    { encodeAct (Fact.grant (instruct .aircraft .ramp)).act with
      grant := { g with medium := 3 } }]
  for b in badFacts do
    cellCase a 0 2 c 0 b 0 0 (c, 5)
    statusCase 0 s b (s, 5)
  for v in [(4 : UInt64), top] do
    cellCase a 0 2 c 0 x v 0 (c, 9)
  for (here, clean) in [((2 : UInt64), (0 : UInt64)), (0, 2), (top, top)] do
    cellCase a 0 2 c here x 0 clean (c, 8)
  let badGrants : List GrantWords := [{ g with party := 6 }, { g with item := 11 },
    { g with source := 5 }, { g with medium := 3 }, { g with follows := 2 },
    { g with scope := 5 }]
  for b in badGrants do
    verdictCase a b 1 0 c (0, 6)
  verdictCase a g 2 0 c (0, 8)
  verdictCase a g 0 2 c (0, 8)
  viewCase a 2 c s 2 (⟨0, 0, 0, 0⟩, 8)
  proposalCase a 0 2 c s ⟨2, 0, 0, 0⟩ 0 (everyFinding, 7)
  proposalCase a 0 2 c s ⟨0, 0, 0, 0⟩ top (everyFinding, 8)
  for pl in [(5 : UInt64), top] do
    viewCase a pl c s 0 (⟨0, 0, 0, 0⟩, 2)
  for p in [(6 : UInt64), top] do
    statusCase p s x (s, 2)
  let badA := { a with tower := 3 }
  let badC := { c with complies := 2 }
  let badS := { s with trained := 2 }
  let badX := { x with kind := 13 }
  cellCase badA 6 2 badC 2 badX 4 2 (badC, 1)
  cellCase a 6 2 badC 2 badX 4 2 (badC, 2)
  cellCase a 0 2 badC 2 badX 4 2 (badC, 3)
  cellCase a 0 2 c 2 badX 4 2 (c, 5)
  cellCase a 0 2 c 2 x 4 2 (c, 9)
  verdictCase badA { g with item := 11 } 2 2 badC (0, 1)
  verdictCase a { g with item := 11 } 2 2 badC (0, 6)
  verdictCase a g 2 2 badC (0, 8)
  viewCase badA 5 badC badS 2 (⟨0, 0, 0, 0⟩, 1)
  viewCase a 5 badC badS 2 (⟨0, 0, 0, 0⟩, 2)
  viewCase a 2 badC badS 2 (⟨0, 0, 0, 0⟩, 3)
  viewCase a 2 c badS 2 (⟨0, 0, 0, 0⟩, 4)
  proposalCase badA 6 5 badC badS ⟨2, 0, 0, 0⟩ 2 (everyFinding, 1)
  proposalCase a 0 5 badC badS ⟨2, 0, 0, 0⟩ 2 (everyFinding, 2)
  proposalCase a 0 2 badC badS ⟨2, 0, 0, 0⟩ 2 (everyFinding, 3)
  proposalCase a 0 2 c badS ⟨2, 0, 0, 0⟩ 2 (everyFinding, 4)
  proposalCase a 0 2 c s ⟨2, 0, 0, 0⟩ 2 (everyFinding, 7)
  statusCase 6 badS badX (badS, 2)
  statusCase 0 badS badX (badS, 4)

def cases : IO Unit := do
  trip
  crewsCase
  followingCase
  disputeCase
  scopeCase
  recordsCase
  evidenceCase
  refusedCase
  edgesCase
  airportsCase
  malformed

end TestSupport.ATC.Apron
