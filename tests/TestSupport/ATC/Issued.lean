module

public import Demos.ATC.IssuedHost
public import Demos.ATC.IssuedStop
public import Demos.ATC.IssuedCases

@[expose] public section

/-! Cases of the issued-movement export.  A reference host keeps the event history, the slot
words, and the joint stream of the shared authority.  Each expected word comes from the Lean
functions, and each is checked against `Demos.ATC.Issued.Open` and
`Demos.ATC.Issued.Occupied`, decided on the history through its list splits, and against the
answer that the scenario intends.  Raw sweeps cover every state word up to 255, words above
it, tags above 10, slots of other runways and airports, and accumulators above 2. -/

namespace TestSupport.ATC.Issued

open Demos.ATC
open Demos.ATC.Issued

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def observeLine (state tag : UInt64) (out : UInt64 × UInt64) : String :=
  s!"atcIssued|observe|list:i64,i64|{args [state, tag]}|{out.1} {out.2}|0|0"

def unresolvedLine (state result : UInt64) : String :=
  s!"atcIssued|unresolved|i64|{args [state]}|{result}|0|0"

def stripLine (acc airport runway slotAirport slotRunway state result : UInt64) : String :=
  s!"atcIssued|strip|i64|{args [acc, airport, runway, slotAirport, slotRunway, state]}|{result}|0|0"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def indicator (p : Prop) [Decidable p] : UInt64 := if p then 1 else 0

/-- The reference host: slot words, the event history, and the joint stream. -/
structure Host where
  slots : Slots
  history : List (Event UInt64)
  stream : List (Input Nat UInt64)

def Host.empty : Host := ⟨[], [], []⟩

/-- An addressed observation.  A tag of at most 10 must give code 0 and the specification's
duty; any other tag must return the state word with code 1. -/
def Host.observe (h : Host) (b : Binding) (tag : UInt64) : IO Host := do
  let state := Slots.state h.slots b
  let out := Issued.observe state tag
  IO.println (observeLine state tag out)
  if tag ≤ 10 then
    let history := h.history ++ [⟨b.visit, factOf tag⟩]
    require (out.2 == 0) s!"key {b.key} tag {tag}: code {out.2}"
    require (unresolved out.1 == indicator (Open history b.visit))
      s!"key {b.key} tag {tag}: state {out.1} disagrees with the duty"
    return ⟨Slots.apply h.slots b out, history, h.stream ++ [.evidence ⟨b.visit, factOf tag⟩]⟩
  else
    require (out == (state, 1)) s!"key {b.key} tag {tag}: expected ({state}, 1), got {repr out}"
    return h

/-- The indicator of one visit, which must be the specification's duty and the intended one. -/
def Host.query (h : Host) (b : Binding) (intended : UInt64) : IO Unit := do
  let state := Slots.state h.slots b
  let result := unresolved state
  IO.println (unresolvedLine state result)
  require (result == indicator (Open h.history b.visit))
    s!"key {b.key}: indicator {result} disagrees with the duty"
  require (result == intended) s!"key {b.key}: indicator {result}, intended {intended}"

/-- The strip test over every slot, which must be the specification's `Occupied`. -/
def Host.verdict (h : Host) (airport runway : UInt64) : IO UInt64 := do
  let mut acc : UInt64 := 0
  for s in h.slots do
    let next := strip acc airport runway s.binding.airport s.binding.strip s.state
    IO.println (stripLine acc airport runway s.binding.airport s.binding.strip s.state next)
    acc := next
  require (acc == indicator (Occupied h.history (runwayOf airport runway)))
    s!"runway {airport}/{runway}: verdict {acc} disagrees with the strip"
  return acc

def Host.check (h : Host) (airport runway intended : UInt64) : IO Unit := do
  let verdict ← h.verdict airport runway
  require (verdict == intended) s!"runway {airport}/{runway}: verdict {verdict}, intended {intended}"

/-- A request to the shared authority of the fixture, with the words of its grant's strip.
The reply `guarded` of the authority's answer and the strip test must be the joint answer of
`Demos.ATC.Issued.answer` and the intended reply. -/
def Host.request (h : Host) (q : Authority.Request Nat) (airport runway : UInt64)
    (intended : Reply) : IO Host := do
  let c := Cases.setup
  let joint := execute c h.stream
  let authority := Authority.answer c joint.book q
  let reply ← match q.change c with
    | .grant r _ => do
      require (r == runwayOf airport runway) s!"request words {airport}/{runway} name another strip"
      let verdict ← h.verdict airport runway
      pure (guarded authority verdict)
    | _ => pure (guarded authority 0)
  require (reply == answer c joint q)
    s!"request on {airport}/{runway}: guarded {repr reply}, joint {repr (answer c joint q)}"
  require (reply == intended) s!"request on {airport}/{runway}: reply {repr reply}"
  return { h with stream := h.stream ++ [.request q] }

/-! Bindings: key, airport, strip, point, aircraft, issuer.  Local 1 and Local 2 are issuers 1
and 2. -/

def visit1 : Binding := ⟨1, 1, 1, 1, 10, 1⟩
def visit2 : Binding := ⟨2, 1, 1, 2, 20, 2⟩
def visit3 : Binding := ⟨3, 1, 2, 1, 20, 1⟩
/-- A later visit by the same aircraft to the same point. -/
def visit4 : Binding := ⟨4, 1, 1, 1, 10, 1⟩
/-- Strip word 1 at airport 2. -/
def visit5 : Binding := ⟨5, 2, 1, 1, 30, 1⟩
def visitTop : Binding := ⟨top, top, top, top, top, top⟩

def proposed : UInt64 := 0
def withheld : UInt64 := 1
def withdrawn : UInt64 := 2
def issued : UInt64 := 3
def entered : UInt64 := 4
def clear : UInt64 := 5
def completionReport : UInt64 := 6
def cancel : UInt64 := 7
def acknowledge : UInt64 := 8
def stopShort : UInt64 := 9
def stopReport : UInt64 := 10

def observeAll (h : Host) (xs : List (Binding × UInt64)) : IO Host :=
  xs.foldlM (fun h x => h.observe x.1 x.2) h

def scenarios : IO Unit := do
  -- A rejected crossing without and with an issue.
  let h ← observeAll .empty [(visit1, proposed), (visit1, withheld), (visit1, withdrawn)]
  h.query visit1 0
  h.check 1 1 0
  let h ← h.observe visit1 issued
  h.query visit1 1
  h.check 1 1 1
  -- A regular report, and a report before the clear.
  let h ← observeAll .empty [(visit1, issued), (visit1, clear)]
  h.check 1 1 1
  let h ← h.observe visit1 completionReport
  h.check 1 1 0
  let h ← observeAll .empty [(visit1, issued), (visit1, completionReport), (visit1, clear)]
  h.check 1 1 1
  -- Cancellation, with and without the acknowledgment, and with the wrong report.
  let h ← observeAll .empty
    [(visit1, issued), (visit1, cancel), (visit1, acknowledge), (visit1, stopShort),
      (visit1, stopReport)]
  h.check 1 1 0
  let h ← observeAll .empty
    [(visit1, issued), (visit1, cancel), (visit1, stopShort), (visit1, stopReport)]
  h.check 1 1 1
  let h ← observeAll .empty
    [(visit1, issued), (visit1, cancel), (visit1, acknowledge), (visit1, stopShort),
      (visit1, completionReport)]
  h.check 1 1 1
  -- An entry during cancellation.
  let h ← observeAll .empty
    [(visit1, issued), (visit1, cancel), (visit1, acknowledge), (visit1, entered),
      (visit1, stopShort), (visit1, stopReport)]
  h.check 1 1 1
  let h ← observeAll h [(visit1, clear), (visit1, completionReport)]
  h.check 1 1 0
  -- An entry without an instruction.
  let h ← Host.empty.observe visit1 entered
  h.query visit1 1
  h.check 1 1 1
  -- Two overlapping instructions by Local 1 and Local 2.
  let h ← observeAll .empty [(visit1, issued), (visit2, issued)]
  h.check 1 1 1
  let h ← observeAll h [(visit1, clear), (visit1, completionReport)]
  h.query visit1 0
  h.query visit2 1
  h.check 1 1 1
  let h ← observeAll h [(visit2, cancel), (visit2, acknowledge), (visit2, stopShort),
    (visit2, stopReport)]
  h.check 1 1 0
  -- Stale evidence of an earlier visit, and a new issue of a resolved visit.
  let h ← observeAll .empty
    [(visit1, issued), (visit1, clear), (visit1, completionReport), (visit4, issued),
      (visit1, clear), (visit1, completionReport)]
  h.query visit4 1
  h.query visit1 0
  h.check 1 1 1
  let h ← observeAll .empty
    [(visit1, issued), (visit1, clear), (visit1, completionReport), (visit1, issued),
      (visit1, completionReport)]
  h.check 1 1 1
  -- Other strips and other airports.
  let h ← Host.empty.observe visit3 issued
  h.check 1 1 0
  h.check 1 2 1
  let h ← Host.empty.observe visit5 issued
  h.check 1 1 0
  h.check 2 1 1
  -- Words at the top of the range.
  let h ← Host.empty.observe visitTop issued
  h.check top top 1
  h.check top 1 0
  let h ← observeAll h [(visitTop, clear), (visitTop, completionReport)]
  h.check top top 0
  -- An immediate repeat changes nothing; a later repeated issue opens the duty again.
  let h ← observeAll .empty [(visit1, issued), (visit1, issued), (visit1, clear), (visit1, clear),
    (visit1, completionReport), (visit1, completionReport)]
  h.check 1 1 0
  let h ← h.observe visit1 issued
  h.check 1 1 1
  -- Tags above 10 change nothing.
  let h ← observeAll .empty [(visit1, issued), (visit1, 11), (visit2, 11), (visit2, top)]
  h.check 1 1 1
  h.query visit2 0

/-- The joint stream with the fixture's authority.  A proposal before approval is refused on a
free strip and, with the authority's reason, on a held strip.  An endorsable crossing by Local 1 waits for Local 2's movement on the same strip.
The issue of the endorsed crossing, recorded after the decision, holds the strip: the
authority's own owner answers first, and after the authority's completion report releases its
owner, the open visit still refuses a reservation until the evidence resolves it. -/
def joint : IO Unit := do
  let approve : Authority.Request Nat := ⟨0, .observe (.verbalCross Cases.plan1)⟩
  let pass : Authority.Request Nat := ⟨0, .observe (.passed Cases.lead1 Cases.crossing1.point)⟩
  let cleared : Authority.Request Nat := ⟨0, .observe (.clear Cases.crossing1)⟩
  let report : Authority.Request Nat := ⟨0, .propose .reportComplete⟩
  let mut h := Host.empty
  h ← h.request Cases.propose 1 1 (.refused .missingApproval)
  h ← h.observe visit2 issued
  h ← h.request Cases.propose 1 1 (.refused .missingApproval)
  h ← h.request approve 1 1 .ok
  h ← h.request pass 1 1 .ok
  h ← h.request Cases.propose 1 1 .outstanding
  h ← observeAll h [(visit2, clear), (visit2, completionReport)]
  h ← h.request Cases.propose 1 1 .ok
  h ← h.observe visit1 issued
  h ← h.request Cases.reserve 1 1 .conflict
  h ← h.request cleared 1 1 .ok
  h ← h.request report 1 1 .ok
  h ← h.request Cases.reserve 1 1 .outstanding
  h ← observeAll h [(visit1, clear), (visit1, completionReport)]
  h ← h.request Cases.reserve 1 1 .ok
  h ← h.observe visit3 issued
  discard <| h.request Cases.reserve2 1 2 .outstanding

/-! Raw words. -/

/-- Validity written from the bits: at most 255, and entered needs opened, completed needs
clear, acknowledged needs cancelled, stopped needs acknowledged, reported needs stopped. -/
def wellFormed (w : UInt64) : Bool :=
  let n := w.toNat
  let bit (i : Nat) := n.testBit i
  n < 256 && (!bit 1 || bit 0) && (!bit 3 || bit 2) && (!bit 5 || bit 4) && (!bit 6 || bit 5) &&
    (!bit 7 || bit 6)

def sample : Visit UInt64 := visit1.visit

/-- A history that reaches the word, checked by packing its flags. -/
def historyOf? (w : UInt64) : IO (List (Event UInt64)) := do
  let h := (witness (unpack w)).map (Event.mk sample)
  require (pack (replay sample h) == w) s!"state {w}: the witness history does not reach it"
  return h

def tags : List UInt64 := (List.range 13).map Nat.toUInt64 ++ [255, top]

/-- The flags that the meanings of `Demos.ATC.Issued.Represents` give to a history. -/
def meaning (v : Visit UInt64) (h : List (Event UInt64)) : Flags :=
  let rest := since v h
  ⟨decide (∃ x ∈ h, Opening v x), decide (Event.mk v .entered ∈ h),
    decide (Event.mk v .clear ∈ rest), decide (Cleared v rest),
    decide (Event.mk v .cancel ∈ rest),
    decide (List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩] rest),
    decide (List.Sublist [⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩] rest),
    decide (StoppedShort v rest)⟩

def invalidWords : List UInt64 := [256, 257, 4095, 2 ^ 32, 2 ^ 63, top]

def sweepObserve : IO Unit := do
  for n in List.range 256 do
    let w := n.toUInt64
    for tag in tags do
      let out := Issued.observe w tag
      IO.println (observeLine w tag out)
      if wellFormed w then
        if tag ≤ 10 then
          let h ← historyOf? w
          let after := h ++ [⟨sample, factOf tag⟩]
          require (out.2 == 0 && unresolved out.1 == indicator (Open after sample))
            s!"state {w} tag {tag}: {repr out}"
          require (unpack out.1 == meaning sample after && out.1 == pack (meaning sample after))
            s!"state {w} tag {tag}: flags {repr (unpack out.1)} differ from their meanings"
        else
          require (out == (w, 1)) s!"state {w} tag {tag}: {repr out}"
      else
        require (out == (w, 2)) s!"state {w} tag {tag}: {repr out}"
  for w in invalidWords do
    for tag in [0, 3, 10, 11, top] do
      let out := Issued.observe w tag
      IO.println (observeLine w tag out)
      require (out == (w, 2)) s!"state {w} tag {tag}: {repr out}"

def sweepUnresolved : IO Unit := do
  for n in List.range 256 do
    let w := n.toUInt64
    let result := unresolved w
    IO.println (unresolvedLine w result)
    if wellFormed w then
      let h ← historyOf? w
      require (result == indicator (Open h sample)) s!"state {w}: indicator {result}"
    else
      require (result == 2) s!"state {w}: indicator {result}"
  for w in invalidWords do
    let result := unresolved w
    IO.println (unresolvedLine w result)
    require (result == 2) s!"state {w}: indicator {result}"

def sweepStrip : IO Unit := do
  let slotsAt : List (UInt64 × UInt64) := [(1, 1), (1, 2), (2, 1), (top, top)]
  for n in List.range 256 ++ [256, 4095, top.toNat] do
    let w := n.toUInt64
    for (sa, sr) in slotsAt do
      for acc in [0, 1, 2, 3, top] do
        let result := strip acc 1 1 sa sr w
        IO.println (stripLine acc 1 1 sa sr w result)
        let code : UInt64 ←
          if wellFormed w then do
            let h ← historyOf? w
            pure (if sa == 1 && sr == 1 && decide (Open h sample) then 1 else 0)
          else pure 2
        require (result == max acc code) s!"acc {acc} slot {sa}/{sr} state {w}: {result}"

def stops : IO Unit := do
  for (k, a, b, tag, owner, ac, op, expected) in
      [(1, 1, 0, 1, 1, 0, 0, 1), (1, 1, 1, 1, 1, 0, 0, 0),
       (1, 0, 0, 1, 1, 0, 0, 0), (1, 1, 0, 1, 2, 0, 0, 0),
       (1, 1, 0, 2, 1, 0, 0, 0), (1, 1, 0, 1, 1, top, 0, 0),
       (1, 1, 0, 1, 1, 0, top, 0), (top, 1, 0, 1, top, 0, 0, 1),
       (1, 2, 0, 1, 1, 0, 0, 0), (1, 1, 2, 1, 1, 0, 0, 0)] do
    let result := closeStop k a b tag owner ac op
    require (result == expected) s!"stop report for {k} with owner {owner}"
    IO.println s!"atcIssued|closeStop|i64|{args [k, a, b, tag, owner, ac, op]}|{result}|0|0"

/-- Tables with an invalid state word on another strip or airport: the strip test returns 2
for every runway. -/
def sweepTables : IO Unit := do
  let resolved := pack (meaning sample [⟨sample, .issued⟩, ⟨sample, .clear⟩,
    ⟨sample, .completionReport⟩])
  let held := pack (meaning sample [⟨sample, .issued⟩])
  let tables : List Slots :=
    [[⟨visit1, resolved⟩, ⟨visit3, 2⟩], [⟨visit5, 256⟩, ⟨visit1, held⟩],
      [⟨visit3, held⟩, ⟨visit5, held⟩, ⟨visit1, resolved⟩], [⟨visitTop, top⟩],
      [⟨visit3, held⟩, ⟨visit5, held⟩], []]
  for t in tables do
    for (airport, runway) in [((1 : UInt64), (1 : UInt64)), (1, 2), (2, 1), (top, top)] do
      let mut acc : UInt64 := 0
      for s in t do
        let next := strip acc airport runway s.binding.airport s.binding.strip s.state
        IO.println (stripLine acc airport runway s.binding.airport s.binding.strip s.state next)
        acc := next
      let expected : UInt64 :=
        if t.any (fun s => !wellFormed s.state) then 2
        else if t.any (fun s => s.binding.airport == airport && s.binding.strip == runway &&
          s.state == held) then 1
        else 0
      require (acc == expected) s!"table {repr t} on {airport}/{runway}: {acc}, expected {expected}"

/-- An invalid stored word stops every strip test with 2, and `observe` on it returns code 2.
The host rebuilds the whole table from the logs, passing each visit's logged observations to
`observe` from word 0, and then passes the observation that met the invalid word. -/
def rebuild : IO Unit := do
  let h ← observeAll .empty [(visit1, issued), (visit3, issued), (visit3, clear),
    (visit1, clear), (visit1, completionReport)]
  let corrupt : Slots := h.slots.map fun s => if s.binding = visit1 then ⟨visit1, 256⟩ else s
  for (airport, runway) in [((1 : UInt64), (1 : UInt64)), (1, 2)] do
    let mut acc : UInt64 := 0
    for s in corrupt do
      let next := strip acc airport runway s.binding.airport s.binding.strip s.state
      IO.println (stripLine acc airport runway s.binding.airport s.binding.strip s.state next)
      acc := next
    require (acc == 2) s!"corrupt table on {airport}/{runway}: {acc}"
  let met := Issued.observe 256 entered
  IO.println (observeLine 256 entered met)
  require (met == (256, 2)) s!"observe on the invalid word: {repr met}"
  for s in corrupt do
    IO.println (unresolvedLine s.state (unresolved s.state))
  let mut rebuilt : Host := Host.empty
  for s in corrupt.reverse do
    let log := (h.history.filter fun e => e.visit = s.binding.visit).map fun e => tagOf e.fact
    rebuilt ← observeAll rebuilt (log.map fun tag => (s.binding, tag))
  require (rebuilt.slots == h.slots) "the rebuilt table differs from the table before the fault"
  let fixed ← { h with slots := rebuilt.slots }.observe visit1 entered
  fixed.check 1 1 1
  fixed.check 1 2 1

def cases : IO Unit := do
  stops
  scenarios
  joint
  sweepObserve
  sweepUnresolved
  sweepStrip
  sweepTables
  rebuild

end TestSupport.ATC.Issued
