module

public import Demos.ATC.TowerHost

@[expose] public section

/-! Cases of the tower export.  A reference host keeps the event history, the mode and recovered
words, and a list of the slots that it stored, draws every call's identity word from one counter,
and makes the calls of `Demos.ATC.Tower.Host.apply`: `survey` over the stored slots from zeros
and `reply` for a proposed grant, `account` from 1 over the stored slots and the listed ones that
it has not stored for a reconciliation, `period` for every command, and `slot` for every stored
slot that the command touches.  Each expected reply comes from the Lean word functions.  The host
checks every reply against the specification's predicates decided on the history: the status,
the exclusion test, the ledger's test, and the grant of a proposed grant; the reconciliation's
test; and the new mode and recovered words.  After every command it checks the mode and
recovered words against `ServiceOn`, `Lost`, and `Recovered`, and every stored slot and every
probed slot against the checker's run and against `Obligated`, `Occupying`, `Seen`, `Located`,
`Responsible`, `Uncertain`, `Conflicted`, `Controls` for four positions, `Relevant`, and
`ActiveGrant`.  Each scenario also states its intended answers.  Raw sweeps cover invalid flag,
mode, accumulator, transfer, and listed words, tags outside the range, and words at the top of
the range, against the checker's steps on the decoded words. -/

namespace TestSupport.ATC.Tower

open Demos.ATC Demos.ATC.Tower
open Demos.ATC.Issued (Binding Visit Fact)

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def line (name : String) (ws res : List UInt64) : String :=
  let types := ",".intercalate (List.replicate res.length "i64")
  s!"atcTower|{name}|list:{types}|{args ws}|{" ".intercalate (res.map toString)}|0|0"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def lookup {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) : Option β :=
  (l.find? (·.1 = k)).map (·.2)

def store {α β : Type} [DecidableEq α] (l : List (α × β)) (k : α) (v : β) : List (α × β) :=
  if l.any (·.1 = k) then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]

def flagOf (p : Prop) [Decidable p] : UInt64 := if p then 1 else 0

/-- Every word but the controller, the fourteenth, is at most 1: the validity of a slot, read
from the word list. -/
def flagsOk (w : SlotWords) : Bool := (w.list.eraseIdx 13).all (· ≤ 1)

/-- The status that the specification gives a history, when exactly one holds. -/
def specStatus (h : List (Event UInt64)) : Option Status :=
  match [Status.recovered, .pending, .unknown, .closed, .lost].filter
      (fun st => decide (Holds h st)) with
  | [st] => some st
  | _ => none

/-- The next identity word of the counter. -/
def fresh (ids : IO.Ref UInt64) : IO UInt64 := ids.modifyGet fun n => (n, n + 1)

/-! Calls.  Each prints its line and checks the echoed identity word. -/

def callSlot (id on issuer : UInt64) (w : SlotWords) (tag p x : UInt64) : IO SlotReply := do
  let r := slot id on issuer w tag p x
  IO.println (line "slot" ([id, on, issuer] ++ w.list ++ [tag, p, x]) r.list)
  require (r.id == id) s!"slot: identity {r.id}, sent {id}"
  return r

def callPeriod (id mode recovered tag : UInt64) (w : SlotWords) (issuer p x ok : UInt64) :
    IO PeriodReply := do
  let r := period id mode recovered tag w issuer p x ok
  IO.println (line "period" ([id, mode, recovered, tag] ++ w.list ++ [issuer, p, x, ok]) r.list)
  require (r.id == id) s!"period: identity {r.id}, sent {id}"
  return r

def callAccount (id acc : UInt64) (w : SlotWords) (listed : UInt64) : IO UInt64 := do
  let r := account id acc w listed
  IO.println (line "account" ([id, acc] ++ w.list ++ [listed]) [r.1, r.2])
  require (r.1 == id) s!"account: identity {r.1}, sent {id}"
  return r.2

def callSurvey (id d o g : UInt64) (w : SlotWords) (airport strip airport' strip' : UInt64) :
    IO SurveyReply := do
  let r := survey id d o g w airport strip airport' strip'
  IO.println (line "survey" ([id, d, o, g] ++ w.list ++ [airport, strip, airport', strip'])
    r.list)
  require (r.id == id) s!"survey: identity {r.id}, sent {id}"
  return r

def callReply (id mode recovered d o g : UInt64) : IO ReplyWords := do
  let r := reply id mode recovered d o g
  IO.println (line "reply" [id, mode, recovered, d, o, g] r.list)
  require (r.id == id) s!"reply: identity {r.id}, sent {id}"
  return r

/-! The reference host. -/

structure TestHost where
  ids : IO.Ref UInt64
  history : List (Event UInt64)
  mode : UInt64
  recovered : UInt64
  slots : List (Binding × SlotWords)

def TestHost.new (ids : IO.Ref UInt64) : TestHost := ⟨ids, [], 0, 0, []⟩

def TestHost.fresh (h : TestHost) : IO UInt64 := Tower.fresh h.ids

def TestHost.slot (h : TestHost) (b : Binding) : SlotWords := (lookup h.slots b).getD zeroSlot

def TestHost.keys (h : TestHost) : List Binding := h.slots.map (·.1)

/-- The mode and recovered words agree with the checker's run and with `ServiceOn`, `Lost`, and
`Recovered`.  Every stored slot and every slot of `probe` is valid, decodes to the checker's
slot, and agrees with the specification's predicates; a probed slot that is not stored has zero
words. -/
def TestHost.check (h : TestHost) (probe : List Binding) : IO Unit := do
  let g := h.history
  let b := run g
  require (h.mode == modeWord b.mode && h.recovered == bit b.recovered)
    s!"mode {h.mode} and recovered {h.recovered} disagree with the checker"
  require ((h.mode == 2) == decide (ServiceOn g) && (h.mode == 1) == decide (Lost g) &&
      (h.recovered == 1) == decide (Recovered g))
    s!"mode {h.mode} and recovered {h.recovered} disagree with the specification"
  for k in h.keys ++ probe do
    let w := h.slot k
    let v := k.visit
    unless h.keys.contains k do
      require (w == zeroSlot) s!"binding {k.key}: unstored words {w.list}"
    require (flagsOk w && ofB (decode w) == b.slots v)
      s!"binding {k.key}: words {w.list} disagree with the checker"
    let s := decode w
    require (s.duty.unresolved == decide (Obligated g v) &&
        flag w.occupying == decide (Occupying g v) && flag w.seen == decide (Seen g v) &&
        flag w.located == decide (Located g v) && flag w.responsible == decide (Responsible g v) &&
        flag w.uncertain == decide (Uncertain g v) && conflictedB s == decide (Conflicted g v) &&
        relevantB s == decide (Relevant g v) && flag w.granted == decide (ActiveGrant g v) &&
        [k.issuer, 1, 2, 3].all fun p =>
          controlsB s k.issuer p == decide (Controls g v (position p)))
      s!"binding {k.key}: words {w.list} disagree with the specification"

/-- The calls of one command.  A proposed grant returns its reply, which must be the
specification's status, exclusion test, ledger test, and grant before the request. -/
def TestHost.command (h : TestHost) (c : Command) (probe : List Binding := []) :
    IO (TestHost × Option ReplyWords) := do
  let g := h.history
  let after := g ++ [c.event]
  let answer ← match c with
    | .request r => do
      let mut acc : UInt64 × UInt64 × UInt64 := (0, 0, 0)
      for (k, w) in h.slots do
        let x ← callSurvey (← h.fresh) acc.1 acc.2.1 acc.2.2 w k.airport k.strip r.airport
          r.strip
        require (x.code == 0) s!"survey {k.key} for {r.key}: {x.list}"
        acc := (x.disputed, x.occupied, x.held)
      let y ← callReply (← h.fresh) h.mode h.recovered acc.1 acc.2.1 acc.2.2
      require (y.code == 0 && some y.status == (specStatus g).map Status.code &&
          y.free == flagOf (¬ Occupied g r.visit.runway) &&
          y.unheld == flagOf (¬ Held g r.visit.runway) && y.granted == flagOf (Grant g r.visit))
        s!"request {r.key}: {y.list} disagrees with the specification"
      pure (some y)
    | _ => pure none
  let ok ← match c with
    | .reconcile m => do
      let mut acc : UInt64 := 1
      for k in h.keys ++ (m.filter fun b => !h.keys.contains b).eraseDups do
        acc ← callAccount (← h.fresh) acc (h.slot k) (bit (m.contains k))
      let vs := m.map Binding.visit
      require (acc == flagOf (((probe ++ m).all fun k =>
          !decide (Relevant g k.visit) || vs.contains k.visit) ∧
          m.all fun b => decide (Ready g b.visit)))
        s!"reconcile {m.map (·.key)}: account {acc} disagrees with the specification"
      pure acc
    | _ => pure 0
  let named := match c.target? with
    | some b => h.slot b
    | none => zeroSlot
  let p ← callPeriod (← h.fresh) h.mode h.recovered c.tag named c.issuer c.pos c.xPeriod ok
  require (p.code == 0 && (p.mode == 2) == decide (ServiceOn after) &&
      (p.mode == 1) == decide (Lost after) && (p.recovered == 1) == decide (Recovered after))
    s!"period for tag {c.tag}: {p.list} disagrees with the specification"
  let keys := h.keys ++ (c.newKeys.filter fun b => !h.keys.contains b).eraseDups
  let mut slots := h.slots
  for b in keys do
    if decide (c.Touches b) then
      let s ← callSlot (← h.fresh) (bit (h.mode == 2)) b.issuer (h.slot b) c.tag c.pos (c.x b)
      require (s.code == 0) s!"slot {b.key} for tag {c.tag}: {s.list}"
      slots := store slots b s.words
    else if !h.keys.contains b then
      slots := store slots b zeroSlot
  let next : TestHost :=
    { h with history := after, mode := p.mode, recovered := p.recovered, slots := slots }
  next.check probe
  return (next, answer)

def TestHost.commands (h : TestHost) (cs : List Command) (probe : List Binding := []) :
    IO TestHost :=
  cs.foldlM (fun h c => return (← h.command c probe).1) h

/-- A proposed grant, whose reply must also be the intended status, exclusion test, ledger
test, and grant. -/
def TestHost.ask (h : TestHost) (r : Binding) (st : Status) (free unheld grant : Bool)
    (probe : List Binding := []) : IO TestHost := do
  let (next, y) ← h.command (.request r) probe
  match y with
  | some y =>
    require (y.list == [y.id, 0, st.code, bit free, bit unheld, bit grant])
      s!"request {r.key}: {y.list}, intended {repr st} {free} {unheld} {grant}"
  | none => throw (IO.userError s!"request {r.key}: no reply")
  return next

/-- The intended recovered word after the latest command. -/
def TestHost.expect (h : TestHost) (recovered : Bool) : IO TestHost := do
  require (h.recovered == bit recovered) s!"recovered {h.recovered}, intended {recovered}"
  return h

/-! A part-time tower.  Ground control, position 1, issues crossings of runway 4L at point 8;
the tower, position 2, handles runway 13 at point 2. -/

def crossing : Binding := ⟨1, 1, 4, 8, 101, 1⟩
def cancelled : Binding := ⟨2, 1, 4, 8, 102, 1⟩
def sighted : Binding := ⟨3, 1, 4, 8, 103, 2⟩
def announced : Binding := ⟨4, 1, 13, 2, 104, 2⟩
def departure : Binding := ⟨5, 1, 13, 2, 105, 2⟩
def second : Binding := ⟨6, 1, 13, 2, 106, 2⟩
def other : Binding := ⟨7, 1, 4, 8, 107, 1⟩

def probe : List Binding := [crossing, cancelled, sighted, announced, departure, second, other]

/-- Fresh position evidence of a movement and a responsibility of position `p`. -/
def support (b : Binding) (p : UInt64) : List Command := [.located b, .responsible b p]

/-- Question 1.  A restoration leaves the authority pending, and a reconciliation without fresh
evidence fails.  Fresh evidence and a complete list recover it.  A change of configuration, an
unreconciled sighting, and a loss of service each withdraw it, and only a new reconciliation with
fresh evidence restores it.  Renewed contact with a movement gives no responsibility for it. -/
def recovery (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).commands (probe := probe)
    [.service .restored, .move crossing .issued, .move crossing .entered, .service .closed]
  let h ← h.ask departure .closed true true false probe
  let h ← h.commands [.service .restored] probe
  let h ← h.ask departure .pending true true false probe
  let h ← (← h.commands [.reconcile [crossing]] probe).expect false
  let h ← h.commands (support crossing 1 ++ [.reconcile [crossing]]) probe
  let h ← h.expect true
  let h ← h.ask departure .recovered true true true probe
  let h ← h.ask other .recovered false true false probe
  let h ← (← h.commands [.condition 1] probe).expect false
  let h ← h.ask departure .pending true true false probe
  let h ← (← h.commands (support crossing 1 ++ [.reconcile [crossing]]) probe).expect true
  let h ← (← h.commands [.move sighted .entered] probe).expect false
  let h ← h.ask departure .pending true true false probe
  let h ← (← h.commands [.reconcile [crossing]] probe).expect false
  let h ← h.commands (support sighted 2 ++ [.reconcile [crossing, sighted]]) probe
  let h ← (← h.expect true).ask departure .recovered true true true probe
  let h ← (← h.commands [.service .lost] probe).ask departure .lost true true false probe
  let h ← h.commands [.service .restored, .note announced .contact] probe
  let h ← h.commands (support crossing 1 ++ support sighted 2 ++ [.located announced,
    .reconcile [crossing, sighted, announced]]) probe
  let h ← (← h.expect false).ask departure .pending true true false probe
  let h ← h.commands (support announced 2 ++ [.reconcile [crossing, sighted, announced]]) probe
  discard <| (← h.expect true).ask departure .recovered true true true probe

/-- Question 2.  The ledger refuses a second grant on 13 until the release, independently of the
exclusion test.  A tower instruction keeps the authority and opens a duty that closes 13, and a
report about a movement withdraws the authority. -/
def ledger (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).commands (probe := probe)
    [.service .restored, .reconcile []]
  let h ← h.ask departure .recovered true true true probe
  let h ← h.commands [.grant departure] probe
  let h ← h.ask second .recovered true false false probe
  let h ← h.commands [.release departure] probe
  let h ← h.ask second .recovered true true true probe
  let h ← (← h.commands [.move second .issued] probe).expect true
  let h ← h.ask departure .recovered false true false probe
  let h ← (← h.commands [.note announced .ctaf] probe).expect false
  discard <| h.ask departure .pending false true false probe

/-- Question 3.  Movements observed and reported while the tower is closed stay relevant across
restorations, closures, and scans; a reconciliation that omits them fails, and one that lists
them with fresh evidence succeeds.  The second closure keeps an obligation reopened by a new
issue. -/
def memory (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).commands (probe := probe)
    [.service .restored, .reconcile [], .service .closed, .move other .entered,
     .note announced .ctaf, .service .restored, .reconcile []]
  let h ← (← h.commands [.scan] probe).expect false
  let h ← h.commands [.service .closed, .service .restored, .scan, .reconcile []] probe
  let h ← (← h.expect false).ask departure .pending true true false probe
  let h ← h.commands (support other 1 ++ support announced 2 ++ [.reconcile [other, announced]])
    probe
  let h ← (← h.expect true).ask departure .recovered true true true probe
  let h ← h.commands [.move other .clear, .move other .completionReport, .move other .issued,
    .service .closed, .service .restored] probe
  let h ← h.commands (support other 1 ++ support announced 2 ++ [.reconcile [other, announced]])
    probe
  let h ← (← h.expect true).ask crossing .recovered false true false probe
  discard <| h.ask departure .recovered true true true probe

/-- Question 4.  A contradiction makes the status unknown, and a new period, unchanged scans,
position evidence and a responsibility before the resolution, the resolution alone, and position
evidence after it alone leave it so.  Position evidence and a responsibility of the controlling
position after the resolution settle it, and a reconciliation recovers the authority. -/
def contradiction (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).commands (probe := probe)
    ([.service .restored, .move crossing .issued] ++ support crossing 1 ++
      [.reconcile [crossing], .contradiction crossing])
  let h ← h.ask departure .unknown true true false probe
  let h ← h.commands [.service .closed, .service .restored, .scan, .scan] probe
  let h ← h.ask departure .unknown true true false probe
  let h ← h.commands (support crossing 1) probe
  let h ← h.ask departure .unknown true true false probe
  let h ← h.commands [.resolved crossing] probe
  let h ← h.ask departure .unknown true true false probe
  let h ← h.commands [.located crossing] probe
  let h ← h.ask departure .unknown true true false probe
  let h ← h.commands [.responsible crossing 1] probe
  let h ← h.ask departure .pending true true false probe
  let h ← h.commands [.reconcile [crossing]] probe
  discard <| (← h.expect true).ask departure .recovered true true true probe

/-- Question 5.  An uncertain transfer makes the status unknown and keeps the duty; after an
effective transfer a responsibility of the issuing position contradicts the evidence, and only
the receiving position's responsibility after a resolution qualifies.  A declined transfer
leaves control with the receiving position. -/
def transfer (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).commands (probe := probe)
    ([.service .restored, .move crossing .issued, .move crossing .entered] ++ support crossing 1 ++
      [.reconcile [crossing], .transfer crossing 2 .uncertain])
  let h ← h.ask other .unknown false true false probe
  let h ← h.commands [.transfer crossing 2 .effective, .responsible crossing 1] probe
  let h ← h.ask departure .unknown true true false probe
  let h ← h.commands ([.resolved crossing] ++ support crossing 2 ++ [.reconcile [crossing]]) probe
  let h ← (← h.expect true).ask departure .recovered true true true probe
  let h ← h.commands [.transfer crossing 1 .declined] probe
  let h ← h.commands (support crossing 2 ++ [.reconcile [crossing]]) probe
  discard <| (← h.expect true).ask other .recovered false true false probe

/-- Question 1, continued.  Position evidence of a movement that the latest reconciliation did
not know, a responsibility of a position that does not control a known movement, and a
resolution about an unknown movement each withdraw a recovered authority. -/
def unknownEvidence (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).commands (probe := probe)
    ([.service .restored, .move crossing .issued] ++ support crossing 1 ++ [.reconcile [crossing]])
  let h ← (← h.expect true).commands [.located other] probe
  let h ← (← h.expect false).commands
    (support other 1 ++ [.reconcile [crossing, other]]) probe
  let h ← (← h.expect true).commands [.responsible crossing 2] probe
  let h ← (← h.expect false).ask departure .unknown true true false probe
  let h ← h.commands ([.resolved crossing] ++ support crossing 1 ++
    [.reconcile [crossing, other]]) probe
  let h ← (← h.expect true).commands [.resolved sighted] probe
  discard <| (← h.expect false).ask departure .pending true true false probe

/-- Question 3, continued.  A movement known only from a report stays relevant without a duty: a
reconciliation that omits it fails, and one that lists it with fresh evidence succeeds.  A
reconciliation that lists a movement that no event named fails, since that movement has no
evidence; the host stores its binding once although the list names it twice, folds `account`
over it after the stored ones, and calls `slot` on its zero words with `x` 1. -/
def reported (ids : IO.Ref UInt64) : IO Unit := do
  let h ← (TestHost.new ids).commands (probe := probe) [.service .restored, .reconcile []]
  let h ← (← h.expect true).commands [.note announced .ctaf] probe
  let h ← (← h.expect false).commands [.reconcile []] probe
  let h ← (← h.expect false).ask departure .pending true true false probe
  let h ← h.commands (support announced 2 ++ [.reconcile [announced, second, second]]) probe
  let h ← (← h.expect false).commands [.reconcile [announced]] probe
  discard <| (← h.expect true).ask departure .recovered true true true probe

/-! Raw words. -/

def ofList (ws : List UInt64) : SlotWords :=
  ⟨ws[0]!, ws[1]!, ws[2]!, ws[3]!, ws[4]!, ws[5]!, ws[6]!, ws[7]!, ws[8]!, ws[9]!, ws[10]!,
    ws[11]!, ws[12]!, ws[13]!, ws[14]!, ws[15]!, ws[16]!, ws[17]!, ws[18]!, ws[19]!, ws[20]!⟩

/-- The word `v` at position `i` of zero words. -/
def single (i : Nat) (v : UInt64) : SlotWords :=
  ofList ((List.range 21).map fun j => if j = i then v else 0)

def flagPositions : List Nat := (List.range 21).filter (· ≠ 13)

/-- Valid slots: zero words, each flag alone, the words of reached slots, and transfers to
positions 2 and `top`. -/
def validSlots : List SlotWords :=
  [zeroSlot] ++ flagPositions.map (single · 1) ++
  [⟨1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1⟩,
   ⟨1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, top, 0, 1, 0, 0, 0, 0, 0⟩]

/-- Invalid slots: each flag word in turn set to 2 or `top`. -/
def invalidSlots : List SlotWords :=
  flagPositions.map fun i => single i (if i % 2 = 0 then 2 else top)

def sweepSlot (ids : IO.Ref UInt64) : IO Unit := do
  let b := crossing
  let wide := validSlots.flatMap fun w =>
    ([0, 1, 2, top] : List UInt64).flatMap fun on =>
      ((List.range 28).map UInt64.ofNat ++ [top]).flatMap fun tag =>
        [((1 : UInt64), (0 : UInt64)), (2, 1), (1, 2), (2, 3), (top, top)].map fun (p, x) =>
          (w, on, tag, p, x)
  let narrow := invalidSlots.flatMap fun w =>
    ([0, 15, 20, 22, 25, 26] : List UInt64).map fun tag =>
      (w, (1 : UInt64), tag, (1 : UInt64), (0 : UInt64))
  for (w, on, tag, p, x) in wide ++ narrow do
    let id ← fresh ids
    let r ← callSlot id on b.issuer w tag p x
    let params := tag != 20 || decide (x ≤ 2)
    let listed := tag != 22 || decide (x ≤ 1)
    if !(flagsOk w && decide (on ≤ 1) && params && listed) then
      require (r == ⟨id, 2, w⟩) s!"slot {w.list} on {on} tag {tag}: {r.list}"
    else if 25 < tag then
      require (r == ⟨id, 1, w⟩) s!"slot {w.list} tag {tag}: {r.list}"
    else
      let s := ofB (decode w)
      let c : Command :=
        if tag ≤ 10 then .move b (Issued.factOf tag)
        else if tag = 11 then .service .closed
        else if tag = 12 then .service .lost
        else if tag = 13 then .service .restored
        else if tag = 14 then .condition 0
        else if tag = 15 then .note b .ctaf
        else if tag = 16 then .scan
        else if tag = 17 then .located b
        else if tag = 18 then .responsible b p
        else if tag = 19 then .contradiction b
        else if tag = 20 then
          .transfer b p (if x = 0 then .effective else if x = 1 then .uncertain else .declined)
        else if tag = 21 then .resolved b
        else if tag = 22 then .reconcile (if x = 1 then [b] else [])
        else if tag = 23 then .request b
        else if tag = 24 then .grant b
        else .release b
      require (r.code == 0 && flagsOk r.words &&
          ofB (decode r.words) == s.step (on == 1) b.visit c.event &&
          (!(tag == 16 || tag == 23) || r.words == w))
        s!"slot {w.list} on {on} tag {tag} p {p} x {x}: {r.list}"

/-- The checker's `Book.invalidates` on a book whose only slot is the decoded words. -/
def invalidatesOf (w : SlotWords) (b : Binding) (tag p : UInt64) : Bool :=
  let bk : Book UInt64 := { Book.empty with slots := fun v => if v = b.visit then ofB (decode w)
    else {} }
  let e : Event UInt64 :=
    if tag ≤ 10 then .move ⟨b.visit, Issued.factOf tag⟩
    else if tag = 14 then .condition 0
    else if tag = 15 then .note b.visit .ctaf
    else if tag = 16 then .scan
    else if tag = 17 then .located b.visit
    else if tag = 18 then .responsible b.visit (position p)
    else if tag = 19 then .contradiction b.visit
    else if tag = 20 then .transfer b.visit (position p) .effective
    else if tag = 21 then .resolved b.visit
    else if tag = 23 then .request b.visit
    else if tag = 24 then .grant b.visit
    else .release b.visit
  bk.invalidates e

def sweepPeriod (ids : IO.Ref UInt64) : IO Unit := do
  let b := crossing
  let slots := [zeroSlot, ⟨1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
    ⟨1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1⟩,
    { zeroSlot with known := 1 }, { zeroSlot with uncertain := 1, known := 1 }]
  let wide := [((0 : UInt64), (0 : UInt64)), (1, 0), (2, 0), (2, 1), (3, 1), (top, 0),
      (2, 2)].flatMap fun (mode, recovered) =>
    ((List.range 28).map UInt64.ofNat ++ [top]).flatMap fun tag =>
      slots.flatMap fun w =>
        [((1 : UInt64), (0 : UInt64), (1 : UInt64)), (2, 1, 0), (1, 3, 1), (2, 0, 2)].map
          fun (p, x, ok) => (mode, recovered, tag, w, p, x, ok)
  let narrow := [((2 : UInt64), (1 : UInt64)), (0, 0)].flatMap fun (mode, recovered) =>
    invalidSlots.flatMap fun w =>
      ((List.range 28).map UInt64.ofNat ++ [top]).map fun tag =>
        (mode, recovered, tag, w, (1 : UInt64), (0 : UInt64), (1 : UInt64))
  for (mode, recovered, tag, w, p, x, ok) in wide ++ narrow do
    let id ← fresh ids
    let r ← callPeriod id mode recovered tag w b.issuer p x ok
    let valid := decide (mode ≤ 2) && decide (recovered ≤ 1) && flagsOk w &&
      (tag != 20 || decide (x ≤ 2)) && decide (ok ≤ 1)
    if !valid then
      require (r == ⟨id, 2, mode, recovered⟩) s!"period {mode} {recovered} {tag}: {r.list}"
    else if 25 < tag then
      require (r == ⟨id, 1, mode, recovered⟩) s!"period tag {tag}: {r.list}"
    else
      let expected : UInt64 × UInt64 :=
        if tag = 11 then (0, 0) else if tag = 12 then (1, 0) else if tag = 13 then (2, 0)
        else if tag = 22 then (mode, bit (mode == 2 && ok == 1))
        else (mode, bit (recovered == 1 && !invalidatesOf w b tag p))
      require (r == ⟨id, 0, expected.1, expected.2⟩)
        s!"period {mode} {recovered} tag {tag} {w.list} p {p}: {r.list}"

def sweepAccount (ids : IO.Ref UInt64) : IO Unit := do
  for acc in [0, 1, 2, top] do
    for w in validSlots ++ invalidSlots do
      for listed in [0, 1, 2] do
        let id ← fresh ids
        let out ← callAccount id acc w listed
        let s := ofB (decode w)
        let expected : UInt64 :=
          if decide (acc ≤ 1) && flagsOk w && decide (listed ≤ 1) then
            bit (acc == 1 && if listed == 1 then s.located && s.responsible && !s.conflicted
              else !s.relevant)
          else 2
        require (out == expected) s!"account {acc} {w.list} {listed}: {out}, expected {expected}"

def sweepSurvey (ids : IO.Ref UInt64) : IO Unit := do
  for (d, o, g) in [((0 : UInt64), (0 : UInt64), (0 : UInt64)), (1, 0, 0), (0, 1, 1), (2, 0, 0),
      (0, 2, 0), (0, 0, top)] do
    for w in validSlots ++ invalidSlots do
      for (a, s, a', s') in [((1 : UInt64), (4 : UInt64), (1 : UInt64), (4 : UInt64)),
          (1, 4, 1, 13), (2, 4, 1, 4)] do
        let id ← fresh ids
        let r ← callSurvey id d o g w a s a' s'
        if decide (d ≤ 1) && decide (o ≤ 1) && decide (g ≤ 1) && flagsOk w then
          let t := ofB (decode w)
          let here := a == a' && s == s'
          require (r == ⟨id, 0, bit (d == 1 || t.conflicted || t.uncertain),
              bit (o == 1 || (here && t.duty.unresolved)), bit (g == 1 || (here && t.granted))⟩)
            s!"survey {d} {o} {g} {w.list}: {r.list}"
        else
          require (r == ⟨id, 2, d, o, g⟩) s!"survey {d} {o} {g} {w.list}: {r.list}"

def sweepReply (ids : IO.Ref UInt64) : IO Unit := do
  for mode in [0, 1, 2, 3, top] do
    for recovered in [0, 1, 2] do
      for d in [0, 1, 2] do
        for o in [0, 1, 2] do
          for g in [0, 1, top] do
            let id ← fresh ids
            let r ← callReply id mode recovered d o g
            if decide (mode ≤ 2) && decide (recovered ≤ 1) && decide (d ≤ 1) && decide (o ≤ 1) &&
                decide (g ≤ 1) then
              let st : Status :=
                if mode == 0 then .closed else if mode == 1 then .lost
                else if recovered == 1 then .recovered else if d == 1 then .unknown else .pending
              let free := o == 0
              let unheld := g == 0
              require (r == ⟨id, 0, st.code, bit free, bit unheld,
                  bit (st == .recovered && free && unheld)⟩)
                s!"reply {mode} {recovered} {d} {o} {g}: {r.list}"
            else
              require (r == ⟨id, 2, 0, 0, 0, 0⟩) s!"reply {mode} {recovered} {d} {o} {g}: {r.list}"

def cases : IO Unit := do
  let ids ← IO.mkRef (1 : UInt64)
  recovery ids
  ledger ids
  memory ids
  contradiction ids
  transfer ids
  unknownEvidence ids
  reported ids
  sweepSlot ids
  sweepPeriod ids
  sweepAccount ids
  sweepSurvey ids
  sweepReply ids

end TestSupport.ATC.Tower
