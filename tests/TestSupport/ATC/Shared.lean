module

public import Demos.ATC.Shared
public import Demos.ATC.Cases

@[expose] public section

/-! Cases of the shared runway export.  A reference host keeps an
`Authority.Book`, derives the words of each call from it, and takes the
expected results from `Authority.answer` and `Authority.advance`.  Each
case also states the reply that the scenario intends. -/

namespace TestSupport.ATC.Shared

open Demos.ATC
open Demos.ATC.Stream (Fields pack unpack)
open Demos.ATC.Shared

/-- Canonical words of an owner whose keys fit in a word. -/
def slotOf : Option (Authority.Owner UInt64) → Slot
  | none => Slot.free
  | some (.crossing e) => ⟨1, e, 0, 0⟩
  | some (.departure e a k) => ⟨2, e, a.key.toUInt64, k.key.toUInt64⟩

/-- The host's rule for the slot to pass. -/
def hostRunway (p w : Fields) (op condition : UInt64) : Runway :=
  if op = 8 ∧ condition ≤ 1 then w.runway
  else if op = 10 ∨ op = 11 then w.departure.runway
  else p.runway

structure Host where
  setup : Authority.Setup UInt64
  fields : UInt64 → Fields
  book : Authority.Book UInt64

def Host.site (h : Host) : UInt64 := h.setup.field.name.key.toUInt64

def Host.active (h : Host) (e : UInt64) : UInt64 :=
  if (h.fields e).plan.assignment ∈ h.setup.field.active then 1 else 0

def host (field : Airport) (fields : UInt64 → Fields) : Host :=
  ⟨⟨field, fun e => (fields e).plan⟩, fields, Authority.empty⟩

def line (site active : UInt64) (p : Fields) (state op condition : UInt64) (w : Fields)
    (e : UInt64) (x : Slot) (out : UInt64 × UInt64 × Slot) : String :=
  let words := [site, active] ++ p.words ++ [state, op, condition] ++ w.words ++
    [e, x.tag, x.episode, x.aircraft, x.operation]
  let args := " ".intercalate (words.map fun v => s!"i64:{v}")
  let res := [out.1, out.2.1, out.2.2.tag, out.2.2.episode, out.2.2.aircraft, out.2.2.operation]
  s!"atcShared|shared|list:i64,i64,i64,i64,i64,i64|{args}|{" ".intercalate (res.map toString)}|0|0"

/-- One serialized request against the reference book.  The words come from
the book, the expected results from the authority, and `reply` is the code
that the scenario intends. -/
def call (h : Host) (e op condition : UInt64) (w : Fields) (reply : UInt64) : IO Host := do
  let p := h.fields e
  let q : Authority.Request UInt64 := ⟨e, decode op condition w⟩
  let r := select h.setup q
  unless r == hostRunway p w op condition do
    throw <| IO.userError s!"episode {e} tag {op}: the host's runway differs from the change's"
  let state := pack (h.book.states e)
  let x := slotOf (h.book.slots r)
  unless x.read == some (h.book.slots r) do
    throw <| IO.userError s!"episode {e} tag {op}: slot words {repr x} do not read as the owner"
  let next := Authority.advance h.setup h.book q
  let expected := (pack (next.states e), answerCode q.message (Authority.answer h.setup h.book q),
    slotOf (next.slots r))
  let result := shared h.site (h.active e) p state op condition w e x
  unless result == expected do
    throw <| IO.userError s!"episode {e} tag {op}: expected {repr expected}, got {repr result}"
  unless expected.2.1 == reply do
    throw <| IO.userError s!"episode {e} tag {op}: the reference replies {expected.2.1}, not {reply}"
  IO.println (line h.site (h.active e) p state op condition w e x expected)
  return { h with book := next }

/-- A call on malformed storage returns code 16 and the words as received. -/
def malformed (site active : UInt64) (p : Fields) (state op condition : UInt64) (w : Fields)
    (e : UInt64) (x : Slot) : IO Unit := do
  let expected := (state, (16 : UInt64), x)
  let result := shared site active p state op condition w e x
  unless result == expected do
    throw <| IO.userError s!"state {state} slot {repr x}: expected {repr expected}, got {repr result}"
  IO.println (line site active p state op condition w e x expected)

/-! Two crossing positions on runway 4L, H and G, with the plans of the fixture. -/

def hotel : Fields := ⟨1, 1, 1, 29, 1, 2, 1, 1, 17, 2⟩
def golf : Fields := ⟨1, 1, 2, 41, 1, 2, 1, 1, 17, 2⟩

def depart (w : Fields) (aircraft operation : UInt64) : Fields :=
  { w with departureAircraft := aircraft, operation := operation }

/-- Odd episodes cross at G and even episodes at H. -/
def positions (e : UInt64) : Fields := if e % 2 = 1 then golf else hotel

def top : UInt64 := 18446744073709551615

/-- Grants, conflicts, local precedence, and releases between episode 0 at H
and episode `top` at G. -/
def exclusion : IO Unit := do
  let mut h := host Cases.fixture positions
  h ← call h 0 1 0 hotel 0
  h ← call h 0 3 0 hotel 0
  h ← call h 0 8 0 hotel 1
  h ← call h top 1 0 golf 0
  h ← call h top 3 0 golf 0
  h ← call h top 8 0 golf 15
  h ← call h top 10 0 (depart golf 81 3) 15
  h ← call h 0 10 0 (depart hotel 81 3) 14
  h ← call h 0 9 0 hotel 12
  h ← call h 0 7 0 hotel 0
  h ← call h 0 9 0 hotel 1
  h ← call h top 10 0 (depart golf 81 3) 1
  h ← call h 0 8 0 hotel 9
  h ← call h 0 10 0 (depart hotel 81 4) 15
  h ← call h 0 11 0 (depart hotel 81 3) 15
  h ← call h top 11 0 (depart golf 81 4) 15
  h ← call h top 11 0 (depart golf 82 3) 15
  h ← call h top 11 0 { depart golf 81 3 with departureStrip := 2 } 15
  h ← call h top 11 0 (depart golf 81 3) 1
  h ← call h top 11 0 (depart golf 81 3) 15
  h ← call h top 10 0 (depart golf 81 5) 10
  discard <| call h top 8 0 golf 10

/-- A crossing stays on the runway after a gap, and malformed messages
record gaps with code 0. -/
def afterGap : IO Unit := do
  let mut h := host Cases.fixture positions
  h ← call h 4 1 0 hotel 0
  h ← call h 4 3 0 hotel 0
  h ← call h 4 8 0 hotel 1
  h ← call h 4 0 0 hotel 0
  h ← call h 4 7 0 hotel 0
  h ← call h 4 9 0 hotel 3
  h ← call h 7 1 0 golf 0
  h ← call h 7 3 0 golf 0
  h ← call h 7 8 0 golf 15
  h ← call h 7 10 0 (depart golf 81 3) 15
  h ← call h 4 12 0 hotel 0
  h ← call h 4 8 2 hotel 0
  h ← call h 4 top 0 hotel 0
  h ← call h 4 11 0 (depart hotel 17 2) 15
  h ← call h 7 9 0 golf 11
  discard <| call h 4 10 0 (depart hotel 81 3) 3

/-- Local refusals that a free runway does not change: a wrong movement, a
conditional instruction, a departure outside the profile, and a plan whose
assignment is absent from the active table. -/
def refusals : IO Unit := do
  let mut h := host Cases.fixture positions
  h ← call h 2 1 0 hotel 0
  h ← call h 2 3 0 hotel 0
  h ← call h 2 8 0 golf 4
  h ← call h 2 8 1 hotel 5
  h ← call h 2 10 0 (depart hotel 81 2) 2
  h ← call h 2 8 0 hotel 1
  let mut absent := host { Cases.fixture with active := [] } positions
  absent ← call absent 2 1 0 hotel 0
  absent ← call absent 2 3 0 hotel 0
  absent ← call absent 2 8 0 hotel 2
  discard <| call absent 2 10 0 (depart hotel 81 3) 2

/-- Identifiers at the top of the word range, and a departure owner whose
episode, aircraft, and operation are all zero. -/
def large : IO Unit := do
  let big : Fields := ⟨top, top - 1, top - 2, top - 3, top - 4, top - 5, top, top - 1, top - 6,
    top - 7⟩
  let field : Airport := ⟨⟨top.toNat⟩, [big.plan.assignment]⟩
  let mut h := host field fun _ => big
  h ← call h top 1 0 big 0
  h ← call h top 3 0 big 0
  h ← call h top 8 0 big 1
  h ← call h top 7 0 big 0
  h ← call h top 9 0 big 1
  h ← call h top 10 0 (depart big top top) 1
  h ← call h (top - 1) 10 0 (depart big (top - 8) (top - 9)) 15
  h ← call h top 11 0 (depart big top top) 1
  h ← call h 0 10 0 (depart big 0 0) 1
  h ← call h top 11 0 (depart big 0 0) 15
  discard <| call h 0 11 0 (depart big 0 0) 1

/-- Every state word with each proposal kind and release, on free, matching,
and conflicting slots. -/
def states : IO Unit := do
  let r := hotel.runway
  for i in List.range 256 do
    let s : State := unpack i.toUInt64
    let at_ (o : Option (Authority.Owner UInt64)) : Host :=
      ⟨⟨Cases.fixture, fun e => (positions e).plan⟩, positions,
        ⟨fun e => if e = 2 then s else initial, fun t => if t = r then o else none⟩⟩
    let mine := Authority.Owner.departure 2 ⟨81⟩ ⟨3⟩
    let other := Authority.Owner.crossing 6
    let reply (h : Host) (op : UInt64) (w : Fields) : UInt64 :=
      answerCode (decode op 0 w) (Authority.answer h.setup h.book ⟨2, decode op 0 w⟩)
    let cases : List (Host × UInt64 × Fields) :=
      [(at_ none, 8, hotel), (at_ (some (.crossing 2)), 9, hotel),
        (at_ none, 10, depart hotel 81 3), (at_ (some mine), 11, depart hotel 81 3),
        (at_ (some other), 8, hotel), (at_ none, 9, hotel),
        (at_ (some other), 10, depart hotel 81 3),
        (at_ (some (.crossing 2)), 11, depart hotel 81 3)]
    for (h, op, w) in cases do
      discard <| call h 2 op 0 w (reply h op w)

/-- Malformed slot words and state words above 255 return code 16 and the
words as received, whatever the message. -/
def storage : IO Unit := do
  let bad : List Slot :=
    [⟨3, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1, 7, 1, 0⟩, ⟨1, 7, 0, 1⟩,
      ⟨top, 0, 0, 0⟩, ⟨1, top, top, top⟩]
  let messages : List (UInt64 × UInt64 × Fields) :=
    [(8, 0, hotel), (9, 0, hotel), (10, 0, depart hotel 81 3), (11, 0, depart hotel 81 3),
      (1, 0, hotel), (0, 0, hotel)]
  for x in bad do
    for (op, condition, w) in messages do
      malformed 1 1 hotel 3 op condition w 2 x
  for state in [256, 4095, top] do
    for x in [Slot.free, ⟨1, 2, 0, 0⟩, ⟨2, 2, 81, 3⟩] do
      for (op, condition, w) in messages do
        malformed 1 1 hotel state op condition w 2 x

def cases : IO Unit := do
  exclusion
  afterGap
  refusals
  large
  states
  storage

end TestSupport.ATC.Shared
