module

public import Demos.ATC.Journal

@[expose] public section

/-! Cases of the record comparison exports.  A reference host takes the expected state word and
code of each call of `feed` from the specification and uses none of the program's functions.  It
decides `Complete` by decoding a stream into a record and comparing that record's `encode`
followed by padding with the stream, decides `Extendable` by trying the completions by nothing,
by `endRecord`, and by `endFrame` and `endRecord`, takes each stream's position from
`prefixPhase`, and compares the two streams' tokens.  Each series states the final code that
the scenario intends, and each record comparison checks that code against structural equality
of the records.  Further cases give malformed token series, and every state word up to 40 and
words at the top of the range with tokens of every kind.  A state word that is the
specification's word of no list of pairs returns the invalid state 32 with code 0.  The host
finds the specification's words by enumerating the lists of up to three pairs of five tokens,
which reach all of them by `Demos.ATC.Journal.reached_all`, `Demos.ATC.Journal.reachable_iff`,
and `Demos.ATC.Journal.run_meaning`. -/

namespace TestSupport.ATC.Journal

open Demos.ATC.Journal

/-- The frames of the tokens before `endRecord`, or none when a token is neither a byte nor
`endFrame` or the last frame does not end. -/
def splitFrames : List UInt64 → List UInt8 → Option (List (List UInt8))
  | [], [] => some []
  | [], _ :: _ => none
  | t :: ts, cur =>
    if t == endFrame then (splitFrames ts []).map (cur.reverse :: ·)
    else if t < 256 then splitFrames ts (t.toUInt8 :: cur)
    else none

/-- The record whose encoding, followed by padding, the stream holds, if the stream has that
form. -/
def decodeStream (w : List UInt64) : Option Record :=
  let body := (w.reverse.dropWhile (· == pad)).reverse
  if body.getLast? == some endRecord then
    match splitFrames body.dropLast [] with
    | some (c :: es) => some ⟨c, es⟩
    | _ => none
  else none

/-- `Complete w`, decided with the decoded record as the witness. -/
def complete (w : List UInt64) : Bool :=
  match decodeStream w with
  | some r => w == encode r ++ List.replicate (w.length - (encode r).length) pad
  | none => false

/-- `Extendable w`, decided with the completions that end a record from each position. -/
def extendable (w : List UInt64) : Bool :=
  [[], [endRecord], [endFrame, endRecord]].any fun q => complete (w ++ q)

/-- The specification's state word of a list of pairs. -/
def specWord (ps : List (UInt64 × UInt64)) : UInt64 :=
  let a := ps.map Prod.fst
  let b := ps.map Prod.snd
  if extendable a && extendable b then
    prefixPhase a + 4 * prefixPhase b + (if a == b then 0 else 16)
  else 32

/-- The specification's code of a list of pairs. -/
def specCode (ps : List (UInt64 × UInt64)) : UInt64 :=
  let a := ps.map Prod.fst
  let b := ps.map Prod.snd
  if !(extendable a && extendable b) then 0
  else if a != b then 2
  else if complete a && complete b then 3
  else 1

def feedLine (s ref cand : UInt64) (out : UInt64 × UInt64) : String :=
  s!"atcJournal|feed|list:i64,i64|i64:{s} i64:{ref} i64:{cand}|{out.1} {out.2}|0|0"

def verdictLine (s code : UInt64) : String :=
  s!"atcJournal|verdict|i64|i64:{s}|{code}|0|0"

def checkFeed (s ref cand : UInt64) (want : UInt64 × UInt64) : IO Unit := do
  let got := feed s ref cand
  unless got == want do
    throw <| IO.userError s!"feed {s} {ref} {cand}: expected {want}, got {got}"
  IO.println (feedLine s ref cand want)

def checkVerdict (s want : UInt64) : IO Unit := do
  let got := verdict s
  unless got == want do
    throw <| IO.userError s!"verdict {s}: expected {want}, got {got}"
  IO.println (verdictLine s want)

/-- The calls of `feed` on a list of pairs from the state word 0, each against the
specification's word and code of the pairs so far, then `verdict` on the last state word against
the specification's code of all pairs, which is also the intended code. -/
def series (ps : List (UInt64 × UInt64)) (intended : UInt64) : IO Unit := do
  let mut s : UInt64 := 0
  for i in List.range ps.length do
    let p := ps[i]!
    let want := (specWord (ps.take (i + 1)), specCode (ps.take (i + 1)))
    checkFeed s p.1 p.2 want
    s := want.1
  let code := specCode ps
  unless code == intended do
    throw <| IO.userError s!"{ps}: the specification gives code {code}, not {intended}"
  checkVerdict s code

/-- The comparison of two records through the calls, with the intended code, which must be 3
for equal records and 2 otherwise. -/
def compare (r c : Record) (intended : UInt64) : IO Unit := do
  unless intended == (if decide (r = c) then 3 else 2) do
    throw <| IO.userError s!"{repr r} and {repr c}: the intended code {intended} is wrong"
  series (streams r c) intended

def config : List UInt8 := [2, 7, 0, 1]
def destination : List UInt8 := [1, 10, 20]
def rejected : List UInt8 := [2, 0, 3]
def observation : List UInt8 := [3, 30, 40, 50]
def reference : Record := ⟨config, [destination, rejected, [], observation]⟩

/-- The reference against a copy and against candidates that differ in one way each: the count,
an equal-length event or destination, the configuration, the order, a loss, a repetition, the
framing of equal concatenated bytes, a zero byte, and empty events. -/
def records : IO Unit := do
  compare reference ⟨[2, 7, 0, 1], [[1, 10, 20], [2, 0, 3], [], [3, 30, 40, 50]]⟩ 3
  compare reference ⟨config, [destination, rejected, [], observation, [3, 60]]⟩ 2
  compare reference ⟨config, [destination, rejected, []]⟩ 2
  compare reference ⟨config, [destination, [], observation]⟩ 2
  compare reference ⟨config, [destination, destination, rejected, [], observation]⟩ 2
  compare reference ⟨config, [rejected, destination, [], observation]⟩ 2
  compare reference ⟨config, [destination, [3, 31, 41], [], observation]⟩ 2
  compare reference ⟨config, [[1, 10, 21], rejected, [], observation]⟩ 2
  compare reference ⟨[2, 8, 0, 1], reference.events⟩ 2
  compare reference ⟨[3, 7, 0, 1], reference.events⟩ 2
  compare reference ⟨config, [[1, 10], [20, 2, 0, 3], [], observation]⟩ 2
  compare reference ⟨[2, 7, 0, 1, 1], [[10, 20], rejected, [], observation]⟩ 2
  compare reference ⟨config, [destination, [2, 3], [], observation]⟩ 2
  compare reference ⟨config, [destination, [2, 0, 4], [], observation]⟩ 2
  compare reference ⟨config, [destination, rejected, [], [3, 30, 40, 50, 0]]⟩ 2
  compare reference ⟨config, [destination, [2], [3], [], observation]⟩ 2
  compare reference ⟨config, [destination, rejected, observation]⟩ 2
  compare reference ⟨config, [destination, rejected, [], [], observation]⟩ 2
  compare ⟨[], []⟩ ⟨[], [[]]⟩ 2
  compare ⟨[], [[]]⟩ ⟨[], [[], []]⟩ 2
  compare ⟨[], []⟩ ⟨[], []⟩ 3
  compare ⟨[], [[]]⟩ ⟨[], [[]]⟩ 3
  compare ⟨[7], [[]]⟩ ⟨[7], [[]]⟩ 3
  compare ⟨[7], [[]]⟩ ⟨[7], []⟩ 2
  compare ⟨[], [[0]]⟩ ⟨[0], []⟩ 2
  compare ⟨[255, 0], [[255], [0, 0]]⟩ ⟨[255, 0], [[255], [0, 0]]⟩ 3
  compare ⟨[255, 0], [[255], [0, 0]]⟩ ⟨[255, 0], [[255], [0]]⟩ 2

def top : UInt64 := 18446744073709551615

/-- Series with malformed tokens or framing, a mismatch followed by a malformed token, and valid
tokens after an invalid one. -/
def malformedSeries : IO Unit := do
  series [(259, 259)] 0
  series [(0, 259)] 0
  series [(top, 0)] 0
  series [(257, 257)] 0
  series [(258, 258)] 0
  series [(0, 0), (257, 257)] 0
  series [(256, 256), (258, 258)] 0
  series [(256, 256), (257, 257), (0, 0)] 0
  series [(256, 256), (257, 257), (256, 256)] 0
  series [(256, 256), (257, 257), (257, 257)] 0
  series [(256, 256), (257, 258)] 0
  series [(0, 1), (259, 0)] 0
  series [(0, 1), (256, 256), (257, 257), (0, 258)] 0
  series [(259, 259), (0, 0), (256, 256), (257, 257)] 0
  series [(256, 256), (257, 257), (258, 258)] 3
  series [] 1
  series [(0, 0), (256, 256)] 1

/-- The tokens of the witness lists. -/
def witnessTokens : List UInt64 := [0, 1, 256, 257, 258]

/-- Every list of up to three pairs of witness tokens. -/
def witnessLists : List (List (UInt64 × UInt64)) :=
  let pairs := witnessTokens.flatMap fun a => witnessTokens.map fun b => (a, b)
  let extend (ls : List (List (UInt64 × UInt64))) := ls.flatMap fun l => pairs.map (l ++ [·])
  let one := extend [[]]
  let two := extend one
  [[]] ++ one ++ two ++ extend two

/-- For each state word that the specification gives some witness list, the first such list. -/
def witnesses : List (UInt64 × List (UInt64 × UInt64)) :=
  witnessLists.foldl (fun acc ps =>
    let w := specWord ps
    if acc.any (·.1 == w) then acc else acc ++ [(w, ps)]) []

/-- Every state word up to 40 and words at the top of the range, with tokens of every kind.  A
word of a witness list gets the specification's word and code of that list with the pair, and
any other word the invalid state 32 with code 0. -/
def states : IO Unit := do
  let ws := witnesses
  let words := (List.range 41).map (·.toUInt64) ++ [48, 63, 64, 4294967296, top - 1, top]
  let tokens : List UInt64 := [0, 1, 255, 256, 257, 258, 259, 4294967296, top]
  unless (ws.map (·.1)).length == 14 do
    throw <| IO.userError s!"the witness lists give the words {ws.map (·.1)}"
  for s in words do
    let witness := ws.find? (·.1 == s)
    for ref in tokens do
      for cand in tokens do
        match witness with
        | some (_, ps) =>
          let qs := ps ++ [(ref, cand)]
          checkFeed s ref cand (specWord qs, specCode qs)
        | none => checkFeed s ref cand (32, 0)
    match witness with
    | some (_, ps) => checkVerdict s (specCode ps)
    | none => checkVerdict s 0

def cases : IO Unit := do
  records
  malformedSeries
  states

end TestSupport.ATC.Journal
