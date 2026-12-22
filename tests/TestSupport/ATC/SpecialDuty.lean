module

public import Demos.ATC.SpecialDutyWords

@[expose] public section

/-! Cases of the special duty exports.  A reference host draws the identity word of every call
outside `highIds` from one counter and prints one line per call, with the expected results from
the Lean word functions.  It checks each reply against an independent policy.  For `duty` and
`prefer` the policy lists the truth values that each fact word admits, takes the outcome of every
admitted case from the requirement's text, and returns 5 for no case, the common outcome, or 4
when two cases differ.
For `follow` and `finding` it finds the first matching closure in the record by position and
looks for a matching clearance before it.  Each scenario also states its intended codes.  Sweeps
cover every valid `prefer` call, every valid `duty` call except that the unread second word of a
one-part duty takes only the values 0 and 3, records of up to three observations, and invalid
tags, fact words, state words, and flags.  Line-up, observation, and call identity words reach
the top of the range. -/

namespace TestSupport.ATC.SpecialDuty

open Demos.ATC.SpecialDuty

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def line (name : String) (ws res : List UInt64) : String :=
  let types := ",".intercalate (List.replicate res.length "i64")
  s!"atcSpecialDuty|{name}|list:{types}|{args ws}|{" ".intercalate (res.map toString)}|0|0"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- The next identity word of the counter. -/
def fresh (ids : IO.Ref UInt64) : IO UInt64 := ids.modifyGet fun n => (n, n + 1)

def deliveryWords (f : Delivery UInt64) : List UInt64 :=
  [f.applicable, f.addressed, f.first, f.second, f.closed, f.complete]

def choiceWords (f : Choice UInt64) : List UInt64 := [f.context, f.extended, f.feasible, f.issued]

def luawWords (d : Luaw) : List UInt64 := [d.plane, d.visit, d.lane, d.instruction]

def noteList (n : NoteWords) : List UInt64 := n.act :: luawWords n.about

/-! The independent policy. -/

/-- The truth values that a fact word admits. -/
def admits (w : UInt64) : List Bool :=
  if w == 0 then [false, true] else if w == 1 then [true] else if w == 2 then [false] else []

/-- 5 for no case, the common code when every case agrees, and 4 when two differ. -/
def common : List UInt64 → UInt64
  | [] => 5
  | c :: rest => if rest.all (· == c) then c else 4

/-- The duty's code in one case: outside scope when it does not apply, met when the addressed
content holds every required item, pending while the opportunity is open, and at closure failed
for a complete record and unknown for an incomplete one. -/
def dutyCase (tag : UInt64) (a m i j c k : Bool) : UInt64 :=
  let items := if tag == 5 || tag == 6 then i && j else i
  if !a then 6 else if m && items then 1 else if !c then 3 else if k then 2 else 4

def dutyPolicy (tag : UInt64) (f : Delivery UInt64) : UInt64 :=
  if tag < 1 || 6 < tag || (deliveryWords f).any (3 < ·) then 0
  else
    let seconds := if tag == 5 || tag == 6 then admits f.second else [false, true]
    common <| (admits f.applicable).flatMap fun a => (admits f.addressed).flatMap fun m =>
      (admits f.first).flatMap fun i => seconds.flatMap fun j =>
        (admits f.closed).flatMap fun c => (admits f.complete).map fun k =>
          dutyCase tag a m i j c k

/-- The preference's code in one case: when the context applies, the choice concerns extended
taxi, and the clearance is feasible, met if it was issued and failed if not, and otherwise
outside scope. -/
def preferCase (x e p i : Bool) : UInt64 := if x && e && p then (if i then 1 else 2) else 6

def preferPolicy (f : Choice UInt64) : UInt64 :=
  if (choiceWords f).any (3 < ·) then 0
  else
    common <| (admits f.context).flatMap fun x => (admits f.extended).flatMap fun e =>
      (admits f.feasible).flatMap fun p => (admits f.issued).map fun i => preferCase x e p i

def same (d : Luaw) (n : NoteWords) : Bool := luawWords n.about == luawWords d

/-- The position of the first matching closure, or the record's length. -/
def firstClosure (d : Luaw) (l : List NoteWords) : Nat :=
  (l.findIdx? fun n => same d n && n.act == 5).getD l.length

def clearedBefore (d : Luaw) (l : List NoteWords) : Bool :=
  (l.take (firstClosure d l)).any fun n => same d n && (n.act == 1 || n.act == 2)

def closedIn (d : Luaw) (l : List NoteWords) : Bool := firstClosure d l < l.length

def followPolicy (d : Luaw) (l : List NoteWords) (complete : Bool) : UInt64 :=
  if clearedBefore d l then 1 else if closedIn d l then (if complete then 2 else 4) else 3

def statePolicy (d : Luaw) (l : List NoteWords) : UInt64 :=
  if clearedBefore d l then 1 else if closedIn d l then 2 else 0

/-! Calls. -/

def callDuty (ids : IO.Ref UInt64) (tag : UInt64) (f : Delivery UInt64) : IO UInt64 := do
  let id ← fresh ids
  let r := duty id tag f
  IO.println (line "duty" ([id, tag] ++ deliveryWords f) [r.id, r.code])
  let expected := dutyPolicy tag f
  require (r == ⟨id, expected⟩) s!"duty {tag} {deliveryWords f}: {repr r}, policy {expected}"
  return r.code

def callPrefer (ids : IO.Ref UInt64) (f : Choice UInt64) : IO UInt64 := do
  let id ← fresh ids
  let r := prefer id f
  IO.println (line "prefer" ([id] ++ choiceWords f) [r.id, r.code])
  let expected := preferPolicy f
  require (r == ⟨id, expected⟩) s!"prefer {choiceWords f}: {repr r}, policy {expected}"
  return r.code

def callFollow (id state complete : UInt64) (d : Luaw) (n : NoteWords) : IO FollowReply := do
  let r := follow id state complete d n
  IO.println (line "follow" ([id, state, complete] ++ luawWords d ++ noteList n)
    [r.id, r.code, r.state])
  return r

def callFinding (id state complete : UInt64) : IO Reply := do
  let r := finding id state complete
  IO.println (line "finding" [id, state, complete] [r.id, r.code])
  return r

/-- Folds `follow` over a record from state word 0, checking each reply against the policy on the
record so far, then calls `finding` and checks the policy and the intended code. -/
def record (ids : IO.Ref UInt64) (d : Luaw) (l : List NoteWords) (complete : Bool)
    (intended : Option UInt64 := none) : IO Unit := do
  let k : UInt64 := if complete then 1 else 0
  let mut s : UInt64 := 0
  let mut sent : List NoteWords := []
  for n in l do
    let id ← fresh ids
    let r ← callFollow id s k d n
    sent := sent ++ [n]
    let expected : FollowReply := ⟨id, followPolicy d sent complete, statePolicy d sent⟩
    require (r == expected) s!"follow {noteList n} after {sent.length - 1}: {repr r}"
    s := r.state
  let id ← fresh ids
  let r ← callFinding id s k
  let expected := followPolicy d l complete
  require (r == ⟨id, expected⟩) s!"finding of {l.map noteList} {complete}: {repr r}"
  if let some c := intended then
    require (expected == c) s!"{l.map noteList} {complete}: the policy answers {expected}, not {c}"

/-! Supplementary instructions and cautions. -/

def facts (a m i j c k : UInt64) : Delivery UInt64 := ⟨a, m, i, j, c, k⟩

def expect (ids : IO.Ref UInt64) (tag : UInt64) (f : Delivery UInt64) (c : UInt64) :
    IO Unit := do
  let r ← callDuty ids tag f
  require (r == c) s!"duty {tag} {deliveryWords f}: {r}, intended {c}"

/-- A missing reason, a bare land, a bare contact, a wrong addressee, an omitted caution, an
unknown reason at closure, scope, unknown applicability, and conflicts, including one in the
unread second word of a one-part duty. -/
def duties (ids : IO.Ref UInt64) : IO Unit := do
  expect ids 6 (facts 1 1 1 2 1 1) 2
  expect ids 6 (facts 1 1 1 2 2 1) 3
  expect ids 6 (facts 1 1 1 2 1 2) 4
  expect ids 6 (facts 1 1 1 1 1 1) 1
  expect ids 6 (facts 1 1 1 0 1 1) 4
  expect ids 5 (facts 1 1 1 2 1 1) 2
  expect ids 5 (facts 1 1 2 1 1 1) 2
  expect ids 5 (facts 1 1 1 1 2 0) 1
  expect ids 3 (facts 1 2 1 0 1 1) 2
  expect ids 3 (facts 1 2 1 0 2 1) 3
  expect ids 3 (facts 1 0 1 0 1 1) 4
  expect ids 6 (facts 1 2 1 1 1 1) 2
  expect ids 4 (facts 1 1 2 0 1 1) 2
  expect ids 4 (facts 1 1 2 0 1 2) 4
  expect ids 4 (facts 1 1 2 0 0 1) 4
  expect ids 4 (facts 1 1 2 0 2 0) 3
  expect ids 4 (facts 1 1 1 0 2 0) 1
  expect ids 1 (facts 1 1 1 0 1 1) 1
  expect ids 2 (facts 1 1 1 3 1 1) 1
  expect ids 5 (facts 2 0 0 0 0 0) 6
  expect ids 1 (facts 0 1 1 0 1 1) 4
  expect ids 2 (facts 3 1 1 1 1 1) 5
  expect ids 2 (facts 2 1 1 1 3 1) 5
  expect ids 5 (facts 1 1 1 3 1 1) 5

/-- The preference: met, failed, outside scope for each excluded condition, unknown for unknown
feasibility or an unknown issue, and inconsistent for a conflict, also beside an excluded
context. -/
def preferences (ids : IO.Ref UInt64) : IO Unit := do
  for (f, c) in [((⟨1, 1, 1, 1⟩ : Choice UInt64), (1 : UInt64)), (⟨1, 1, 1, 2⟩, 2),
      (⟨1, 1, 2, 2⟩, 6), (⟨2, 1, 1, 2⟩, 6), (⟨1, 2, 1, 2⟩, 6), (⟨1, 1, 0, 2⟩, 4),
      (⟨1, 1, 0, 1⟩, 4), (⟨1, 1, 1, 0⟩, 4), (⟨1, 1, 1, 3⟩, 5), (⟨2, 1, 3, 1⟩, 5)] do
    let r ← callPrefer ids f
    require (r == c) s!"prefer {choiceWords f}: {r}, intended {c}"

/-! Follow-up after line up and wait: floatplane 41, visit 2, lane 7, instruction 900. -/

def luaw : Luaw := ⟨41, 2, 7, 900⟩

def note (act : UInt64) (about : Luaw := luaw) : NoteWords := ⟨act, about⟩

def before : List NoteWords :=
  [note 3, note 4, note 5 ⟨42, 2, 7, 900⟩, note 5 ⟨41, 3, 7, 900⟩, note 5 ⟨41, 2, 8, 900⟩,
    note 5 ⟨41, 2, 7, 901⟩, note 1 ⟨42, 2, 7, 900⟩, note 1 ⟨41, 3, 7, 900⟩,
    note 2 ⟨41, 2, 8, 900⟩, note 1 ⟨41, 2, 7, 901⟩]

/-- Before and after the matching closure, with unrelated closures, wrong identities, a reminder,
another instruction, a later clearance, and a clearance other than takeoff. -/
def followUps (ids : IO.Ref UInt64) : IO Unit := do
  record ids luaw [] true (some 3)
  record ids luaw [] false (some 3)
  record ids luaw before true (some 3)
  record ids luaw (before ++ [note 5]) true (some 2)
  record ids luaw (before ++ [note 5]) false (some 4)
  record ids luaw (before ++ [note 5, note 1]) true (some 2)
  record ids luaw (before ++ [note 5, note 2, note 1]) false (some 4)
  record ids luaw (before ++ [note 2]) true (some 1)
  record ids luaw (before ++ [note 1, note 5, note 3]) false (some 1)
  record ids luaw [note 3, note 3, note 4] true (some 3)
  let high : Luaw := ⟨top, top, top, top⟩
  record ids high [note 1 ⟨top, top, top, top - 1⟩, note 5 high, note 1 high] true (some 2)
  record ids high [note 1 high] true (some 1)
  record ids ⟨0, 0, 0, 0⟩ [note 5 ⟨0, 0, 0, 1⟩, note 2 ⟨0, 0, 0, 0⟩] true (some 1)

/-! Sweeps. -/

/-- Every valid `duty` call, with the unread second word of a one-part duty 0 or 3, and every
valid `prefer` call. -/
def sweepFacts (ids : IO.Ref UInt64) : IO Unit := do
  let ws : List UInt64 := [0, 1, 2, 3]
  for tag in [1, 2, 3, 4, 5, 6] do
    let seconds : List UInt64 := if tag ≤ 4 then [0, 3] else ws
    for a in ws do for m in ws do for i in ws do for j in seconds do for c in ws do for k in ws do
      discard <| callDuty ids tag ⟨a, m, i, j, c, k⟩
  for x in ws do for e in ws do for p in ws do for i in ws do
    discard <| callPrefer ids ⟨x, e, p, i⟩

/-- Every record of up to two observations from all tags and five identities, and of three
observations from four tags and two identities, for both flags. -/
def sweepRecords (ids : IO.Ref UInt64) : IO Unit := do
  let abouts : List Luaw := [luaw, ⟨42, 2, 7, 900⟩, ⟨41, 3, 7, 900⟩, ⟨41, 2, 8, 900⟩,
    ⟨41, 2, 7, 901⟩]
  let notes := [1, 2, 3, 4, 5].flatMap fun (a : UInt64) => abouts.map fun d => note a d
  let small := [1, 3, 4, 5].flatMap fun (a : UInt64) =>
    [luaw, ⟨41, 2, 7, 901⟩].map fun d => note a d
  for complete in [false, true] do
    record ids luaw [] complete
    for x in notes do
      record ids luaw [x] complete
      for y in notes do
        record ids luaw [x, y] complete
    for x in small do for y in small do for z in small do
      record ids luaw [x, y, z] complete

/-- Invalid words: tags 0, 7, and the top word, a fact word 4 or the top word in each position for
tag 5 and for `prefer` and in the unread second word of tags 1 and 4, state words 3 and the top
word, flags 2 and the top word, and observation tags 0, 6, and the top word. -/
def sweepInvalid (ids : IO.Ref UInt64) : IO Unit := do
  for tag in [0, 7, top] do
    discard <| callDuty ids tag (facts 1 1 1 1 1 1)
  for tag in [1, 4] do
    for bad in [4, top] do
      discard <| callDuty ids tag (facts 1 1 1 bad 1 1)
  for bad in [4, top] do
    for p in List.range 6 do
      let w := (List.replicate 6 (1 : UInt64)).set p bad
      discard <| callDuty ids 5 ⟨w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!⟩
    for p in List.range 4 do
      let w := (List.replicate 4 (1 : UInt64)).set p bad
      discard <| callPrefer ids ⟨w[0]!, w[1]!, w[2]!, w[3]!⟩
  let cases : List (UInt64 × UInt64 × UInt64) :=
    [(3, 1, 1), (top, 1, 1), (0, 2, 1), (1, top, 1), (0, 1, 0), (2, 0, 6), (0, 1, top)]
  for (s, k, a) in cases do
    let id ← fresh ids
    let r ← callFollow id s k luaw (note a)
    require (r == ⟨id, 0, s⟩) s!"follow {s} {k} {a}: {repr r}"
  for (s, k) in [((3 : UInt64), (1 : UInt64)), (top, 0), (0, 2), (2, top)] do
    let id ← fresh ids
    let r ← callFinding id s k
    require (r == ⟨id, 0⟩) s!"finding {s} {k}: {repr r}"

/-- Calls whose identity words are at the top of the range. -/
def highIds : IO Unit := do
  let d := duty top 6 (facts 1 1 1 1 1 1)
  IO.println (line "duty" ([top, 6] ++ deliveryWords (facts 1 1 1 1 1 1)) [d.id, d.code])
  require (d == ⟨top, dutyPolicy 6 (facts 1 1 1 1 1 1)⟩ && d.code == 1) s!"duty {repr d}"
  let p := prefer (top - 1) ⟨1, 1, 1, 2⟩
  IO.println (line "prefer" ([top - 1] ++ choiceWords ⟨1, 1, 1, 2⟩) [p.id, p.code])
  require (p == ⟨top - 1, preferPolicy ⟨1, 1, 1, 2⟩⟩ && p.code == 2) s!"prefer {repr p}"
  let r ← callFollow top 0 1 luaw (note 1)
  require (r == ⟨top, followPolicy luaw [note 1] true, statePolicy luaw [note 1]⟩ && r.code == 1)
    s!"follow {repr r}"
  let f ← callFinding (top - 1) 1 0
  require (f == ⟨top - 1, followPolicy luaw [note 1] false⟩ && f.code == 1) s!"finding {repr f}"

def cases : IO Unit := do
  highIds
  let ids ← IO.mkRef (1 : UInt64)
  duties ids
  preferences ids
  followUps ids
  sweepFacts ids
  sweepRecords ids
  sweepInvalid ids

end TestSupport.ATC.SpecialDuty
