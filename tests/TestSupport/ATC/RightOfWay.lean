module

public import Demos.ATC.RightOfWayCases

@[expose] public section

/-! Cases of the exports of `atcRightOfWay.wasm`.  A reference host checks each word against its
own table of valid words, reads Boolean, class, and course words with its own decoders, and takes
every expected result from the predicates of `Demos/ATC/RightOfWaySpec.lean`, decided on the
decoded facts: a test's 1 or 2, a table's 1, 2, or 3, and 0 for any malformed word.  The module
calls the program's functions only to compare their results with the expected ones before it
prints each line.  The calls keep no state, so each line is one call from the module's initial
store.

The cases cover every vector of valid Boolean, class, and course words of each export, altitudes at
0, 1500, 2000, 2^32, and the largest word in both positions, each position of each export with
malformed words (2, 3, 2^32, 2^32 + 1, and the largest word for a Boolean, 0, 5, 2^32 + 1, 2^32 + 2,
and the largest word for a class, and 3, 4, 2^32 + 1, 2^32 + 2, and the largest word for a course)
on the vector of each kind's first value, on that of its last, and on one vector inside the reach of
`categories`, `rightHand`, and `cutIn`, each position with the first of those words on every vector
of sample values, which reach inside every provision, and on every vector inside each rule of those
three exports, the largest word and 2 in the first two Boolean positions, whose sum wraps to 1,
every position other than an altitude malformed at once, and scenarios with their intended results,
among them some of those of `Demos/ATC/RightOfWayCases.lean`. -/

namespace TestSupport.ATC.RightOfWay

open Demos.ATC.RightOfWay

def top : UInt64 := 18446744073709551615

def wide : UInt64 := 0x100000000

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def emit (name : String) (ws : List UInt64) (out : UInt64) : IO Unit :=
  IO.println s!"atcRightOfWay|{name}|i64|{args ws}|{out}|0|0"

/-- The kind of an argument word. -/
inductive Kind where
  | flag
  | craft
  | course
  | altitude
  deriving DecidableEq

def Kind.valid : Kind → UInt64 → Bool
  | .flag, w => w == 0 || w == 1
  | .craft, w => w == 1 || w == 2 || w == 3 || w == 4
  | .course, w => w == 0 || w == 1 || w == 2
  | .altitude, _ => true

def Kind.values : Kind → List UInt64
  | .flag => [0, 1]
  | .craft => [1, 2, 3, 4]
  | .course => [0, 1, 2]
  | .altitude => [0, 1500, 2000, wide, top]

/-- Values that put each kind's word inside the reach of every provision on some vector: both
Boolean values, a glider and a class 4 aircraft, every course, and two different altitudes. -/
def Kind.sample : Kind → List UInt64
  | .flag => [0, 1]
  | .craft => [2, 4]
  | .course => [0, 1, 2]
  | .altitude => [1500, 2000]

def Kind.invalid : Kind → List UInt64
  | .flag => [2, 3, wide, wide + 1, top]
  | .craft => [0, 5, wide + 1, wide + 2, top]
  | .course => [3, 4, wide + 1, wide + 2, top]
  | .altitude => []

/-- The reference reading of a class word. -/
def craftOf (w : UInt64) : Craft :=
  if w == 1 then .balloon else if w == 2 then .glider else if w == 3 then .airship
  else .otherPowered

/-- The reference reading of a course word. -/
def turnOf (w : UInt64) : Turn := if w == 0 then .none else if w == 1 then .right else .left

def word (ws : List UInt64) (i : Nat) : UInt64 := ws.getD i 0

/-- The fact that the Boolean word at position `i` states. -/
def fact (ws : List UInt64) (i : Nat) : Prop := word ws i = 1

instance (ws : List UInt64) (i : Nat) : Decidable (fact ws i) :=
  inferInstanceAs (Decidable (word ws i = 1))

def height (ws : List UInt64) (i : Nat) : Nat := (word ws i).toNat

/-- The reference result of valid words: a test's truth, or a table's two priorities. -/
inductive Policy where
  | test (holds : List UInt64 → Bool)
  | table (own other : List UInt64 → Bool)

structure Call where
  name : String
  kinds : List Kind
  call : List UInt64 → UInt64
  policy : Policy

def flags (n : Nat) : List Kind := List.replicate n .flag

def calls : List Call := [
  ⟨"vigilance", flags 2, fun ws => vigilance (word ws 0) (word ws 1),
    .test fun ws => decide (Vigilance (fact ws 0) (fact ws 1))⟩,
  ⟨"giveWay", flags 6,
    fun ws => giveWay (word ws 0) (word ws 1) (word ws 2) (word ws 3) (word ws 4) (word ws 5),
    .test fun ws => decide (GiveWay (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3) (fact ws 4)
      (fact ws 5))⟩,
  ⟨"distress", flags 2, fun ws => distress (word ws 0) (word ws 1),
    .table (fun ws => decide (Distress (fact ws 0) (fact ws 1)))
      (fun ws => decide (Distress (fact ws 1) (fact ws 0)))⟩,
  ⟨"rightHand", flags 6,
    fun ws => rightHand (word ws 0) (word ws 1) (word ws 2) (word ws 3) (word ws 4) (word ws 5),
    .table
      (fun ws => decide (RightHand (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3) (fact ws 4)
        (fact ws 5)))
      (fun ws => decide (RightHand (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3) (fact ws 5)
        (fact ws 4)))⟩,
  ⟨"categories", flags 4 ++ [.craft, .craft] ++ flags 2,
    fun ws => categories (word ws 0) (word ws 1) (word ws 2) (word ws 3) (word ws 4) (word ws 5)
      (word ws 6) (word ws 7),
    .table
      (fun ws => decide (Categories (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3)
        (craftOf (word ws 4)) (craftOf (word ws 5)) (fact ws 6) (fact ws 7)))
      (fun ws => decide (Categories (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3)
        (craftOf (word ws 5)) (craftOf (word ws 4)) (fact ws 7) (fact ws 6)))⟩,
  ⟨"headOn", [.flag, .course], fun ws => headOn (word ws 0) (word ws 1),
    .test fun ws => decide (HeadOn (fact ws 0) (turnOf (word ws 1)))⟩,
  ⟨"overtaken", flags 2, fun ws => overtaken (word ws 0) (word ws 1),
    .table (fun ws => decide (Overtaken (fact ws 0) (fact ws 1)))
      (fun ws => decide (Overtaken (fact ws 1) (fact ws 0)))⟩,
  ⟨"overtaking", [.flag, .course, .flag], fun ws => overtaking (word ws 0) (word ws 1) (word ws 2),
    .test fun ws => decide (Overtaking (fact ws 0) (turnOf (word ws 1)) (fact ws 2))⟩,
  ⟨"landing", flags 2, fun ws => landing (word ws 0) (word ws 1),
    .table (fun ws => decide (Landing (fact ws 0) (fact ws 1)))
      (fun ws => decide (Landing (fact ws 1) (fact ws 0)))⟩,
  ⟨"forcing", flags 4, fun ws => forcing (word ws 0) (word ws 1) (word ws 2) (word ws 3),
    .test fun ws => decide (Forcing (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3))⟩,
  ⟨"lower", flags 2 ++ [.altitude, .altitude],
    fun ws => lower (word ws 0) (word ws 1) (word ws 2) (word ws 3),
    .table (fun ws => decide (Lower (fact ws 0) (fact ws 1) (height ws 2) (height ws 3)))
      (fun ws => decide (Lower (fact ws 1) (fact ws 0) (height ws 3) (height ws 2)))⟩,
  ⟨"cutIn", flags 2 ++ [.altitude, .altitude] ++ flags 3,
    fun ws => cutIn (word ws 0) (word ws 1) (word ws 2) (word ws 3) (word ws 4) (word ws 5)
      (word ws 6),
    .test fun ws => decide (CutIn (fact ws 0) (fact ws 1) (height ws 2) (height ws 3) (fact ws 4)
      (fact ws 5) (fact ws 6))⟩,
  ⟨"waterVessels", flags 3, fun ws => waterVessels (word ws 0) (word ws 1) (word ws 2),
    .test fun ws => decide (WaterVessels (fact ws 0) (fact ws 1) (fact ws 2))⟩,
  ⟨"waterGiveWay", flags 2, fun ws => waterGiveWay (word ws 0) (word ws 1),
    .test fun ws => decide (WaterGiveWay (fact ws 0) (fact ws 1))⟩,
  ⟨"crossing", flags 3, fun ws => crossing (word ws 0) (word ws 1) (word ws 2),
    .table (fun ws => decide (Crossing (fact ws 0) (fact ws 1) (fact ws 2)))
      (fun ws => decide (Crossing (fact ws 0) (fact ws 2) (fact ws 1)))⟩,
  ⟨"waterHeadOn", [.flag, .course, .flag],
    fun ws => waterHeadOn (word ws 0) (word ws 1) (word ws 2),
    .test fun ws => decide (WaterHeadOn (fact ws 0) (turnOf (word ws 1)) (fact ws 2))⟩,
  ⟨"waterOvertaken", flags 2, fun ws => waterOvertaken (word ws 0) (word ws 1),
    .table (fun ws => decide (Overtaken (fact ws 0) (fact ws 1)))
      (fun ws => decide (Overtaken (fact ws 1) (fact ws 0)))⟩,
  ⟨"waterOvertaking", [.flag, .course, .flag],
    fun ws => waterOvertaking (word ws 0) (word ws 1) (word ws 2),
    .test fun ws => decide (WaterOvertaking (fact ws 0) (turnOf (word ws 1)) (fact ws 2))⟩,
  ⟨"care", flags 3, fun ws => care (word ws 0) (word ws 1) (word ws 2),
    .test fun ws => decide (Care (fact ws 0) (fact ws 1) (fact ws 2))⟩,
  ⟨"night", flags 4, fun ws => night (word ws 0) (word ws 1) (word ws 2) (word ws 3),
    .test fun ws => decide (Night (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3))⟩,
  ⟨"positionLights", flags 3, fun ws => positionLights (word ws 0) (word ws 1) (word ws 2),
    .test fun ws => decide (PositionLights (fact ws 0) (fact ws 1) (fact ws 2))⟩,
  ⟨"parking", flags 6,
    fun ws => parking (word ws 0) (word ws 1) (word ws 2) (word ws 3) (word ws 4) (word ws 5),
    .test fun ws => decide (Parking (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3) (fact ws 4)
      (fact ws 5))⟩,
  ⟨"anchoring", flags 4, fun ws => anchoring (word ws 0) (word ws 1) (word ws 2) (word ws 3),
    .test fun ws => decide (Anchoring (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3))⟩,
  ⟨"anticollision", flags 4,
    fun ws => anticollision (word ws 0) (word ws 1) (word ws 2) (word ws 3),
    .test fun ws => decide (Anticollision (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3))⟩,
  ⟨"groundCritical", flags 6,
    fun ws => groundCritical (word ws 0) (word ws 1) (word ws 2) (word ws 3) (word ws 4)
      (word ws 5),
    .test fun ws => decide (GroundCritical (fact ws 0) (fact ws 1) (fact ws 2) (fact ws 3)
      (fact ws 4) (fact ws 5))⟩]

/-- The reference result: 0 for a malformed word, and otherwise the policy's code. -/
def expected (c : Call) (ws : List UInt64) : IO UInt64 := do
  unless ws.length == c.kinds.length do
    throw <| IO.userError s!"{c.name} {ws}: {ws.length} words, not {c.kinds.length}"
  if !((c.kinds.zip ws).all fun (k, w) => k.valid w) then return 0
  match c.policy with
  | .test holds => return if holds ws then 1 else 2
  | .table own other =>
    if own ws && other ws then
      throw <| IO.userError s!"{c.name} {ws}: the rule gives both craft the right-of-way"
    return if own ws then 1 else if other ws then 2 else 3

def check (c : Call) (ws : List UInt64) : IO UInt64 := do
  let want ← expected c ws
  let got := c.call ws
  unless got == want do
    throw <| IO.userError s!"{c.name} {ws}: expected {want}, got {got}"
  emit c.name ws want
  return want

/-- Every vector of the kinds' values. -/
def vectors : List Kind → List (List UInt64)
  | [] => [[]]
  | k :: ks => (k.values.map fun v => (vectors ks).map (v :: ·)).flatten

/-- Every vector of the kinds' sample values. -/
def samples : List Kind → List (List UInt64)
  | [] => [[]]
  | k :: ks => (k.sample.map fun v => (samples ks).map (v :: ·)).flatten

def setAt (ws : List UInt64) (i : Nat) (v : UInt64) : List UInt64 := ws.set i v

/-- Valid vectors inside the reach of each rule of the exports whose reach the sample values do not
cover rule by rule: every pair of classes with every pair of towing words inside the reach of
`categories`, both side words inside that of `rightHand`, and the words of the limit of `cutIn`
with the lower aircraft. -/
def reach (name : String) : List (List UInt64) :=
  if name == "categories" then
    ([1, 2, 3, 4].map fun a => ([1, 2, 3, 4].map fun b =>
      ([0, 1].map fun t => [0, 1].map fun u => [0, 1, 1, 0, a, b, t, u]).flatten).flatten).flatten
  else if name == "rightHand" then
    ([0, 1].map fun x => [0, 1].map fun y => [1, 1, 1, 0, x, y]).flatten
  else if name == "cutIn" then
    ([0, 1].map fun c => [0, 1].map fun o => [1, 1, 1500, 2000, 1, c, o]).flatten
  else []

/-- Malformed vectors: each position with each invalid word of its kind, on the vector of each
kind's first value, on the vector of each kind's last value, and on the first vector of `reach`,
each position with the first invalid word of its kind on every vector of sample values and of
`reach`, the largest word and 2 in the first two Boolean positions, and every position whose kind
has invalid words at the largest word. -/
def malformed (c : Call) : List (List UInt64) :=
  let base := c.kinds.map fun k => k.values.head!
  let high := c.kinds.map fun k => k.values.getLast!
  let single := ([base, high].map fun b =>
    (c.kinds.zipIdx.map fun (k, i) => k.invalid.map (setAt b i)).flatten).flatten
  let inside := ((samples c.kinds ++ reach c.name).map fun b =>
    (c.kinds.zipIdx.map fun (k, i) => (k.invalid.take 1).map (setAt b i)).flatten).flatten
  let every := ((reach c.name).take 1).map fun b =>
    (c.kinds.zipIdx.map fun (k, i) => k.invalid.map (setAt b i)).flatten
  let flagsAt := (c.kinds.zipIdx.filter fun (k, _) => k == .flag).map (·.2)
  let wrap := match flagsAt with
    | i :: j :: _ => [setAt (setAt base i top) j 2]
    | _ => []
  let worst := (c.kinds.zip base).map fun (k, b) => if k == .altitude then b else top
  single ++ inside ++ every.flatten ++ wrap ++ [worst]

def sweep (c : Call) : IO Unit := do
  for ws in vectors c.kinds do
    let _ ← check c ws
  for ws in malformed c do
    let r ← check c ws
    unless r == 0 do
      throw <| IO.userError s!"{c.name} {ws}: a malformed vector gives {r}"

def find (name : String) : IO Call :=
  match calls.find? (·.name == name) with
  | some c => return c
  | none => throw <| IO.userError s!"no call {name}"

/-- A scenario whose result the case intends. -/
def intended (name label : String) (ws : List UInt64) (result : UInt64) : IO Unit := do
  let c ← find name
  let r ← check c ws
  unless r == result do
    throw <| IO.userError s!"{name} {label}: the reference result is {r}, not {result}"

def scenarios : IO Unit := do
  intended "rightHand" "other to the right" [1, 1, 1, 0, 0, 1] 2
  intended "rightHand" "head-on" [1, 1, 1, 1, 0, 1] 3
  intended "categories" "glider and airplane" [0, 1, 1, 0, 2, 4, 0, 0] 1
  intended "categories" "airship and towing airplane" [0, 1, 1, 0, 3, 4, 0, 1] 2
  intended "categories" "airplane and rotorcraft" [0, 1, 1, 0, 4, 4, 0, 0] 3
  intended "categories" "balloon and towing airplane" [0, 1, 1, 0, 1, 4, 0, 1] 1
  intended "categories" "glider and a powered-lift" [0, 1, 1, 0, 2, 4, 0, 0] 1
  intended "categories" "powered-lift and a glider" [0, 1, 1, 0, 4, 2, 0, 0] 2
  intended "categories" "glider and an airship" [0, 1, 1, 0, 2, 3, 0, 0] 1
  intended "categories" "airship and a powered-lift" [0, 1, 1, 0, 3, 4, 0, 0] 1
  intended "categories" "airship and a towing powered-lift" [0, 1, 1, 0, 3, 4, 0, 1] 2
  intended "categories" "towing powered-lift and an airship" [0, 1, 1, 0, 4, 3, 1, 0] 1
  intended "categories" "class 5 is malformed" [0, 1, 1, 0, 2, 5, 0, 0] 0
  intended "rightHand" "towplane with an airplane on its right" [1, 1, 1, 0, 0, 1] 2
  intended "categories" "towplane and airplane of one category" [1, 1, 1, 0, 4, 4, 1, 0] 3
  intended "categories" "airship and airplane both towing" [0, 1, 1, 0, 3, 4, 1, 1] 3
  intended "distress" "both in distress" [1, 1] 3
  intended "giveWay" "ahead, not well clear" [1, 1, 0, 0, 1, 0] 2
  intended "headOn" "turn right" [1, 1] 1
  intended "waterHeadOn" "turn right, not well clear" [1, 1, 0] 2
  intended "headOn" "turn left" [1, 2] 2
  intended "overtaking" "turn left, well clear" [1, 2, 1] 2
  intended "waterOvertaking" "turn left, well clear" [1, 2, 1] 1
  intended "landing" "taxiing against final" [0, 1] 2
  intended "forcing" "landed aircraft making way" [1, 1, 1, 1] 2
  intended "lower" "equal altitudes" [1, 1, 2000, 2000] 3
  intended "cutIn" "lower cuts in" [1, 1, 1500, 2000, 1, 1, 0] 2
  intended "cutIn" "lower overtakes" [1, 1, 1500, 2000, 1, 0, 1] 2
  intended "waterVessels" "no vessel present" [0, 0, 0] 1
  intended "waterVessels" "vessel present, not kept clear" [1, 0, 1] 2
  intended "waterGiveWay" "did not give way" [1, 0] 2
  intended "night" "Alaska, object unseen before sunset" [0, 1, 0, 1] 1
  intended "night" "object unseen before sunset outside Alaska" [0, 1, 0, 0] 2
  intended "parking" "area marked by obstruction lights" [1, 1, 1, 0, 0, 1] 1
  intended "anticollision" "off by determination" [1, 1, 0, 1] 1
  intended "groundCritical" "hover taxi by an airplane" [0, 0, 1, 0, 0, 0] 2
  intended "vigilance" "weather permits, vigilant" [1, 1] 1
  intended "vigilance" "weather permits, not vigilant" [1, 0] 2
  intended "vigilance" "malformed in an unread position" [0, 2] 0

def cases : IO Unit := do
  for c in calls do
    sweep c
  scenarios

end TestSupport.ATC.RightOfWay
