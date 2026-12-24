module

public import Demos.ATC.TakeoffWeather
public import Demos.ATC.TakeoffWeatherWords

@[expose] public section

/-! Cases of the takeoff weather exports.  A reference host reads each list of raw words by its
own decoders (`bit?`, `part?`, `part4?`, `source?`, `selector?`), which return `none` for a
malformed word, and takes the expected reply from the specification's predicates: 0 when some
word is malformed, and otherwise 1 when the predicate holds and 2 when it fails.  The runway
visual range table's expected reply is status 1 and the one visibility of `RvrRow` among the
first 64 eighths when `HasRow` holds, and status 6 and 0 otherwise; the visibility test's is 6
without a row and otherwise the judgment of `VisibilityMeets`.  None of these reads the export
functions.  The valid cases enumerate every Boolean and code word with boundary values of the
numeric words, including words beyond 32 bits.  The raw cases put each malformed Boolean word in
each position among valid words: every valid list for at most six Boolean words, and four lists
for eight. -/

namespace TestSupport.ATC.TakeoffWeather

open Demos.ATC.TakeoffWeather

def top : UInt64 := 18446744073709551615

def bit? (w : UInt64) : Option Bool :=
  if w = 0 then some false else if w = 1 then some true else none

def part? (w : UInt64) : Option Part :=
  if w = 91 then some .p91 else if w = 121 then some .p121 else if w = 125 then some .p125
  else if w = 129 then some .p129 else if w = 135 then some .p135 else none

def part4? (w : UInt64) : Option Part4 :=
  if w = 121 then some .p121 else if w = 129 then some .p129 else if w = 135 then some .p135
  else none

def source? (w : UInt64) : Option Source :=
  if w = 1 then some .service else if w = 2 then some .serviceApproved
  else if w = 3 then some .administratorApproved else if w = 4 then some .other else none

/-- Selector 1 reads the scope of 91.175(f)(1) through (3), and 2 that of (f)(4). -/
def selector? (w : UInt64) : Option Bool :=
  if w = 1 then some true else if w = 2 then some false else none

def judge (P : Prop) [Decidable P] : UInt64 := if P then 1 else 2

/-- The judgment of `P` on decoded Boolean words, and 0 when some word is malformed. -/
def onBits (ws : List UInt64) (P : List Bool → UInt64) : UInt64 :=
  match ws.mapM bit? with
  | some bs => P bs
  | none => 0

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def results (ws : List UInt64) : String := " ".intercalate (ws.map toString)

def line (name kind : String) (ws expected : List UInt64) : String :=
  s!"atcTakeoffWeather|{name}|{kind}|{args ws}|{results expected}|0|0"

/-- An export: its name, the kind of its results, the reference host's reply, and the export
function's reply. -/
structure Export where
  name : String
  kind : String
  expected : List UInt64 → List UInt64
  actual : List UInt64 → List UInt64

/-- One call: the export's reply must equal the reference host's, which must equal the reply that
the case intends when given. -/
def Export.call (x : Export) (ws : List UInt64) (intended : Option (List UInt64) := none) :
    IO Unit := do
  let e := x.expected ws
  if let some i := intended then
    unless i == e do
      throw <| IO.userError s!"{x.name} {ws}: the specification gives {e}, not {i}"
  let a := x.actual ws
  unless a == e do
    throw <| IO.userError s!"{x.name} {ws}: expected {e}, got {a}"
  IO.println (line x.name x.kind ws e)

/-- Every list of `n` Boolean words. -/
def bitLists : Nat → List (List UInt64)
  | 0 => [[]]
  | n + 1 => (bitLists n).flatMap fun ws => [0 :: ws, 1 :: ws]

/-- Malformed Boolean words, including words whose low 32 bits are 0 or 1. -/
def badBits : List UInt64 := [2, 7, 4294967296, 4294967297, top]

/-- The list `ws` with the word at `i` replaced by each malformed Boolean word. -/
def spoiled (ws : List UInt64) (i : Nat) : List (List UInt64) :=
  badBits.map fun bad => ws.set i bad

/-- Valid Boolean lists of length `n`: all 0, all 1, and the two alternating lists. -/
def bases (n : Nat) : List (List UInt64) :=
  [List.replicate n 0, List.replicate n 1, (List.range n).map fun i => (i % 2).toUInt64,
    (List.range n).map fun i => ((i + 1) % 2).toUInt64]

/-- Lists of `n` words with one malformed Boolean word among valid words: every valid list for at
most six words, and the lists of `bases n` for more. -/
def spoiledLists (n : Nat) : List (List UInt64) :=
  (if n ≤ 6 then bitLists n else bases n).flatMap fun ws => (List.range n).flatMap (spoiled ws)

/-! ## 91.175(f) -/

def scopeX : Export where
  name := "scope"
  kind := "i64"
  expected := fun
    | [sel, part, ifr, civil] =>
      match selector? sel, part? part, bit? ifr, bit? civil with
      | some true, some p, some i, some c => [judge (Scope p (i = true) (c = true))]
      | some false, some p, some i, some c => [judge (Scope4 p (i = true) (c = true))]
      | _, _, _, _ => [0]
    | _ => [0]
  actual := fun
    | [a, b, c, d] => [Demos.ATC.TakeoffWeather.Words.scope a b c d]
    | _ => []

def scopes : IO Unit := do
  for sel in [1, 2] do
    for part in [91, 121, 125, 129, 135] do
      for ws in bitLists 2 do
        scopeX.call (sel :: part :: ws)
  scopeX.call [1, 125, 1, 1] (some [1])
  scopeX.call [2, 125, 1, 1] (some [2])
  scopeX.call [1, 91, 1, 1] (some [2])
  scopeX.call [1, 121, 0, 1] (some [2])
  scopeX.call [2, 135, 1, 0] (some [2])
  for ws in [[0, 121, 1, 1], [3, 121, 1, 1], [top, 121, 1, 1], [1, 0, 1, 1], [1, 120, 1, 1],
      [2, 130, 1, 1], [1, top, 1, 1], [1, 4294967296 + 121, 1, 1], [4294967297, 121, 1, 1],
      [1, 121, 2, 1], [2, 121, 1, top], [1, 91, 7, 0], [2, 129, 4294967297, 1]] do
    scopeX.call ws (some [0])

def minimaX : Export where
  name := "minima"
  kind := "i64"
  expected := fun
    | [p, m, a, h, engines, visibility] =>
      [onBits [p, m, a, h] fun
        | [p, m, a, h] => judge (Minima (p = true) (m = true) (a = true) (h = true) engines.toNat
            visibility.toNat)
        | _ => 0]
    | _ => [0]
  actual := fun
    | [a, b, c, d, e, f] => [Demos.ATC.TakeoffWeather.Words.minima a b c d e f]
    | _ => []

def minimas : IO Unit := do
  for ws in bitLists 4 do
    for engines in [0, 1, 2, 3, 4, 8, 4294967296, 4294967298, top] do
      for visibility in [0, 3, 4, 5, 7, 8, 9, 16, 4294967296, 4294967300, top] do
        minimaX.call (ws ++ [engines, visibility])
  minimaX.call [1, 0, 1, 0, 2, 0] (some [1])
  minimaX.call [1, 0, 0, 0, 2, 80] (some [2])
  minimaX.call [0, 0, 0, 0, 2, 7] (some [2])
  minimaX.call [0, 0, 0, 0, 2, 8] (some [1])
  minimaX.call [0, 0, 0, 0, 3, 4] (some [1])
  minimaX.call [0, 0, 0, 1, 2, 4] (some [1])
  minimaX.call [0, 0, 1, 0, 2, 7] (some [2])
  for ws in spoiledLists 4 do
    minimaX.call (ws ++ [2, 8]) (some [0])

def departureX : Export where
  name := "departure"
  kind := "i64"
  expected ws := [onBits ws fun
    | [p, u, a] => judge (Departure (p = true) (u = true) (a = true))
    | _ => 0]
  actual := fun
    | [a, b, c] => [Demos.ATC.TakeoffWeather.Words.departure a b c]
    | _ => []

def departures : IO Unit := do
  for ws in bitLists 3 do
    departureX.call ws
  departureX.call [1, 0, 1] (some [1])
  departureX.call [1, 0, 0] (some [2])
  departureX.call [0, 0, 0] (some [1])
  for ws in spoiledLists 3 do
    departureX.call ws (some [0])

def obstacleX : Export where
  name := "obstacle"
  kind := "i64"
  expected := fun
    | [part, p, s, h, a] =>
      match part4? part with
      | some k => [onBits [p, s, h, a] fun
          | [p, s, h, a] => judge (Obstacle k (p = true) (s = true) (h = true) (a = true))
          | _ => 0]
      | none => [0]
    | _ => [0]
  actual := fun
    | [a, b, c, d, e] => [Demos.ATC.TakeoffWeather.Words.obstacle a b c d e]
    | _ => []

def obstacles : IO Unit := do
  for part in [121, 129, 135] do
    for ws in bitLists 4 do
      obstacleX.call (part :: ws)
  obstacleX.call [121, 0, 0, 0, 1] (some [2])
  obstacleX.call [121, 1, 0, 0, 1] (some [2])
  obstacleX.call [121, 1, 1, 0, 1] (some [1])
  obstacleX.call [129, 1, 1, 0, 0] (some [2])
  obstacleX.call [129, 1, 0, 1, 0] (some [1])
  obstacleX.call [135, 1, 0, 1, 0] (some [2])
  for ws in [[91, 1, 1, 1, 0], [125, 1, 1, 1, 0], [0, 1, 1, 1, 0], [top, 1, 1, 1, 0],
      [130, 1, 1, 1, 0], [4294967296 + 121, 1, 1, 1, 0]] do
    obstacleX.call ws (some [0])
  for part in [121, 129, 135] do
    for ws in spoiledLists 4 do
      obstacleX.call (part :: ws) (some [0])

/-! ## 91.175(h) -/

def conversionX : Export where
  name := "conversion"
  kind := "i64"
  expected ws := [onBits ws fun
    | [p, r, c] => judge (Conversion (p = true) (r = true) (c = true))
    | _ => 0]
  actual := fun
    | [a, b, c] => [Demos.ATC.TakeoffWeather.Words.conversion a b c]
    | _ => []

def conversions : IO Unit := do
  for ws in bitLists 3 do
    conversionX.call ws
  conversionX.call [1, 0, 0] (some [1])
  conversionX.call [1, 0, 1] (some [2])
  conversionX.call [1, 1, 0] (some [2])
  for ws in spoiledLists 3 do
    conversionX.call ws (some [0])

/-- The visibilities of `RvrRow rvr` among the first 64 eighths of a statute mile. -/
def rowVisibilities (rvr : Nat) : List Nat := (List.range 64).filter fun v => decide (RvrRow rvr v)

def rvrRowX : Export where
  name := "rvrRow"
  kind := "list:i64,i64"
  expected := fun
    | [rvr] =>
      if HasRow rvr.toNat then
        match rowVisibilities rvr.toNat with
        | [v] => [1, v.toUInt64]
        | _ => [0, 0]
      else [6, 0]
    | _ => [0, 0]
  actual := fun
    | [rvr] => let r := Demos.ATC.TakeoffWeather.Words.rvrRow rvr; [r.1, r.2]
    | _ => []

def rvrs : List UInt64 :=
  [0, 1, 2, 5, 6, 10, 1599, 1601, 2000, 2399, 2401, 3000, 3199, 3201, 3999, 4001, 4400, 4499,
    4501, 4999, 5001, 5500, 5999, 6001, 6500, 8000, 65536 + 1600, 4294967296 + 1600, top] ++
    (List.range 71).map fun n => (100 * n).toUInt64

def rvrRows : IO Unit := do
  for rvr in rvrs do
    rvrRowX.call [rvr]
  for (rvr, v) in [((1600 : UInt64), (2 : UInt64)), (2400, 4), (3200, 5), (4000, 6), (4500, 7),
      (5000, 8), (6000, 10)] do
    rvrRowX.call [rvr] (some [1, v])
  rvrRowX.call [3000] (some [6, 0])
  rvrRowX.call [0] (some [6, 0])

def visibilityX : Export where
  name := "visibility"
  kind := "i64"
  expected := fun
    | [rvr, measured] =>
      if HasRow rvr.toNat then [judge (VisibilityMeets rvr.toNat measured.toNat)] else [6]
    | _ => [0]
  actual := fun
    | [a, b] => [Demos.ATC.TakeoffWeather.Words.visibility a b]
    | _ => []

def visibilities : IO Unit := do
  for rvr in [0, 1599, 1600, 2400, 3000, 3200, 4000, 4500, 5000, 6000, 6001, top] do
    for measured in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 80, 4294967296, 4294967300, top] do
      visibilityX.call [rvr, measured]
  visibilityX.call [3200, 5] (some [1])
  visibilityX.call [3200, 4] (some [2])
  visibilityX.call [3000, 80] (some [6])

/-! ## Parts 121, 125, and 135 -/

def weather121X : Export where
  name := "weather121"
  kind := "i64"
  expected ws := [onBits ws fun
    | [s, m, p, c] => judge (Weather121 (s = true) (m = true) (p = true) (c = true))
    | _ => 0]
  actual := fun
    | [a, b, c, d] => [Demos.ATC.TakeoffWeather.Words.weather121 a b c d]
    | _ => []

def weather125X : Export where
  name := "weather125"
  kind := "i64"
  expected ws := [onBits ws fun
    | [m, c] => judge (Weather125 (m = true) (c = true))
    | _ => 0]
  actual := fun
    | [a, b] => [Demos.ATC.TakeoffWeather.Words.weather125 a b]
    | _ => []

def sourceX : Export where
  name := "source"
  kind := "i64"
  expected := fun
    | [s] =>
      match source? s with
      | some k => [judge (Approved k)]
      | none => [0]
    | _ => [0]
  actual := fun
    | [a] => [Demos.ATC.TakeoffWeather.Words.source a]
    | _ => []

def straightInX : Export where
  name := "straightIn"
  kind := "i64"
  expected ws := [onBits ws fun
    | [a, b, c, d, e, f] =>
      judge (StraightIn (a = true) (b = true) (c = true) (d = true) (e = true) (f = true))
    | _ => 0]
  actual := fun
    | [a, b, c, d, e, f] => [Demos.ATC.TakeoffWeather.Words.straightIn a b c d e f]
    | _ => []

def takeoff135X : Export where
  name := "takeoff135"
  kind := "i64"
  expected ws := [onBits ws fun
    | [p, m, a, b, c, d, e, f] =>
      judge (Takeoff135 (p = true) (m = true) (a = true) (b = true) (c = true) (d = true)
        (e = true) (f = true))
    | _ => 0]
  actual := fun
    | [p, m, a, b, c, d, e, f] => [Demos.ATC.TakeoffWeather.Words.takeoff135 p m a b c d e f]
    | _ => []

def operators : IO Unit := do
  for ws in bitLists 4 do
    weather121X.call ws
  weather121X.call [1, 0, 1, 1] (some [2])
  weather121X.call [0, 0, 1, 0] (some [1])
  for ws in spoiledLists 4 do
    weather121X.call ws (some [0])
  for ws in bitLists 2 do
    weather125X.call ws
  weather125X.call [0, 1] (some [2])
  for ws in spoiledLists 2 do
    weather125X.call ws (some [0])
  for s in [0, 1, 2, 3, 4, 5, 6, 4294967297, top] do
    sourceX.call [s]
  sourceX.call [4] (some [2])
  sourceX.call [3] (some [1])
  for ws in bitLists 6 do
    straightInX.call ws
  for ws in spoiledLists 6 do
    straightInX.call ws (some [0])
  for ws in bitLists 8 do
    takeoff135X.call ws
  takeoff135X.call [1, 0, 1, 1, 1, 1, 1, 1] (some [2])
  takeoff135X.call [0, 0, 1, 1, 1, 1, 1, 1] (some [1])
  takeoff135X.call [0, 0, 1, 1, 1, 1, 1, 0] (some [2])
  for ws in spoiledLists 8 do
    takeoff135X.call ws (some [0])

def cases : IO Unit := do
  scopes
  minimas
  departures
  obstacles
  conversions
  rvrRows
  visibilities
  operators

end TestSupport.ATC.TakeoffWeather
