module

public import Demos.ATC.ReopeningWords
public import Demos.ATC.FacilityPlanWords

@[expose] public section

/-! Cases of the runway reopening export.  A reference host keeps the history of its valid calls
with the code that each returned, makes each call on the state words of the reply before it, and
prints one line per call with the expected results from the Lean word function.  It checks each
reply against an independent policy written from the request, which reads the history.  The runway
is closed when a closing report has no forwarded reopening after it, and the version is the
greatest forwarded version, or 0.  An active direction is forwarded exactly when the runway is not
closed, and a reopening exactly when the runway is closed, its version exceeds 0 and every
forwarded version, and its seven findings are 1.  A malformed call returns code 0 with the state
words and adds nothing to the history.  Each scenario also states its intended codes, and one
scenario takes its finding words from FacilityPlan's calls on complete evidence.  The sweeps cover
single calls over both closure words, every kind, chosen version pairs with the top word, and
findings with one word off 1 at a time.  They also cover malformed words in each position,
whether the kind reads it or not, every history of up to three calls over a set of proposals,
printed, and every history of four calls over the same set, checked. -/

namespace TestSupport.ATC.Reopening

open Demos.ATC.Reopening

def top : UInt64 := 18446744073709551615

def args (ws : List UInt64) : String := " ".intercalate (ws.map fun w => s!"i64:{w}")

def line (ws : List UInt64) (r : Reply) : String :=
  s!"atcReopening|step|list:i64,i64,i64|{args ws}|{r.code} {r.closed} {r.version}|0|0"

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- The words of a proposal: kind, proposed version, and the seven findings. -/
structure Call where
  kind : UInt64
  version : UInt64
  findings : List UInt64
  deriving Repr, BEq, Inhabited

def met : List UInt64 := [1, 1, 1, 1, 1, 1, 1]

def Call.words (c : Call) : List UInt64 := c.kind :: c.version :: c.findings

def callStep (closed current : UInt64) (c : Call) : Reply :=
  match c.findings with
  | [a, m, s, o, w, r, f] => step closed current c.kind c.version a m s o w r f
  | _ => ⟨0, closed, current⟩

/-! The independent policy. -/

/-- The valid calls of a history, each with its code, 1 forward or 2 withhold. -/
abbrev History := List (Call × UInt64)

def wellFormed (closed : UInt64) (c : Call) : Bool :=
  closed ≤ 1 && 1 ≤ c.kind && c.kind ≤ 4 && c.findings.length == 7 &&
    c.findings.all fun w => 1 ≤ w && w ≤ 5

def reopened (e : Call × UInt64) : Bool := e.1.kind == 4 && e.2 == 1

/-- Some closing report has no forwarded reopening after it. -/
def closedIn (h : History) : Bool :=
  (List.range h.length).any fun i =>
    h[i]!.1.kind == 1 && (h.drop (i + 1)).all fun e => !reopened e

def forwarded (h : History) : List UInt64 := (h.filter (·.2 == 1)).map (·.1.version)

def versionIn (h : History) : UInt64 := (forwarded h).foldl max 0

def laterIn (h : History) (v : UInt64) : Bool := 0 < v && (forwarded h).all (· < v)

def decision (h : History) (c : Call) : UInt64 :=
  if c.kind == 3 then (if closedIn h then 2 else 1)
  else if c.kind == 4 then
    (if closedIn h && laterIn h c.version && c.findings.all (· == 1) then 1 else 2)
  else 1

def closedWord (h : History) : UInt64 := if closedIn h then 1 else 0

/-- The policy's reply and history after a call on the state words of the history. -/
def policy (h : History) (c : Call) : Reply × History :=
  if wellFormed (closedWord h) c then
    let d := decision h c
    let h' := h ++ [(c, d)]
    (⟨d, closedWord h', versionIn h'⟩, h')
  else (⟨0, closedWord h, versionIn h⟩, h)

/-- The rules for one call on arbitrary state words, from the request's list. -/
def single (closed current : UInt64) (c : Call) : Reply :=
  if !wellFormed closed c then ⟨0, closed, current⟩
  else
    let later := max current c.version
    if c.kind == 1 then ⟨1, 1, later⟩
    else if c.kind == 2 then ⟨1, closed, later⟩
    else if c.kind == 3 then (if closed == 0 then ⟨1, closed, later⟩ else ⟨2, closed, current⟩)
    else if closed == 1 && current < c.version && c.findings.all (· == 1) then ⟨1, 0, later⟩
    else ⟨2, closed, current⟩

/-! Calls. -/

/-- One call on the given state words, printed, and checked against `single`. -/
def call (closed current : UInt64) (c : Call) : IO Reply := do
  let r := callStep closed current c
  IO.println (line ([closed, current] ++ c.words) r)
  let expected := single closed current c
  require (r == expected)
    s!"call {[closed, current] ++ c.words}: {repr r}, rules {repr expected}"
  return r

/-- Calls the proposals in order from the empty state, checks each reply against the policy on
the history and against the intended code, and returns the final state words. -/
def scenario (name : String) (l : List (Call × UInt64)) : IO (UInt64 × UInt64) := do
  let mut h : History := []
  let mut s : UInt64 × UInt64 := (0, 0)
  for (c, intended) in l do
    let r ← call s.1 s.2 c
    let (expected, h') := policy h c
    require (r == expected) s!"{name} {c.words}: {repr r}, policy {repr expected}"
    require (r.code == intended) s!"{name} {c.words}: code {r.code}, intended {intended}"
    h := h'
    s := (r.closed, r.version)
  return s

def closing (v : UInt64) : Call := ⟨1, v, met⟩
def nonactive (v : UInt64) (f : List UInt64 := met) : Call := ⟨2, v, f⟩
def active (v : UInt64) : Call := ⟨3, v, met⟩
def reopening (v : UInt64) (f : List UInt64 := met) : Call := ⟨4, v, f⟩

/-- The findings with word `w` at position `i`, in host order. -/
def off (i : Nat) (w : UInt64) : List UInt64 := met.set i w

def expectState (name : String) (s expected : UInt64 × UInt64) : IO Unit :=
  require (s == expected) s!"{name}: state {s}, intended {expected}"

/-! Scenarios. -/

def scenarios : IO Unit := do
  let s ← scenario "late closure" [(active 3, 1), (closing 5, 1), (reopening 6, 1),
    (closing 4, 1), (active 7, 2), (reopening 6, 2), (reopening 7, 1)]
  expectState "late closure" s (0, 7)
  let s ← scenario "unsafe status" [(closing 2, 1), (nonactive 3, 1), (nonactive 4 (off 0 4), 1),
    (active 5, 2), (reopening 5, 1)]
  expectState "unsafe status" s (0, 5)
  let s ← scenario "unsafe raises the version" [(closing 2, 1), (nonactive 9, 1),
    (reopening 9, 2), (reopening 10, 1)]
  expectState "unsafe raises the version" s (0, 10)
  let s ← scenario "both directions" [(active 1, 1), (active 2, 1), (closing 3, 1), (active 4, 2),
    (active 5, 2), (reopening 6, 1), (active 7, 1), (active 8, 1)]
  expectState "both directions" s (0, 8)
  let s ← scenario "selection alone" [(closing 2, 1), (active 3, 2), (active 4, 2)]
  expectState "selection alone" s (1, 2)
  let s ← scenario "wrong authority" [(closing 2, 1), (reopening 3 (off 0 2), 2),
    (reopening 3 (off 0 3), 2), (reopening 3, 1)]
  expectState "wrong authority" s (0, 3)
  let s ← scenario "wrong report version" [(closing 2, 1), (reopening 3 (off 1 2), 2)]
  expectState "wrong report version" s (1, 2)
  for i in [2, 3, 4, 5] do
    let s ← scenario s!"selection obligation {i}" [(closing 2, 1), (reopening 3 (off i 2), 2),
      (reopening 3, 1)]
    expectState s!"selection obligation {i}" s (0, 3)
  let s ← scenario "unresolved factors" [(closing 2, 1), (reopening 3 (off 6 3), 2),
    (reopening 3 (off 6 4), 2), (reopening 3 (off 6 5), 2), (reopening 3 (off 6 2), 2)]
  expectState "unresolved factors" s (1, 2)
  let s ← scenario "stale replay" [(closing 2, 1), (reopening 3, 1), (reopening 3, 2),
    (reopening 4, 2), (closing 4, 1), (reopening 3, 2), (reopening 5, 1)]
  expectState "stale replay" s (0, 5)
  let s ← scenario "good opening" [(closing 2, 1), (reopening 3, 1), (active 4, 1)]
  expectState "good opening" s (0, 4)
  let s ← scenario "same version, newer retry" [(active 5, 1), (closing 5, 1), (reopening 5, 2),
    (reopening 6, 1)]
  expectState "same version, newer retry" s (0, 6)
  let s ← scenario "malformed while closed" [(closing 2, 1), (reopening 3 (off 6 6), 0),
    (reopening 3 (off 0 0), 0), (⟨5, 3, met⟩, 0), (⟨0, 3, met⟩, 0), (active 3, 2),
    (reopening 3, 1)]
  expectState "malformed while closed" s (0, 3)
  let s ← scenario "malformed unread findings" [(closing 2, 1), (⟨1, 3, off 3 6⟩, 0),
    (⟨2, 3, off 5 0⟩, 0), (⟨3, 3, off 1 top⟩, 0), (reopening 3, 1)]
  expectState "malformed unread findings" s (0, 3)
  let s ← scenario "top version" [(closing top, 1), (reopening top, 2), (active 0, 2)]
  expectState "top version" s (1, top)
  let s ← scenario "below the top" [(active (top - 1), 1), (closing 0, 1), (reopening top, 1)]
  expectState "below the top" s (0, top)
  let s ← scenario "version 0" [(closing 0, 1), (reopening 0, 2), (reopening 1, 1)]
  expectState "version 0" s (0, 1)

/-! Complete evidence through FacilityPlan's calls. -/

/-- The words of FacilityPlan's calls for one opening: the actor, the airport, runway, change
number, and action that the report claims, the selection's words, and the factor calls. -/
structure Evidence where
  actor : UInt64
  claimed : UInt64 × UInt64 × UInt64 × UInt64
  selection : List UInt64
  factors : List (UInt64 × UInt64 × UInt64)

/-- The seven finding words from FacilityPlan's calls for the opening of `airport` and `runway`
at `version`, with the host's factor word: 0 when a factor call is malformed, 1 when every factor
call returns 1, and 2 otherwise. -/
def findingsOf (airport runway version : UInt64) (e : Evidence) : List UInt64 :=
  let (a, r, n, x) := e.claimed
  match e.selection with
  | [s, d, af, co, cp, wf, cm] =>
    let sel := Demos.ATC.FacilityPlan.selection 0 s d af co cp wf cm
    let codes := e.factors.map fun (x : UInt64 × UInt64 × UInt64) =>
      (Demos.ATC.FacilityPlan.factor 0 x.1 x.2.1 x.2.2).a
    [(Demos.ATC.FacilityPlan.authority 0 e.actor).a,
      (Demos.ATC.FacilityPlan.report 0 airport runway version 1 a r n x).a, sel.a, sel.b, sel.c,
      sel.d, if codes.any (· == 0) then 0 else if codes.all (· == 1) then 1 else 2]
  | _ => []

/-- The report matches when it claims the opening of the same airport and runway at the
proposal's version. -/
def reportPolicy (airport runway version : UInt64) (e : Evidence) : UInt64 :=
  if e.claimed == (airport, runway, version, 1) then 1 else 2

def good : Evidence := ⟨1, (10, 4, 7, 1), [1, 0, 0, 0, 0, 0, 1], [(1, 1, 1)]⟩

def evidenceScenario : IO Unit := do
  for e in [good, { good with claimed := (10, 4, 6, 1) }, { good with claimed := (11, 4, 7, 1) },
      { good with claimed := (10, 5, 7, 1) }, { good with claimed := (10, 4, 7, 2) }] do
    let f := findingsOf 10 4 7 e
    require (f[1]! == reportPolicy 10 4 7 e) s!"report {e.claimed}: {f[1]!}"
  let s ← scenario "evidence" [(closing 6, 1),
    (reopening 7 (findingsOf 10 4 7 { good with claimed := (10, 4, 6, 1) }), 2),
    (reopening 7 (findingsOf 10 4 7 { good with claimed := (10, 4, 7, 2) }), 2),
    (reopening 7 (findingsOf 10 4 7 { good with actor := 3 }), 2),
    (reopening 7 (findingsOf 10 4 7 { good with factors := [(1, 1, 0)] }), 2),
    (reopening 7 (findingsOf 10 4 7 { good with factors := [(9, 1, 1)] }), 0),
    (reopening 7 (findingsOf 10 4 7 good), 1)]
  expectState "evidence" s (0, 7)

/-! Sweeps. -/

def versions : List (UInt64 × UInt64) :=
  [(0, 0), (0, 1), (1, 0), (5, 5), (5, 6), (6, 5), (top - 1, top), (top, top), (top, 0)]

/-- All findings 1, all 5, and each position alone at 2 to 5. -/
def findingSets : List (List UInt64) :=
  met :: [5, 5, 5, 5, 5, 5, 5] :: (List.range 7).flatMap fun i => [2, 3, 4, 5].map (off i)

def sweepValid : IO Unit := do
  for closed in [0, 1] do
    for k in [1, 2, 3, 4] do
      for (v, p) in versions do
        for f in findingSets do
          let r ← call closed v ⟨k, p, f⟩
          require (r.code != 0) s!"valid call {closed} {v} {k} {p} {f}: code 0"

/-- In each position, words above and below its range, with the other words valid: the closure
word, the kind, and each finding for every kind, including findings that the kind does not
read. -/
def sweepMalformed : IO Unit := do
  for w in [2, 3, 4294967296, 9223372036854775808, top] do
    for k in [1, 2, 3, 4] do
      let r ← call w 5 ⟨k, 6, met⟩
      require (r == ⟨0, w, 5⟩) s!"closure word {w}: {repr r}"
  for closed in [0, 1] do
    for w in [0, 5, 6, 4294967296, top] do
      let r ← call closed 5 ⟨w, 6, met⟩
      require (r == ⟨0, closed, 5⟩) s!"kind {w}: {repr r}"
    for k in [1, 2, 3, 4] do
      for i in List.range 7 do
        for w in [0, 6, 4294967296, 9223372036854775808, top] do
          let r ← call closed top ⟨k, top - 1, off i w⟩
          require (r == ⟨0, closed, top⟩) s!"finding {i} word {w} kind {k}: {repr r}"

/-- Each kind at versions 1 and 2, and a reopening with a failed authority at both versions. -/
def alphabet : List Call :=
  [closing 1, closing 2, nonactive 1, nonactive 2, active 1, active 2, reopening 1, reopening 2,
    reopening 1 (off 0 2), reopening 2 (off 0 2)]

def sequences : Nat → List (List Call)
  | 0 => [[]]
  | n + 1 => (sequences n).flatMap fun l => alphabet.map fun c => l ++ [c]

/-- Folds the calls from the empty state and compares each reply with the policy. -/
def history (print : Bool) (l : List Call) : IO Unit := do
  let mut h : History := []
  let mut s : UInt64 × UInt64 := (0, 0)
  for c in l do
    let r := callStep s.1 s.2 c
    if print then IO.println (line ([s.1, s.2] ++ c.words) r)
    let (expected, h') := policy h c
    require (r == expected) s!"history {l.map Call.words}: {repr r}, policy {repr expected}"
    h := h'
    s := (r.closed, r.version)

def sweepHistories : IO Unit := do
  for n in [1, 2, 3] do
    for l in sequences n do
      history true l
  for l in sequences 4 do
    history false l

def cases : IO Unit := do
  scenarios
  evidenceScenario
  sweepValid
  sweepMalformed
  sweepHistories

end TestSupport.ATC.Reopening
