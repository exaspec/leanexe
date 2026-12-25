module

public import Demos.ATC.ConflictSpec
public import Demos.ATC.Vortex

@[expose] public section

namespace Demos.ATC.Conflict

/-- 1 separated in every motion, 2 conflict in every motion, 4 both possible, 5 empty bounds,
0 out of range. -/
def approach (dLo dHi vLo vHi gLo gHi : UInt64) : UInt64 :=
  if dLo ≤ 4294967295 ∧ dHi ≤ 4294967295 ∧ vLo ≤ 4294967295 ∧ vHi ≤ 4294967295 ∧
      gLo ≤ 4294967295 ∧ gHi ≤ 4294967295 then
    if dLo ≤ dHi ∧ vLo ≤ vHi ∧ gLo ≤ gHi then
      if gHi * vHi ≤ dLo then 1
      else if dHi < gLo * vLo then 2 else 4
    else 5
  else 0

/-- A finding is separated, conflict, or undecided.  Any other word counts as unknown. -/
def finding (c : UInt64) : UInt64 :=
  if c = 1 ∨ c = 2 ∨ c = 4 then c else 3

/-- Another reading of the same evidence.  Zero stands for no reading so far. -/
def reading (prior code : UInt64) : UInt64 :=
  if prior = 0 then finding code
  else if finding prior = finding code then finding code
  else if finding prior = 3 ∨ finding code = 3 then 3 else 4

/-- Alert, unknown, undecided, separated, from most to least urgent. -/
def rank (c : UInt64) : UInt64 :=
  if finding c = 2 then 3 else if finding c = 3 then 2 else if finding c = 4 then 1 else 0

/-- An incomplete roster starts as unknown, so the verdict cannot be quiet. -/
def start (complete : UInt64) : UInt64 × UInt64 :=
  if complete = 1 then (1, 0) else (3, 0)

/-- One more pair.  The second word names the first pair at the most urgent level. -/
def gather (worst who code id : UInt64) : UInt64 × UInt64 :=
  if rank worst < rank code then (finding code, id) else (finding worst, who)

/-- The finding for two orders from the finding for each: 5 if a window is empty, 1 if either
order holds, 2 if both fail, 4 otherwise. -/
def orders (e f : UInt64) : UInt64 :=
  if e = 5 ∨ f = 5 then 5 else if e = 1 ∨ f = 1 then 1 else if e = 2 ∧ f = 2 then 2 else 4

/-- Two movements in either order: the first finishes in `[a₀, a₁]` before the second starts in
`[b₀, b₁]`, or the second finishes in `[c₀, c₁]` before the first starts in `[d₀, d₁]`. -/
def either (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : UInt64) : UInt64 :=
  orders (Vortex.elapsed a₀ a₁ b₀ b₁ 0) (Vortex.elapsed c₀ c₁ d₀ d₁ 0)

def Reading.assess : Reading → UInt64
  | .motion b => approach b.dLo b.dHi b.vLo b.vHi b.gLo b.gHi
  | .events s₀ s₁ t₀ t₁ => Vortex.elapsed s₀ s₁ t₀ t₁ 0
  | .either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ => Conflict.either a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁

def Pair.assess (p : Pair) : UInt64 :=
  p.readings.foldl (fun a r => reading a r.assess) 0

/-- The calls the host makes, in order. -/
def verdict (complete : UInt64) (ps : List Pair) : UInt64 × UInt64 :=
  ps.foldl (fun s p => gather s.1 s.2 p.assess p.id) (start complete)

end Demos.ATC.Conflict
