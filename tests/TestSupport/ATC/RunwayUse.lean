module

public import Demos.ATC.RunwayUseExport

@[expose] public section

/-! Cases of the runway use module.  Each case calls a word function and compares the reply with
the reply that the predicates of `Demos/ATC/RunwayUseSpec.lean` give, decided on the inputs: 1
when the provision holds, 2 when it fails, and 0 for a malformed word.  Every Boolean vector and
every code of each export is compared, with numbers at their boundaries.  Malformed words appear at
every flag and code position, also where the provision does not read the word, with the first
word out of range, a word whose low 32 bits are valid, and the largest word. -/

namespace TestSupport.ATC.RunwayUse

open Demos.ATC.RunwayUse

def top : UInt64 := 18446744073709551615

/-- A word whose low 32 bits are 1. -/
def high : UInt64 := 4294967297

def badFlags : List UInt64 := [2, high, top]

def bit (b : Bool) : UInt64 := if b then 1 else 0

/-- The reply that a decided predicate gives on valid words. -/
def expect (holds : Bool) : UInt64 := if holds then 1 else 2

def line (name : String) (args : List UInt64) (result : UInt64) : String :=
  let a := " ".intercalate (args.map fun v => s!"i64:{v}")
  s!"atcRunwayUse|{name}|i64|{a}|{result}|0|0"

def run (name : String) (f : List UInt64 → UInt64) (args : List UInt64) (expected : UInt64) :
    IO Unit := do
  let result := f args
  unless result == expected do
    throw <| IO.userError s!"{name} {args}: expected {expected}, got {result}"
  IO.println (line name args expected)

/-- Every word of `bad` at each position of `positions`, the other words those of `base`. -/
def malformed (name : String) (f : List UInt64 → UInt64) (base : List UInt64)
    (positions : List (Nat × List UInt64)) : IO Unit := do
  for (i, ws) in positions do
    for w in ws do
      run name f (base.set i w) 0

def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (vectors n).flatMap fun v => [false :: v, true :: v]

def flagsAt (ps : List Nat) : List (Nat × List UInt64) := ps.map fun i => (i, badFlags)

def combinations : List Combination :=
  [.alone, .otherLocal, .assist, .monitor, .classB, .watch, .nonLocal]
def items : List Item := [.geometry, .weatherTime, .fleetMix, .volume, .visibility]
def changes : List Change := [.effect, .suspension]
def entries : List Entry := [.effect, .suspension, .absent]
def frequencies : List Frequency := [.localControl, .groundControl, .other]
def aids : List Aid := [.closed, .crossing, .vehicle, .holdShort, .lineUp, .landing]

def counts : List UInt64 := [0, 1, 2, 3, high, top]
def ceilings : List UInt64 := [0, 799, 800, 801, top]
def visibilities : List UInt64 := [0, 199, 200, 201, top]

/-- Days of submission and of planned implementation: 89, 90, and 91 days apart, reversed, and at
the largest days. -/
def days : List (UInt64 × UInt64) :=
  [(0, 0), (0, 89), (0, 90), (0, 91), (10, 99), (10, 100), (11, 100), (100, 10),
    (top - 90, top), (top - 89, top), (top, 89), (top, top), (0, top)]

def positions : IO Unit := do
  let f := fun a : List UInt64 => combination a[0]! a[1]! a[2]!
  for c in combinations do
    for v in vectors 2 do
      run "combination" f [combinationWord c, bit v[0]!, bit v[1]!]
        (expect (decide (LocalPermitted c (v[0]! = true) (v[1]! = true))))
  malformed "combination" f [0, 0, 0] ((0, [7, high, top]) :: flagsAt [1, 2])
  let g := fun a : List UInt64 => supervision a[0]! a[1]!
  for v in vectors 2 do
    run "supervision" g (v.map bit) (expect (decide (StandAlone (v[0]! = true) (v[1]! = true))))
  malformed "supervision" g [1, 0] (flagsAt [0, 1])
  let h := fun a : List UInt64 => simultaneous a[0]! a[1]! a[2]! a[3]!
  for n in counts do
    for v in vectors 3 do
      run "simultaneous" h (n :: v.map bit)
        (expect (decide (Assisted n.toNat (v[0]! = true) (v[1]! = true) (v[2]! = true))))
  malformed "simultaneous" h [2, 1, 0, 0] (flagsAt [1, 2, 3])
  malformed "simultaneous" h [0, 0, 0, 0] (flagsAt [1, 2, 3])

def managers : IO Unit := do
  let f := fun a : List UInt64 => basis a[0]! a[1]! a[2]! a[3]! a[4]!
  for v in vectors 5 do
    run "basis" f (v.map bit) (expect (decide (Basis (v[0]! = true) (v[1]! = true)
      (v[2]! = true) (v[3]! = true) (v[4]! = true))))
  malformed "basis" f [1, 1, 1, 1, 1] (flagsAt [0, 1, 2, 3, 4])
  let g := fun a : List UInt64 => landing a[0]! a[1]! a[2]! a[3]!
  for v in vectors 2 do
    for c in ceilings do
      for w in visibilities do
        run "landing" g [bit v[0]!, bit v[1]!, c, w]
          (expect (decide (LandingConditions (v[0]! = true) (v[1]! = true) c.toNat w.toNat)))
  malformed "landing" g [1, 1, 800, 200] (flagsAt [0, 1])
  malformed "landing" g [0, 0, 0, 0] (flagsAt [0, 1])
  let h := fun a : List UInt64 => directiveItem a[0]! a[1]! a[2]!
  for x in items do
    for v in vectors 2 do
      run "directiveItem" h [itemWord x, bit v[0]!, bit v[1]!]
        (expect (decide (ItemCovered (v[0]! = true) (v[1]! = true))))
  malformed "directiveItem" h [0, 0, 0] ((0, [5, high, top]) :: flagsAt [1, 2])
  let k := fun a : List UInt64 => osReview a[0]! a[1]! a[2]!
  for v in vectors 3 do
    run "osReview" k (v.map bit)
      (expect (decide (SupervisorReview (v[0]! = true) (v[1]! = true) (v[2]! = true))))
  malformed "osReview" k [1, 1, 1] (flagsAt [0, 1, 2])

def nights : IO Unit := do
  let f := fun a : List UInt64 => nightIntersection a[0]! a[1]! a[2]! a[3]!
  for v in vectors 4 do
    run "nightIntersection" f (v.map bit) (expect (decide (NightIntersection (v[0]! = true)
      (v[1]! = true) (v[2]! = true) (v[3]! = true))))
  malformed "nightIntersection" f [0, 0, 0, 0] (flagsAt [0, 1, 2, 3])
  let g := fun a : List UInt64 => dailyEntry a[0]! a[1]!
  for c in changes do
    for e in entries do
      run "dailyEntry" g [changeWord c, entryWord e] (expect (decide (DailyEntry c e)))
  malformed "dailyEntry" g [0, 0] [(0, [2, high, top]), (1, [3, high, top])]
  let h := fun a : List UInt64 => submission a[0]! a[1]! a[2]! a[3]!
  for v in vectors 2 do
    for (d, i) in days do
      run "submission" h [bit v[0]!, bit v[1]!, d, i]
        (expect (decide (Submitted (v[0]! = true) (v[1]! = true) d.toNat i.toNat)))
  malformed "submission" h [1, 1, 0, 90] (flagsAt [0, 1])
  let k := fun a : List UInt64 => changeNotice a[0]! a[1]!
  for v in vectors 2 do
    run "changeNotice" k (v.map bit)
      (expect (decide (ChangesNotified (v[0]! = true) (v[1]! = true))))
  malformed "changeNotice" k [0, 0] (flagsAt [0, 1])

def approvals : IO Unit := do
  let f := fun a : List UInt64 => approval a[0]! a[1]! a[2]! a[3]! a[4]!
  for v in vectors 5 do
    run "approval" f (v.map bit) (expect (decide (ApprovalRetained (v[0]! = true) (v[1]! = true)
      (v[2]! = true) (v[3]! = true) (v[4]! = true))))
  malformed "approval" f [1, 1, 1, 1, 1] (flagsAt [0, 1, 2, 3, 4])
  let g := fun a : List UInt64 => annualReview a[0]! a[1]! a[2]! a[3]!
  for v in vectors 4 do
    run "annualReview" g (v.map bit) (expect (decide (AnnualReview (v[0]! = true)
      (v[1]! = true) (v[2]! = true) (v[3]! = true))))
  malformed "annualReview" g [0, 0, 0, 0] (flagsAt [0, 1, 2, 3])

def runways : IO Unit := do
  let f := fun a : List UInt64 => runwayDirective a[0]! a[1]! a[2]! a[3]!
  for v in vectors 4 do
    run "runwayDirective" f (v.map bit) (expect (decide (RunwayDirective (v[0]! = true)
      (v[1]! = true) (v[2]! = true) (v[3]! = true))))
  malformed "runwayDirective" f [1, 1, 1, 1] (flagsAt [0, 1, 2, 3])
  let g := fun a : List UInt64 => authorization a[0]! a[1]! a[2]! a[3]! a[4]!
  for q in frequencies do
    for v in vectors 4 do
      run "authorization" g [bit v[0]!, bit v[1]!, frequencyWord q, bit v[2]!, bit v[3]!]
        (expect (decide (Authorized (v[0]! = true) (v[1]! = true) q (v[2]! = true)
          (v[3]! = true))))
  malformed "authorization" g [1, 0, 0, 0, 0]
    ((2, [3, high, top]) :: flagsAt [0, 1, 3, 4])
  let h := fun a : List UInt64 => memoryAid a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!
  for x in aids do
    for v in vectors 5 do
      run "memoryAid" h (aidWord x :: v.map bit) (expect (decide (AidUse (v[0]! = true)
        (v[1]! = true) (v[2]! = true) (v[3]! = true) (v[4]! = true))))
  malformed "memoryAid" h [0, 1, 1, 0, 0, 0] ((0, [6, high, top]) :: flagsAt [1, 2, 3, 4, 5])

def coordination : IO Unit := do
  let f := fun a : List UInt64 => exception a[0]! a[1]! a[2]! a[3]! a[4]! a[5]!
  for v in vectors 6 do
    run "exception" f (v.map bit) (expect (decide (ExceptionApproved (v[0]! = true)
      (v[1]! = true) (v[2]! = true) (v[3]! = true) (v[4]! = true) (v[5]! = true))))
  malformed "exception" f [1, 1, 1, 1, 1, 0] (flagsAt [0, 1, 2, 3, 4, 5])
  let g := fun a : List UInt64 => coordinator a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]!
  for v in vectors 7 do
    run "coordinator" g (v.map bit) (expect (decide (CoordinatorAuthority (v[0]! = true)
      (v[1]! = true) (v[2]! = true) (v[3]! = true) (v[4]! = true) (v[5]! = true)
      (v[6]! = true))))
  malformed "coordinator" g [1, 0, 0, 1, 1, 1, 0] (flagsAt [0, 1, 2, 3, 4, 5, 6])
  let h := fun a : List UInt64 => performance a[0]! a[1]! a[2]!
  for v in vectors 3 do
    run "performance" h (v.map bit)
      (expect (decide (CoordinatorPerformance (v[0]! = true) (v[1]! = true) (v[2]! = true))))
  malformed "performance" h [1, 0, 0] (flagsAt [0, 1, 2])

def facilities : IO Unit := do
  let f := fun a : List UInt64 => diagrams a[0]! a[1]! a[2]! a[3]!
  for v in vectors 4 do
    run "diagrams" f (v.map bit) (expect (decide (DiagramReview (v[0]! = true)
      (v[1]! = true) (v[2]! = true) (v[3]! = true))))
  malformed "diagrams" f [0, 0, 0, 0] (flagsAt [0, 1, 2, 3])
  let g := fun a : List UInt64 => exitDirective a[0]! a[1]!
  for v in vectors 2 do
    run "exitDirective" g (v.map bit)
      (expect (decide (ExitDirective (v[0]! = true) (v[1]! = true))))
  malformed "exitDirective" g [0, 0] (flagsAt [0, 1])

def cases : IO Unit := do
  positions
  managers
  nights
  approvals
  runways
  coordination
  facilities

end TestSupport.ATC.RunwayUse
