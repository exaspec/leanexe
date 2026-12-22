module

public import Demos.ATC.RadarWakeSpec

@[expose] public section

/-! The checks of the radar wake minima: the cells of the two tables as matches over the
categories, with 0 for an empty cell, the interval comparison by word comparisons alone, and one
total function for each assessment. -/

namespace Demos.ATC.RadarWake

open Demos.ATC (WakeClass)

/-! ## The tables -/

def rowA (f : WakeClass) : UInt64 :=
  match f with
  | .A => 0 | .B => 5000 | .C => 6000 | .D => 6000 | .E => 7000 | .F => 7000 | .G => 7000
  | .H => 8000 | .I => 8000

/-- The row of leaders B and D in Table 5-5-1. -/
def rowBD (f : WakeClass) : UInt64 :=
  match f with
  | .A => 0 | .B => 3000 | .C => 4000 | .D => 4000 | .E => 5000 | .F => 5000 | .G => 5000
  | .H => 5000 | .I => 5000

def rowC (f : WakeClass) : UInt64 :=
  match f with
  | .A => 0 | .B => 0 | .C => 0 | .D => 0 | .E => 3500 | .F => 3500 | .G => 3500 | .H => 5000
  | .I => 5000

/-- The row with the only cell at follower I, 4 NM: leader E in both tables and leader F in
Table 5-5-2. -/
def rowI4 (f : WakeClass) : UInt64 :=
  match f with
  | .A => 0 | .B => 0 | .C => 0 | .D => 0 | .E => 0 | .F => 0 | .G => 0 | .H => 0 | .I => 4000

/-- The cell of Table 5-5-1 in milli-NM, 0 for an empty cell. -/
def cell551 (l f : WakeClass) : UInt64 :=
  match l with
  | .A => rowA f | .B => rowBD f | .C => rowC f | .D => rowBD f | .E => rowI4 f | .F => 0
  | .G => 0 | .H => 0 | .I => 0

/-- The cell of Table 5-5-2 in milli-NM, 0 for an empty cell. -/
def cell552 (l f : WakeClass) : UInt64 :=
  match l with
  | .A => rowA f
  | .B => if f == .I then 6000 else rowBD f
  | .C => if f == .I then 6000 else rowC f
  | .D => if f == .H || f == .I then 6000 else rowBD f
  | .E => rowI4 f
  | .F => rowI4 f
  | .G => 0 | .H => 0 | .I => 0

def tableCell (t : Table) (l f : WakeClass) : UInt64 :=
  match t with
  | .directlyBehind => cell551 l f
  | .onApproach => cell552 l f

/-! ## Distances -/

/-- The comparison of the minimum `r` with the bounds of a distance whose currency is `current`:
missing unless current, inconsistent on a conflict or reversed bounds, and otherwise meets,
short, or straddle. -/
def compareBounds (r : UInt64) (current : Fact) (lo hi : UInt64) : Distance :=
  match current with
  | .yes => if hi < lo then .inconsistent else if r ≤ lo then .meets else if hi < r then .short
    else .straddle
  | .no => .missing
  | .unknown => .missing
  | .conflict => .inconsistent

/-- The distance test against a table cell: no requirement for an empty cell. -/
def assessDistance (t : Table) (l f : WakeClass) (current : Fact) (lo hi : UInt64) : Distance :=
  let r := tableCell t l f
  if r == 0 then .none else compareBounds r current lo hi

/-- The NOWGT test: 10 NM when the indication is displayed on either aircraft, no requirement
when it is known to be displayed on neither, and missing or inconsistent otherwise. -/
def assessNowgt (leader follower current : Fact) (lo hi : UInt64) : Distance :=
  if leader == .yes || follower == .yes then compareBounds nowgtMinimum current lo hi
  else if leader == .conflict || follower == .conflict then .inconsistent
  else if leader == .no && follower == .no then .none
  else .missing

/-! ## The on-approach test -/

def assessApproach (behind same parallel : Fact) (gap : UInt64) (over : Fact) : Applicability :=
  if behind == .conflict || same == .conflict || parallel == .conflict || over == .conflict ||
      same == .yes && parallel == .yes then
    .inconsistent
  else if behind == .no || same == .no && (parallel == .no || parallel == .yes && 2500 ≤ gap) then
    .notApplicable
  else if behind == .yes && (same == .yes || parallel == .yes && gap < 2500) then
    (if over == .yes then .applies else if over == .no then .notAtThreshold else .unknown)
  else .unknown

/-! ## Findings -/

/-- The rank of a grade in a combination: failed, then inconsistent, unknown, pending, out of
scope, and met. -/
def Grade.rank : Grade → Nat
  | .met => 0 | .outOfScope => 1 | .pending => 2 | .unknown => 3 | .inconsistent => 4
  | .failed => 5

/-- The worse of two grades: failed, then inconsistent, unknown, pending, out of scope, and met. -/
def Grade.worse (g k : Grade) : Grade :=
  if g == .failed || k == .failed then .failed
  else if g == .inconsistent || k == .inconsistent then .inconsistent
  else if g == .unknown || k == .unknown then .unknown
  else if g == .pending || k == .pending then .pending
  else if g == .outOfScope || k == .outOfScope then .outOfScope
  else .met

/-- A fact that a finding requires to be yes. -/
def factGrade (x : Fact) : Grade :=
  match x with
  | .yes => .met | .no => .failed | .unknown => .unknown | .conflict => .inconsistent

/-- A fact that a finding requires to be no. -/
def absentGrade (x : Fact) : Grade :=
  match x with
  | .yes => .failed | .no => .met | .unknown => .unknown | .conflict => .inconsistent

def Clause.substitutable (c : Clause) : Bool :=
  match c with
  | .f396 => true | .g396 => true | .h396 => true | .i396 => false | .j396 => false
  | .k396 => false | .l396 => false | .m396 => false | .s397 => false | .s398 => false
  | .s399 => false

/-- Separation of at least the cell's minimum established no later than the follower became
airborne: met when established, pending while the follower is not airborne, failed when it became
airborne first. -/
def timingGrade (established airborne : Fact) : Grade :=
  match established with
  | .yes => .met
  | .no =>
    match airborne with
    | .yes => .failed | .no => .pending | .unknown => .unknown | .conflict => .inconsistent
  | .unknown => .unknown
  | .conflict => .inconsistent

/-- The findings of a radar substitution, each separately, and the overall grade. -/
structure Findings where
  overall : Grade
  clause : Grade
  cell : Grade
  method : Grade
  authorization : Grade
  timing : Grade
  deriving DecidableEq, Repr, Inhabited

def assessSubstitution (c : Clause) (l f : WakeClass)
    (method authorized established airborne : Fact) : Findings :=
  let clause := if c.substitutable then Grade.met else Grade.failed
  let cell := if cell551 l f == 0 then Grade.failed else Grade.met
  let m := factGrade method
  let a := factGrade authorized
  let t := timingGrade established airborne
  ⟨clause.worse (cell.worse (m.worse (a.worse t))), clause, cell, m, a, t⟩

def geometryOf (gap : UInt64) : Geometry :=
  if gap < 700 then .single else if gap < 2500 then .procedure else .wide

/-- The parallel procedure for I following E. -/
def assessParallel (l f : WakeClass) (parallel : Fact) (gap : UInt64)
    (caution lateral passBehind : Fact) : Grade :=
  if l == .E && f == .I then
    match parallel with
    | .yes =>
      if geometryOf gap == .procedure then
        (factGrade caution).worse ((factGrade lateral).worse (absentGrade passBehind))
      else .outOfScope
    | .no => .outOfScope
    | .unknown => .unknown
    | .conflict => .inconsistent
  else .outOfScope

/-- A specific hold-for-wake notification to the aircraft `a` on the visit `v`. -/
def isSpecific (a v : UInt64) (n : Note) : Bool :=
  n.kind == .holdForWake && n.aircraft == a && n.visit == v

/-- The notification finding from the hold's necessity, whether a specific notification was
observed at the check, the open opportunity to communicate, and the completeness of the record. -/
def assessNotice (need : Fact) (notified : Bool) (opened complete : Fact) : Grade :=
  match need with
  | .yes =>
    if notified then .met
    else
      match opened with
      | .yes => .pending
      | .no =>
        match complete with
        | .yes => .failed | .no => .unknown | .unknown => .unknown | .conflict => .inconsistent
      | .unknown => .unknown
      | .conflict => .inconsistent
  | .no => .outOfScope
  | .unknown => .unknown
  | .conflict => .inconsistent

end Demos.ATC.RadarWake
