module

public import Demos.ATC.ConvoyProof

@[expose] public section

/-! Kernel tests of the convoy criteria on small records.  Each test states the expected
findings twice: once for the specification, decided through the splits of each record, and once
for the monitor.  Runways A and B are two abstract physical runways of one airport, and keys,
members, and positions are abstract numbers. -/

namespace Demos.ATC.Convoy.Cases

open Fact

def runwayA : Runway := ⟨⟨1⟩, ⟨1⟩⟩
def runwayB : Runway := ⟨⟨1⟩, ⟨2⟩⟩
def runwayC : Runway := ⟨⟨1⟩, ⟨3⟩⟩

/-- The visit with key `k` of member `m` at point 1 of runway `r`, issued by position 1. -/
def bind (k m : Nat) (r : Runway) (predecessor : Bool) : Binding Nat :=
  ⟨⟨k, ⟨⟨r, ⟨1⟩⟩, ⟨m⟩, ⟨1⟩⟩⟩, predecessor⟩

/-- The findings of one visit: known occupancy, the project duty, a conflict at an entry, a
premature crossing instruction, a malformed record, the project unresolved-member criterion, and a
conflict at an entry into the safety area. -/
structure Findings where
  occupies : Bool
  unresolved : Bool
  conflict : Bool
  premature : Bool
  malformed : Bool
  outstanding : Bool
  areaConflict : Bool
  deriving DecidableEq, Repr

def specFindings (b : Binding Nat) (fs : List Fact) : Findings :=
  ⟨decide (Occupies fs), decide (Unresolved b fs), decide (Conflict b.runway b.predecessor fs),
    decide (Premature b.runway b.predecessor fs), decide (Malformed fs),
    decide (Outstanding b fs), decide (AreaConflict b.runway fs)⟩

def monitorFindings (b : Binding Nat) (fs : List Fact) : Findings :=
  let s := run b fs
  ⟨s.occupied || s.site, s.issued.unresolved, s.conflict, s.premature, s.malformed,
    (s.summary b).outstanding, s.areaConflict⟩

/-- The specification and the monitor both give `expected`. -/
def gives (b : Binding Nat) (fs : List Fact) (expected : Findings) : Bool :=
  specFindings b fs == expected && monitorFindings b fs == expected

/-- The reference verdicts and the roster's tally both give `v` and `g` on runway `r`. -/
def decides (r : Runway) (ro : Roster Nat) (v : Verdict) (g : Grant) : Bool :=
  occupancy r ro == v && permits r ro == g && (assess r ro).verdict == v &&
    (assess r ro).grant == g

/-- Findings in the order occupancy, duty, conflict, premature, malformed, outstanding, and
safety-area conflict. -/
def findings (o u c p m out a : Bool) : Findings := ⟨o, u, c, p, m, out, a⟩

def none : Findings := findings false false false false false false false

/-! ## A convoy -/

def lead : Binding Nat := bind 1 11 runwayA false
def follower : Binding Nat := bind 2 12 runwayA false

/-- A group instruction to both members, their entries, and the leader's clear observation and
report.  The follower is still on the runway. -/
def convoy : List (Input Nat) :=
  group [1, 2] (cross runwayA) ++
    [⟨1, readback⟩, ⟨1, entered⟩, ⟨2, entered⟩, ⟨1, clear⟩, ⟨1, completionReport⟩]

/-- The leader's completion leaves the follower occupied and unresolved, and the stream's
interleaving gives each visit the state of its own record. -/
theorem convoy_one_clear :
    gives lead (facts 1 convoy) none ∧
      gives follower (facts 2 convoy) (findings true true false false false true false) ∧
      decides runwayA ⟨[(lead, facts 1 convoy), (follower, facts 2 convoy)], true⟩
        .occupied .blocked ∧
      decides runwayA ⟨[(lead, facts 1 convoy)], true⟩ .free .allowed ∧
      (trace lead convoy == run lead (facts 1 convoy) &&
        trace follower convoy == run follower (facts 2 convoy)) = true := by
  decide +kernel

/-- Following traffic without its own instruction enters in conflict. -/
theorem follower_needs_authority :
    gives follower (facts 2 ([⟨1, cross runwayA⟩, ⟨1, entered⟩, ⟨2, entered⟩] : List (Input Nat)))
      (findings true true true false false true false) := by
  decide +kernel

/-- An instruction after an unauthorized entry does not authorize it. -/
theorem no_retroactive_authority :
    gives follower [entered, cross runwayA] (findings true true true false false true false) := by
  decide +kernel

/-! ## Transit and runway operations -/

def worker : Binding Nat := bind 3 13 runwayA false

/-- A transit is used by its crossing, while runway operations last until their explicit end,
which must name this runway. -/
theorem transit_versus_work :
    gives worker [cross runwayA, entered, clear, entered]
        (findings true true true false false true false) ∧
      gives worker [work runwayA, entered, clear, entered]
        (findings true true false false false true false) ∧
      gives worker [work runwayA, entered, clear, completionReport]
        (findings false false false false false true false) ∧
      gives worker [work runwayA, entered, clear, completionReport, workEnd runwayB]
        (findings false false false false false true false) ∧
      gives worker [work runwayA, entered, clear, completionReport, workEnd runwayA] none ∧
      gives worker [work runwayA, entered, clear, workEnd runwayA, entered]
        (findings true true true false false true false) ∧
      gives worker [work runwayB, entered] (findings true true true false false true false) := by
  decide +kernel

/-! ## Closed runways and agreements -/

theorem closed_runway_agreements :
    gives worker [closed runwayA, loa runwayB, entered]
        (findings true true true false false true false) ∧
      gives worker [closed runwayA, loa runwayA, entered]
        (findings true true false false false true false) ∧
      gives worker [closed runwayA, loa runwayA]
        (findings false false false false false true false) ∧
      gives worker [loa runwayA, entered] (findings true true true false false true false) ∧
      gives worker [closed runwayA, loa runwayA, reopened runwayA, entered]
        (findings true true true false false true false) := by
  decide +kernel

/-- Coverage by current work on intersecting runway B authorizes a crossing of A until a
restriction, the end of the work on B, or a newer determination; the end of other work leaves it,
and it is outstanding until it ends. -/
theorem intersecting_coverage :
    gives worker [cover runwayB, entered] (findings true true false false false true false) ∧
      gives worker [cover runwayB, restrict, entered]
        (findings true true true false false true false) ∧
      gives worker [cover runwayB, workEnd runwayB, entered]
        (findings true true true false false true false) ∧
      gives worker [cover runwayB, workEnd runwayC, entered]
        (findings true true false false false true false) ∧
      gives worker [cover runwayB, cover runwayC, workEnd runwayB, entered]
        (findings true true false false false true false) ∧
      gives worker [cover runwayB, cover runwayC, workEnd runwayC, entered]
        (findings true true true false false true false) ∧
      gives worker [cover runwayB] (findings false false false false false true false) ∧
      gives worker [cover runwayB, workEnd runwayB] none := by
  decide +kernel

/-! ## A route that returns -/

def first : Binding Nat := bind 4 14 runwayA false
def second : Binding Nat := bind 5 14 runwayB true
def back : Binding Nat := bind 6 14 runwayA true

/-- The first crossing completes and reports, and the return to runway A is a new visit.  An
instruction before the crossing of runway B is premature, an entry under it is a conflict, and a
completion report repeated on the new visit without its own clear observation resolves nothing. -/
theorem route_return :
    gives first [cross runwayA, entered, clear, completionReport] none ∧
      gives second [prior, cross runwayB, entered, clear, completionReport] none ∧
      gives back [cross runwayA, entered] (findings true true true true false true false) ∧
      gives back [cross runwayA, prior, entered] (findings true true true true false true false) ∧
      gives back [prior, cross runwayA, entered, completionReport]
        (findings true true false false false true false) ∧
      gives back [prior, cross runwayA, entered, clear, completionReport] none := by
  decide +kernel

/-! ## An emergency -/

def site : Binding Nat := bind 9 0 runwayA false
def intruder : Binding Nat := bind 7 17 runwayA false

def emergency : List (Input Nat) :=
  [⟨9, siteActive⟩, ⟨7, emergencyCall⟩, ⟨7, entered⟩, ⟨7, stopCall⟩]

def resolved : List (Input Nat) :=
  emergency ++ [⟨7, clear⟩, ⟨7, completionReport⟩, ⟨9, siteClosed⟩]

/-- A vehicle enters the runway of an active emergency site without authority, and the stop
transmission and the emergency call are no evidence of clearing.  After the vehicle's clear
observation and report the site alone keeps the runway occupied, with no outstanding member, until
its explicit closure. -/
theorem emergency_stop_and_resolution :
    gives intruder (facts 7 emergency) (findings true true true false false true false) ∧
      decides runwayA ⟨[(site, facts 9 emergency), (intruder, facts 7 emergency)], true⟩
        .occupied .blocked ∧
      decides runwayA ⟨[(site, facts 9 (resolved.dropLast)), (intruder, facts 7 resolved)], true⟩
        .occupied .allowed ∧
      decides runwayA ⟨[(site, facts 9 resolved), (intruder, facts 7 resolved)], true⟩
        .free .allowed ∧
      gives intruder (facts 7 resolved) (findings false false true false false false false) := by
  decide +kernel

/-! ## Stops -/

/-- The stop-short release needs an acknowledged cancellation and no entry, and a stop
transmission ends crossing authority without releasing the duty. -/
theorem stops :
    gives worker [cross runwayA, cancel, acknowledge, stopShort, stopReport] none ∧
      gives worker [cross runwayA, stopCall, stopShort, stopReport]
        (findings false true false false false true false) ∧
      gives worker [cross runwayA, entered, cancel, acknowledge, stopShort, stopReport]
        (findings true true false false false true false) ∧
      gives worker [cross runwayA, stopCall, entered]
        (findings true true true false false true false) ∧
      gives worker [cross runwayA, cancel, entered]
        (findings true true true false false true false) := by
  decide +kernel

/-- A stop instruction leaves an authorization for runway operations and intersecting coverage in
force, since only their explicit end, a restriction, or the end of the covering work ends them. -/
theorem stop_leaves_standing_authority :
    gives worker [work runwayA, stopCall, entered]
        (findings true true false false false true false) ∧
      gives worker [cover runwayB, stopCall, entered]
        (findings true true false false false true false) := by
  decide +kernel

/-! ## The safety area -/

theorem safety_area :
    gives worker [rsaLoa runwayA, radio, rsaEnter] none ∧
      gives worker [rsaLoa runwayA, radio, rsaEnter, radioLost]
        (findings false false false false false true false) ∧
      gives worker [rsaLoa runwayB, radio, rsaEnter]
        (findings false false false false false true true) ∧
      gives worker [rsaLoa runwayA, radio, rsaEnter, rsaExit, radioLost] none ∧
      gives worker [rsaEnter, rsaLoa runwayA, radio]
        (findings false false false false false false true) ∧
      gives worker [rsaLoa runwayA, rsaEnter]
        (findings false false false false false true true) := by
  decide +kernel

/-! ## Rosters -/

/-- Known occupancy and the unresolved-member criterion over small rosters: free and allowed,
occupied and blocked, an unresolved instruction on a runway with no known occupancy, a participant
of another runway that counts for nothing, malformed records with and without a later entry, and
incomplete rosters, the empty one among them. -/
theorem rosters :
    decides runwayA ⟨[], true⟩ .free .allowed ∧
      decides runwayA ⟨[], false⟩ .unknown .unknown ∧
      decides runwayA ⟨[(worker, [cross runwayA])], true⟩ .free .blocked ∧
      decides runwayA ⟨[(worker, [cross runwayA, entered])], false⟩ .occupied .blocked ∧
      decides runwayA ⟨[(bind 3 13 runwayB false, [cross runwayB, entered])], true⟩
        .free .allowed ∧
      decides runwayA ⟨[(worker, [clear])], true⟩ .unknown .unknown ∧
      decides runwayA ⟨[(worker, [clear, entered])], true⟩ .occupied .blocked ∧
      decides runwayA ⟨[(worker, [clear]), (lead, [entered])], true⟩ .occupied .blocked ∧
      decides runwayA ⟨[(worker, [cross runwayA, cancel, acknowledge, stopShort, stopReport])],
        false⟩ .unknown .unknown := by
  decide +kernel

/-! ## A dated record

On March 22, 2026, at LaGuardia, by the preliminary account of NTSB DCA26MA161, pages 3 and 4,
the controller issued a crossing to a group of vehicles, the crew read it back, an arrival crossed
the landing threshold while a vehicle still approached, the vehicle's entry was recorded, and a
stop instruction followed.  The account establishes neither the vehicles of the group, nor their
response, nor whether the vehicle had crossed another runway before.  The roster is therefore
incomplete, the record after the stop instruction has no observation, and both bindings are
evaluated: without a previous runway (`vehicle`) and with one whose crossing is not on record
(`vehicleAfter`).  One vehicle is modeled, as key 1, and the arrival's threshold crossing is the
time at which the roster's criteria are read.  The account makes no finding about cause or
liability. -/

def vehicle : Binding Nat := lead
def vehicleAfter : Binding Nat := bind 1 11 runwayA true

def atThreshold : List (Input Nat) := group [1] (cross runwayA) ++ [⟨1, readback⟩]
def afterStop : List (Input Nat) := atThreshold ++ [⟨1, entered⟩, ⟨1, stopCall⟩]

/-- In both bindings, at the threshold no entry was known, yet the instruction leaves the vehicle
unresolved, and the incomplete roster makes known occupancy unknown.  After the entry the runway is
known occupied whatever the rest of the group did.  Whether the entry was a conflict depends on
the unrecorded route.  A cancellation, its acknowledgment, a verified stop short, and a stop
report after the entry, which the account does not state, would not release the vehicle. -/
theorem dated_record :
    gives vehicle (facts 1 atThreshold) (findings false true false false false true false) ∧
      gives vehicleAfter (facts 1 atThreshold) (findings false true false true false true false) ∧
      decides runwayA ⟨[(vehicle, facts 1 atThreshold)], false⟩ .unknown .blocked ∧
      decides runwayA ⟨[(vehicleAfter, facts 1 atThreshold)], false⟩ .unknown .blocked ∧
      gives vehicle (facts 1 afterStop) (findings true true false false false true false) ∧
      gives vehicleAfter (facts 1 afterStop) (findings true true true true false true false) ∧
      decides runwayA ⟨[(vehicle, facts 1 afterStop)], false⟩ .occupied .blocked ∧
      decides runwayA ⟨[(vehicleAfter, facts 1 afterStop)], false⟩ .occupied .blocked ∧
      gives vehicle (facts 1 afterStop ++ [cancel, acknowledge, stopShort, stopReport])
        (findings true true false false false true false) ∧
      gives vehicleAfter (facts 1 afterStop ++ [cancel, acknowledge, stopShort, stopReport])
        (findings true true true true false true false) := by
  decide +kernel

end Demos.ATC.Convoy.Cases
