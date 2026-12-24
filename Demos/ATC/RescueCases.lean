module

public import Demos.ATC.RescueProof

@[expose] public section

/-! Cases of rescue and firefighting coverage.  Each case states the outcome of the specification
and the words that the export functions return for one record, so that a wrong specification and
a wrong program both fail.  Most cases falsify a tempting weaker reading of 14 CFR 139.319, which
the case's documentation names together with the outcome that the weaker reading would give.  The
kernel checks every case. -/

namespace Demos.ATC.Rescue.Cases

open Demos.ATC.Rescue Demos.ATC.Rescue.Words

/-! ## The operational record -/

/-- The reply of the words to the item `x` after the items `pre`. -/
def capWord (pre : List Change) (x : Change) : UInt64 :=
  (capability (conditionsRun pre) x.words.1 x.words.2.1 x.words.2.2.1 x.words.2.2.2).2

def allFour (e : Evidence) : List Change :=
  [.condition .procedures .established, .condition .recall .established,
    .condition .published .established, .condition .informed e]

/-- A reduction to the group of the longest aircraft, Index B for a required Index D, without the
direct notice to local air carriers.  The reading that the aircraft's length alone permits the
reduction gives met. -/
theorem reduction_needs_conditions :
    Operation (some 4) (some 2) (some 2) (ready (allFour .absent)) .failed ∧
      capWord (allFour .absent) (.operation (some 4) (some 2) (some 2)) = 2 := by
  decide +kernel

/-- The same reduction with every condition of (d) established is met. -/
theorem reduction_with_conditions :
    Operation (some 4) (some 2) (some 2) (ready (allFour .established)) .met ∧
      capWord (allFour .established) (.operation (some 4) (some 2) (some 2)) = 1 := by
  decide +kernel

/-- After a permitted reduction, an operation with a longer aircraft, group C, at the provided
Index B fails.  The reading that an earlier reduction lowers the Index for later operations gives
met. -/
theorem no_blanket_downgrade :
    let pre := allFour .established ++ [.operation (some 4) (some 2) (some 2)]
    Operation (some 4) (some 3) (some 2) (ready pre) .failed ∧
      capWord pre (.operation (some 4) (some 3) (some 2)) = 2 := by
  decide +kernel

/-- An unknown condition of (d) leaves a reduction unknown.  Reading unknown evidence as
established gives met, and reading it as absent gives failed. -/
theorem unknown_condition :
    Operation (some 4) (some 2) (some 2) (ready (allFour .unknown)) .unknown ∧
      capWord (allFour .unknown) (.operation (some 4) (some 2) (some 2)) = 4 := by
  decide +kernel

/-- The latest evidence of a condition is in force: a recall system later shown absent defeats the
reduction.  Reading the earliest evidence, or any established evidence, gives met. -/
theorem latest_evidence :
    let pre := allFour .established ++ [.condition .recall .absent]
    Ready pre .failed ∧ Operation (some 4) (some 2) (some 2) (ready pre) .failed ∧
      capWord (allFour .established) (.condition .recall .absent) = 2 ∧
      capWord pre (.operation (some 4) (some 2) (some 2)) = 2 := by
  decide +kernel

/-- An unknown required Index with the provided Index E is met, since every value is covered, and
with the provided Index C and the conditions absent it is unknown. -/
theorem unknown_required :
    Operation none (some 2) (some 5) (ready []) .met ∧
      capWord [] (.operation none (some 2) (some 5)) = 1 ∧
      Operation none (some 2) (some 3) (ready (allFour .absent)) .unknown ∧
      capWord (allFour .absent) (.operation none (some 2) (some 3)) = 4 := by
  decide +kernel

/-- An emergency during a period of air carrier operations with the required equipment and
unknown personnel is unknown, without the equipment it fails, and outside the period it is met
whatever the response. -/
theorem emergencies :
    Emergency (some true) (some true) none .unknown ∧
      capWord [] (.emergency (some true) (some true) none) = 4 ∧
      Emergency (some true) (some false) (some true) .failed ∧
      capWord [] (.emergency (some true) (some false) (some true)) = 2 ∧
      Emergency (some false) (some false) (some false) .met ∧
      capWord [] (.emergency (some false) (some false) (some false)) = 1 := by
  decide +kernel

/-- An unknown provided Index may stand for capability below Index A, so an operation that requires
Index A is unknown, not met; capability known to be below Index A fails it.  Reading an unknown
provided Index as at least Index A gives met. -/
theorem unknown_provided :
    Operation (some 1) (some 1) none (ready []) .unknown ∧
      capWord [] (.operation (some 1) (some 1) none) = 4 ∧
      Operation (some 1) (some 1) (some 0) (ready []) .failed ∧
      capWord [] (.operation (some 1) (some 1) (some 0)) = 2 ∧
      Operation (some 1) (some 1) (some 1) (ready []) .met ∧
      capWord [] (.operation (some 1) (some 1) (some 1)) = 1 := by
  decide +kernel

/-! ## The record of one loss -/

/-- The three outcome words after a record: response, restoration, and restriction. -/
def lossFind (rs : List (Lapse × UInt64)) : UInt64 × UInt64 × UInt64 := (lossWords rs).2.2.2.2

def lossOutcomes (rs : List (Lapse × UInt64)) (r s q : Outcome) : Prop :=
  Response rs r ∧ Restoration rs s ∧ Restriction rs q

instance (rs : List (Lapse × UInt64)) (r s q : Outcome) : Decidable (lossOutcomes rs r s q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A notice to the Regional Airports Division Manager without a notice to the air carriers.  The
reading that either notice answers the duty gives met. -/
theorem regional_only :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.regional, 1200), (.due, 1800)]
    lossOutcomes rs .failed .pending .pending ∧ lossFind rs = (2, 3, 3) := by
  decide +kernel

/-- A notice to each air carrier without the notice to the Regional Airports Division Manager. -/
theorem carriers_only :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.carriers true, 1200), (.due, 1800)]
    lossOutcomes rs .failed .pending .pending ∧ lossFind rs = (2, 3, 3) := by
  decide +kernel

/-- Notices to the Manager and to air carriers that the host cannot show to be each carrier using
the airport leave the duty unknown.  The reading that a notice to some carriers suffices gives
met. -/
theorem some_carriers :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.regional, 1200), (.carriers false, 1300),
      (.due, 1800)]
    lossOutcomes rs .unknown .pending .pending ∧ lossFind rs = (4, 3, 3) := by
  decide +kernel

/-- Both notices while a replacement was immediately available, without the replacement.  The
reading that the notices answer the duty in any case gives met. -/
theorem available_not_replaced :
    let rs := [(.lost, 1000), (.available, 1100), (.regional, 1200), (.carriers true, 1300),
      (.due, 1800)]
    lossOutcomes rs .failed .pending .pending ∧ lossFind rs = (2, 3, 3) := by
  decide +kernel

/-- Both notices when no replacement was immediately available answer the duty before the
boundary, and the restoration stays pending. -/
theorem notices_answer :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.regional, 1200), (.carriers true, 1300)]
    lossOutcomes rs .met .pending .pending ∧ lossFind rs = (1, 3, 3) := by
  decide +kernel

/-- The boundary passes without replacement or notice, and the restoration comes later within 48
hours.  The duty stays failed: a later restoration does not repair it.  The reading that the
48 hours grant time for the response gives met. -/
theorem late_restoration :
    let rs := [(.lost, 1000), (.due, 1600), (.restored, 5000)]
    lossOutcomes rs .failed .met .met ∧ lossFind rs = (2, 1, 1) := by
  decide +kernel

/-- Restoration at 48 hours exactly is within the window.  The record has no boundary event, so it
asserts that the time for immediate replacement had not passed, and the restoration answers the
duty.  One second later the window has closed, so the restoration is failed, and the duty,
unanswered when the window closed, is failed too.  The reading that a restoration answers the
duty whenever it comes gives met. -/
theorem window_inclusive :
    lossOutcomes [(.lost, 1000), (.restored, 173800)] .met .met .met ∧
      lossFind [(.lost, 1000), (.restored, 173800)] = (1, 1, 1) ∧
      lossOutcomes [(.lost, 1000), (.restored, 173801)] .failed .failed .met ∧
      lossFind [(.lost, 1000), (.restored, 173801)] = (2, 2, 1) := by
  decide +kernel

/-- Without a boundary event, the close of the window passes the boundary of immediate
replacement or notice, so the duty does not stay pending.  The reading that the duty waits for the
host's boundary event gives pending. -/
theorem response_bounded :
    lossOutcomes [(.lost, 1000), (.clock, 500000)] .failed .failed .pending ∧
      lossFind [(.lost, 1000), (.clock, 500000)] = (2, 2, 3) := by
  decide +kernel

/-- Notices after the boundary do not answer the duty.  The reading that notices count whenever
they come gives met. -/
theorem late_notices :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.due, 1800), (.regional, 1900),
      (.carriers true, 2000)]
    lossOutcomes rs .failed .pending .pending ∧ lossFind rs = (2, 3, 3) := by
  decide +kernel

/-- A record that ends before the window closes leaves the restoration pending; a clock
observation after the window shows it failed.  Reading the absence of a restoration as a failure
before the record covers the window gives failed early. -/
theorem window_coverage :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.regional, 1200), (.carriers true, 1300),
      (.clock, 170000)]
    lossOutcomes rs .met .pending .pending ∧ lossFind rs = (1, 3, 3) ∧
      lossOutcomes (rs ++ [(.clock, 173801)]) .met .failed .pending ∧
      lossFind (rs ++ [(.clock, 173801)]) = (1, 2, 3) := by
  decide +kernel

/-- Operations after the window without restoration or authorization: compatible operations leave
the restriction pending, one of unknown compatibility makes it unknown, and an incompatible one
fails it.  An incompatible operation before the window closes is no finding of the restriction,
whose period starts when the window closes. -/
theorem restriction :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.regional, 1200), (.carriers true, 1300),
      (.operation (some false), 2000), (.operation (some true), 180000)]
    lossOutcomes rs .met .failed .pending ∧ lossFind rs = (1, 2, 3) ∧
      lossOutcomes (rs ++ [(.operation none, 180100)]) .met .failed .unknown ∧
      lossFind (rs ++ [(.operation none, 180100)]) = (1, 2, 4) ∧
      lossOutcomes (rs ++ [(.operation none, 180100), (.operation (some false), 180200)])
        .met .failed .failed ∧
      lossFind (rs ++ [(.operation none, 180100), (.operation (some false), 180200)]) =
        (1, 2, 2) := by
  decide +kernel

/-- An operation at 48 hours exactly is before the window closes, so it is no finding of the
restriction, and an incompatible operation one second later fails it.  The reading that the
window excludes its last second gives failed at 48 hours. -/
theorem restriction_boundary :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.regional, 1200), (.carriers true, 1300),
      (.operation (some false), 173800)]
    lossOutcomes rs .met .pending .pending ∧ lossFind rs = (1, 3, 3) ∧
      lossOutcomes (rs ++ [(.operation (some false), 173801)]) .met .failed .failed ∧
      lossFind (rs ++ [(.operation (some false), 173801)]) = (1, 2, 2) := by
  decide +kernel

/-- A failed restriction stays failed after a later restoration or authorization.  The reading
that a later restoration repairs the restriction gives met. -/
theorem restriction_stays :
    let rs := [(.lost, 1000), (.operation (some false), 180000)]
    lossOutcomes (rs ++ [(.restored, 190000)]) .failed .failed .failed ∧
      lossFind (rs ++ [(.restored, 190000)]) = (2, 2, 2) ∧
      lossOutcomes (rs ++ [(.authorized, 190000)]) .failed .failed .failed ∧
      lossFind (rs ++ [(.authorized, 190000)]) = (2, 2, 2) := by
  decide +kernel

/-- An authorization by the Administrator before the operations ends the restriction, which is
met.  The restoration is still failed. -/
theorem authorized :
    let rs := [(.lost, 1000), (.unavailable, 1100), (.regional, 1200), (.carriers true, 1300),
      (.authorized, 100000), (.operation (some false), 180000)]
    lossOutcomes rs .met .failed .met ∧ lossFind rs = (1, 2, 1) := by
  decide +kernel

/-- Two losses at once have two records.  The restoration of one leaves the other's window
running, so the second fails after 48 hours.  A single record for both, which would let the first
restoration mask the second loss, is inconsistent, since it holds two losses. -/
theorem simultaneous :
    let first := [(Lapse.lost, 1000), (.restored, 2000), (.clock, 174000)]
    let second := [(Lapse.lost, 1000), (.unavailable, 1100), (.regional, 1200),
      (.carriers true, 1300), (.clock, 174000)]
    let merged := [(Lapse.lost, 1000), (.lost, 1000), (.unavailable, 1100), (.regional, 1200),
      (.carriers true, 1300), (.restored, 2000), (.clock, 174000)]
    lossOutcomes first .met .met .met ∧ lossFind first = (1, 1, 1) ∧
      lossOutcomes second .met .failed .pending ∧ lossFind second = (1, 2, 3) ∧
      lossOutcomes merged .inconsistent .inconsistent .inconsistent ∧
      lossFind merged = (5, 5, 5) := by
  decide +kernel

/-- Contradictory records: a second loss in one record, a decreasing time, and an event before the
loss make every finding inconsistent.  Both availability findings make only the response
inconsistent, since the restoration and the restriction do not depend on availability. -/
theorem contradictions :
    lossOutcomes [(.lost, 1000), (.lost, 1100)] .inconsistent .inconsistent .inconsistent ∧
      lossFind [(.lost, 1000), (.lost, 1100)] = (5, 5, 5) ∧
      lossOutcomes [(.lost, 1000), (.regional, 900)] .inconsistent .inconsistent .inconsistent ∧
      lossFind [(.lost, 1000), (.regional, 900)] = (5, 5, 5) ∧
      lossOutcomes [(.lost, 1000), (.available, 1100), (.unavailable, 1200)]
        .inconsistent .pending .pending ∧
      lossFind [(.lost, 1000), (.available, 1100), (.unavailable, 1200)] = (5, 3, 3) ∧
      lossOutcomes [(.lost, 1000), (.operation (some false), 180000), (.available, 180100),
        (.unavailable, 180200)] .inconsistent .failed .failed ∧
      lossFind [(.lost, 1000), (.operation (some false), 180000), (.available, 180100),
        (.unavailable, 180200)] = (5, 2, 2) ∧
      lossOutcomes [(.regional, 900), (.lost, 1000)] .inconsistent .inconsistent .inconsistent ∧
      lossFind [(.regional, 900), (.lost, 1000)] = (5, 5, 5) := by
  decide +kernel

/-! ## Demonstrations -/

/-- The verdict word after a record for a roster, with the complete word of `complete`. -/
def demoWord (rs : List (Drill UInt64 × UInt64)) (roster : List UInt64) (complete : Bool) :
    UInt64 :=
  verdict (tallyWords roster rs).1 (tallyWords roster rs).2.1 (tallyWords roster rs).2.2
    (if complete then 1 else 0)

/-- The required vehicles 11 and 12. -/
def roster : List UInt64 := [11, 12]

def arrive (k : UInt64) (t : UInt64) : Drill UInt64 × UInt64 := (.arrive (some k), t)
def apply (k : UInt64) (t : UInt64) : Drill UInt64 × UInt64 := (.apply (some k), t)

/-- Both vehicles reach the point in time but begin application late.  The reading that the
arrival meets the times gives met. -/
theorem late_application :
    let rs := [(.alarm, 0), arrive 11 60, arrive 12 70, apply 11 200, apply 12 230, (.clock, 300)]
    Demo rs roster true .failed ∧ demoWord rs roster true = 2 := by
  decide +kernel

/-- The vehicle 11 applies within 3 minutes and again after 4; the first application after its
arrival counts.  The reading that its last application counts gives failed. -/
theorem duplicate_application :
    let rs := [(.alarm, 0), arrive 11 60, arrive 12 100, apply 11 170, apply 12 230, apply 11 250,
      (.clock, 300)]
    Demo rs roster true .met ∧ demoWord rs roster true = 1 := by
  decide +kernel

/-- The vehicle 11 arrives, applies within 3 minutes, arrives again, and applies again after 4
minutes.  Its first application after its first arrival counts.  The reading that the application
after its latest arrival counts gives failed. -/
theorem duplicate_arrival :
    let rs := [(.alarm, 0), arrive 11 30, arrive 12 60, apply 11 100, arrive 11 200, apply 12 220,
      apply 11 260, (.clock, 300)]
    Demo rs roster true .met ∧ demoWord rs roster true = 1 := by
  decide +kernel

/-- A vehicle outside the roster arrives and applies within 3 minutes, and the listed vehicles
only within 4.  The reading that any vehicle counts gives met. -/
theorem extra_vehicle :
    let rs := [(.alarm, 0), arrive 13 20, apply 13 50, arrive 11 100, arrive 12 110, apply 11 200,
      apply 12 230, (.clock, 300)]
    Demo rs roster true .failed ∧ demoWord rs roster true = 2 := by
  decide +kernel

/-- The listed vehicle 12 never arrives.  The reading that only the vehicles that arrived count
gives met. -/
theorem missing_vehicle :
    let rs := [(.alarm, 0), arrive 11 60, apply 11 100, (.clock, 300)]
    Demo rs roster true .failed ∧ demoWord rs roster true = 2 := by
  decide +kernel

/-- The vehicle 12 applies without arriving, after the vehicle 11 arrived.  One vehicle's arrival
does not stand for another's, so the record is inconsistent. -/
theorem substitution :
    let rs := [(.alarm, 0), arrive 11 60, apply 12 100, apply 11 120, (.clock, 300)]
    Demo rs roster true .inconsistent ∧ demoWord rs roster true = 5 := by
  decide +kernel

/-- The bounds are inclusive: applications at 180 and 240 seconds meet the times, and one second
later each fails. -/
theorem boundaries :
    Demo [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 180, apply 12 240, (.clock, 300)]
        roster true .met ∧
      demoWord [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 180, apply 12 240,
        (.clock, 300)] roster true = 1 ∧
      Demo [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 181, apply 12 240, (.clock, 300)]
        roster true .failed ∧
      demoWord [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 181, apply 12 240,
        (.clock, 300)] roster true = 2 ∧
      Demo [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 180, apply 12 241, (.clock, 300)]
        roster true .failed ∧
      demoWord [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 180, apply 12 241,
        (.clock, 300)] roster true = 2 := by
  decide +kernel

/-- A failed demonstration followed by an alarm and a demonstration that meets the times: the
demonstration in progress is met.  An arrival does not carry over an alarm: the vehicle 12, which
arrived in the first demonstration and applies in the second without arriving again, makes the
second inconsistent.  The reading that the arrival carries over gives met. -/
theorem following_alarm :
    Demo [(.alarm, 0), arrive 11 60, apply 11 200, (.clock, 300), (.alarm, 1000),
        arrive 11 1060, arrive 12 1070, apply 11 1100, apply 12 1200, (.clock, 1300)]
        roster true .met ∧
      demoWord [(.alarm, 0), arrive 11 60, apply 11 200, (.clock, 300), (.alarm, 1000),
        arrive 11 1060, arrive 12 1070, apply 11 1100, apply 12 1200, (.clock, 1300)]
        roster true = 1 ∧
      Demo [(.alarm, 0), arrive 12 60, (.clock, 300), (.alarm, 1000), arrive 11 1060,
        apply 11 1100, apply 12 1200, (.clock, 1300)] roster true .inconsistent ∧
      demoWord [(.alarm, 0), arrive 12 60, (.clock, 300), (.alarm, 1000), arrive 11 1060,
        apply 11 1100, apply 12 1200, (.clock, 1300)] roster true = 5 := by
  decide +kernel

/-- An empty roster gives unknown, not met. -/
theorem empty_roster :
    let rs := [(.alarm, 0), arrive 11 60, apply 11 100, (.clock, 300)]
    Demo rs [] true .unknown ∧ demoWord rs [] true = 4 := by
  decide +kernel

/-- Every listed vehicle meets the times, but the roster is not known to be complete: unknown
after 4 minutes and pending before. -/
theorem incomplete_roster :
    let rs := [(.alarm, 0), arrive 11 60, arrive 12 60, apply 11 100, apply 12 200]
    Demo rs roster false .pending ∧ demoWord rs roster false = 3 ∧
      Demo (rs ++ [(.clock, 300)]) roster false .unknown ∧
      demoWord (rs ++ [(.clock, 300)]) roster false = 4 := by
  decide +kernel

/-- The vehicle 12 has no arrival, but an unidentified vehicle arrives and applies within 4
minutes, so the vehicle 12 may have met them.  The reading that an unrecorded identity is a missed
time gives failed. -/
theorem unidentified :
    let rs := [(.alarm, 0), arrive 11 60, apply 11 100, (.arrive none, 150), (.apply none, 200),
      (.clock, 300)]
    Demo rs roster true .unknown ∧ demoWord rs roster true = 4 := by
  decide +kernel

/-- An unidentified arrival after 4 minutes cannot be that of the vehicle 12 within them, so the
vehicle 12 is known to have missed 4 minutes.  The reading that any unidentified event leaves a
missing vehicle unknown gives unknown. -/
theorem late_unidentified :
    let rs := [(.alarm, 0), arrive 11 60, apply 11 100, (.clock, 300), (.arrive none, 400)]
    Demo rs roster true .failed ∧ demoWord rs roster true = 2 := by
  decide +kernel

/-- The vehicle 12 has not arrived, and the record has not passed 4 minutes: pending.  Reading the
missing arrival as a failure gives failed. -/
theorem not_elapsed :
    let rs := [(.alarm, 0), arrive 11 60, apply 11 100, (.clock, 200)]
    Demo rs roster true .pending ∧ demoWord rs roster true = 3 := by
  decide +kernel

/-- A decreasing time and an arrival before any alarm make the record inconsistent. -/
theorem drill_contradictions :
    Demo [(.alarm, 0), arrive 11 60, apply 11 50] roster true .inconsistent ∧
      demoWord [(.alarm, 0), arrive 11 60, apply 11 50] roster true = 5 ∧
      Demo [arrive 11 60] roster true .inconsistent ∧ demoWord [arrive 11 60] roster true = 5 := by
  decide +kernel

end Demos.ATC.Rescue.Cases
