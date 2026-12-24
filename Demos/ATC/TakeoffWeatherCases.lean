module

public import Demos.ATC.TakeoffWeatherProof

@[expose] public section

/-! Cases of the takeoff weather tests.  Each case states the reply of the export functions on
words together with the predicate's value, so that a wrong predicate and a wrong program both
fail.  Most cases falsify a weaker or different reading, which the case's documentation names
with the reply that the reading would give.  The kernel checks every case.

Boolean words are 0 false and 1 true; replies are 1 met (or applies), 2 failed (or does not
apply), 0 for a malformed word, and 6 for a runway visual range without a row of the table. -/

namespace Demos.ATC.TakeoffWeather.Cases

open Demos.ATC.TakeoffWeather Demos.ATC.TakeoffWeather.Words

/-! ## 91.175(f) -/

/-- Part 125 lies in the scope of (f)(1) through (3) and outside that of (f)(4); part 91, a VFR
takeoff under part 121, and a part 135 takeoff from an airport other than a civil one lie outside
both.  The reading that (f)(4) has the scope of (f)(1) gives 1 for part 125 under selector 2. -/
theorem scope_parts :
    scope 1 125 1 1 = 1 ∧ Scope .p125 True True ∧ scope 2 125 1 1 = 2 ∧ ¬Scope4 .p125 True True ∧
      scope 2 129 1 1 = 1 ∧ scope 1 91 1 1 = 2 ∧ scope 2 91 1 1 = 2 ∧ ¬Scope .p91 True True ∧
      scope 1 121 0 1 = 2 ∧ scope 2 121 0 1 = 2 ∧ scope 1 135 1 0 = 2 ∧ scope 2 135 1 0 = 2 ∧
      scope 0 121 1 1 = 0 ∧ scope 3 121 1 1 = 0 ∧ scope 1 120 1 1 = 0 := by
  decide +kernel

/-- (f)(1): where part 97 prescribes minimums, an authorization governs when the weather does not
meet them, and the visibility does not enter: with an authorization the test holds at 0 eighths,
and without an authorization or compliance it fails at 8 and at 80 eighths. -/
theorem prescribed_minima :
    minima 1 0 1 0 2 0 = 1 ∧ Minima True False True False 2 0 ∧ minima 1 0 0 0 2 8 = 2 ∧
      minima 1 0 0 0 2 80 = 2 ∧ ¬Minima True False False False 2 80 ∧ minima 1 1 0 0 2 0 = 1 := by
  decide +kernel

/-- (f)(2): without prescribed minimums a twin-engine airplane needs 8 eighths and a three-engine
airplane or a helicopter 4.  An authorization under (1) leaves (2) in force: the reading that it
removes (2) gives 1 for the twin at 7 eighths with an authorization. -/
theorem default_minima :
    minima 0 0 0 0 2 7 = 2 ∧ minima 0 0 0 0 2 8 = 1 ∧ ¬Minima False False False False 2 7 ∧
      minima 0 0 0 0 3 4 = 1 ∧ minima 0 0 0 0 3 3 = 2 ∧ Minima False False False False 3 4 ∧
      minima 0 0 0 1 2 4 = 1 ∧ minima 0 0 0 1 1 3 = 2 ∧ Minima False False False True 2 4 ∧
      minima 0 0 1 0 2 7 = 2 ∧ ¬Minima False False True False 2 7 ∧ minima 0 1 0 0 1 7 = 2 := by
  decide +kernel

/-- (f)(3): with a published obstacle departure procedure, the procedure or an ATC alternative
meets the test and neither fails it; without one the test holds. -/
theorem departure_cases :
    departure 1 1 0 = 1 ∧ departure 1 0 1 = 1 ∧ Departure True False True ∧ departure 1 0 0 = 2 ∧
      ¬Departure True False False ∧ departure 0 0 0 = 1 ∧ departure 1 0 2 = 0 := by
  decide +kernel

/-- An ATC alternative alone answers (3) and not (4): a part 121 pilot who flies the alternative
that ATC assigned meets (3), and fails (4) without an obstacle procedure, with or without the
operator's judgment of subpart I, and with a procedure that the operator does not judge to comply
with subpart I; the assigned alternative does not change the reply of (4).  The reading that the
alternative answers (4) gives 1 for `obstacle 121 0 0 0 1`, and the reading that it replaces the
procedure gives 1 for `obstacle 121 0 1 0 1`. -/
theorem alternative_not_obstacle :
    departure 1 0 1 = 1 ∧ obstacle 121 0 0 0 1 = 2 ∧ ¬Obstacle .p121 False False False True ∧
      obstacle 121 0 1 0 1 = 2 ∧ ¬Obstacle .p121 False True False True ∧
      obstacle 121 1 0 0 1 = 2 ∧ ¬Obstacle .p121 True False False True ∧
      obstacle 121 1 1 0 1 = 1 ∧ obstacle 121 1 1 0 0 = 1 ∧
      Obstacle .p121 True True False True := by
  decide +kernel

/-- (f)(4) reads the home State's requirements under part 129 and subpart I under parts 121 and
135; the part words 91 and 125, which (f)(4) does not name, are malformed for `obstacle`, and so
is an unread Boolean word that is not 0 or 1. -/
theorem obstacle_parts :
    obstacle 129 1 1 0 0 = 2 ∧ ¬Obstacle .p129 True True False False ∧ obstacle 129 1 0 1 0 = 1 ∧
      obstacle 135 1 0 1 0 = 2 ∧ obstacle 135 1 1 0 0 = 1 ∧ obstacle 125 1 1 1 0 = 0 ∧
      obstacle 91 1 1 1 0 = 0 ∧ obstacle 129 1 2 1 0 = 0 ∧ obstacle 121 1 1 2 0 = 0 ∧
      obstacle 121 1 1 0 2 = 0 := by
  decide +kernel

/-! ## 91.175(h) -/

/-- The conversion applies to prescribed RVR minimums without a reported RVR, outside Category II
and III. -/
theorem conversion_cases :
    conversion 1 0 0 = 1 ∧ Conversion True False False ∧ conversion 1 0 1 = 2 ∧
      ¬Conversion True False True ∧ conversion 1 1 0 = 2 ∧ conversion 0 0 0 = 2 ∧
      conversion 2 0 0 = 0 := by
  decide +kernel

/-- The table's rows at 3200 and 6000 feet: the line through the rows at 1600 and 2400 feet gives
6 and 13 eighths there, and the table 5 and 10.  An unlisted 3000 feet and 0 feet have no row;
rounding to a neighbor gives 4 or 5 eighths at 3000 feet. -/
theorem rvr_table :
    rvrRow 1600 = (1, 2) ∧ rvrRow 2400 = (1, 4) ∧ rvrRow 3200 = (1, 5) ∧ RvrRow 3200 5 ∧
      ¬RvrRow 3200 6 ∧ rvrRow 4500 = (1, 7) ∧ rvrRow 6000 = (1, 10) ∧ ¬RvrRow 6000 13 ∧
      rvrRow 3000 = (6, 0) ∧ ¬HasRow 3000 ∧ rvrRow 0 = (6, 0) ∧ ¬RvrRow 0 0 := by
  decide +kernel

/-- The measured ground visibility against the converted minimum at 3200 and 6000 feet, and the
code 6 for 3000 feet at measured visibilities of 0 and 80 eighths. -/
theorem visibility_threshold :
    visibility 3200 5 = 1 ∧ VisibilityMeets 3200 5 ∧ visibility 3200 4 = 2 ∧
      ¬VisibilityMeets 3200 4 ∧ visibility 6000 10 = 1 ∧ visibility 6000 9 = 2 ∧
      visibility 3000 0 = 6 ∧ visibility 3000 80 = 6 ∧ ¬VisibilityMeets 3000 80 := by
  decide +kernel

/-! ## Parts 121, 125, and 135 -/

/-- 121.651(a): the operations specifications govern where they specify minimums, so the weather
fails when it misses them although it meets parts 91 and 97 and ATC has cleared the takeoff.  The
reading that the clearance or the parts suffice gives 1. -/
theorem weather121_cases :
    weather121 1 0 1 1 = 2 ∧ ¬Weather121 True False True True ∧ weather121 1 1 0 0 = 1 ∧
      weather121 0 0 1 0 = 1 ∧ weather121 0 1 0 1 = 2 ∧ weather121 1 1 0 2 = 0 := by
  decide +kernel

/-- 125.381(a)(1): a clearance does not replace weather that misses the operations
specifications. -/
theorem weather125_cases :
    weather125 0 1 = 2 ∧ ¬Weather125 False True ∧ weather125 1 0 = 1 ∧ weather125 1 2 = 0 := by
  decide +kernel

/-- The source of the report: the service and the sources that it or the Administrator approved
meet the test, another source fails it, and a word outside 1 through 4 is malformed. -/
theorem source_cases :
    source 1 = 1 ∧ source 2 = 1 ∧ source 3 = 1 ∧ Approved .administratorApproved ∧ source 4 = 2 ∧
      ¬Approved .other ∧ source 0 = 0 ∧ source 5 = 0 := by
  decide +kernel

/-- 135.225(i) requires each of its six facts. -/
theorem straightIn_each :
    straightIn 1 1 1 1 1 1 = 1 ∧ straightIn 0 1 1 1 1 1 = 2 ∧ straightIn 1 0 1 1 1 1 = 2 ∧
      straightIn 1 1 0 1 1 1 = 2 ∧ straightIn 1 1 1 0 1 1 = 2 ∧ straightIn 1 1 1 1 0 1 = 2 ∧
      straightIn 1 1 1 1 1 0 = 2 ∧ ¬StraightIn True True True True True False := by
  decide +kernel

/-- 135.225(g) through (i).  Where part 97 prescribes minimums, the alternative of (i) does not
apply: the reading that it does gives 1 for `takeoff135 1 0 1 1 1 1 1 1`.  Where none are
prescribed, (i) meets the test, except without the holder's approval. -/
theorem takeoff135_cases :
    takeoff135 1 0 1 1 1 1 1 1 = 2 ∧ ¬Takeoff135 True False True True True True True True ∧
      takeoff135 0 0 1 1 1 1 1 1 = 1 ∧ Takeoff135 False False True True True True True True ∧
      takeoff135 0 0 1 1 1 1 1 0 = 2 ∧ ¬Takeoff135 False False True True True True True False ∧
      takeoff135 0 1 0 0 0 0 0 0 = 1 ∧ takeoff135 1 1 0 0 0 0 0 0 = 1 := by
  decide +kernel

/-! ## Malformed words -/

/-- A malformed word gives 0 in a position that the provision does not read for the other
words: the helicopter word under prescribed minimums, the specifications word without
specified minimums, the facts of (i) under (g), and the largest word. -/
theorem malformed_unread :
    minima 1 1 0 2 2 8 = 0 ∧ weather121 0 2 1 0 = 0 ∧ takeoff135 1 1 2 0 0 0 0 0 = 0 ∧
      scope 1 121 18446744073709551615 1 = 0 ∧ departure 0 0 18446744073709551615 = 0 := by
  decide +kernel

end Demos.ATC.TakeoffWeather.Cases
