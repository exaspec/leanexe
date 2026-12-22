module

public import Demos.ATC.ArrivalDutyProof

@[expose] public section

/-! Cases of the arrival duties.  Each case states the reply of the export functions on words and
the specification's judgment, so that a wrong specification and a wrong program both fail.  Most
cases falsify a weaker or reversed reading, which the case's documentation names with the
judgment that the reading would give.  The kernel checks every case.

Fact words are 0 unknown, 1 established, 2 excluded, 3 conflicting; categories A through I are
words 1 through 9; replies are 1 met, 2 failed, 3 pending, 4 unknown, 5 inconsistent, 6 not
applicable, and 0 invalid. -/

namespace Demos.ATC.ArrivalDuty.Cases

open Demos.ATC (WakeClass)
open Demos.ATC.ArrivalDuty Demos.ATC.ArrivalDuty.Words

/-! ## Triggers -/

/-- 3-10-3(b) on the same runway: B behind A, E behind C, and I behind E require the advisory; A
behind A, D behind C, H behind E, and anything behind F do not.  The reading that every heavier
leader requires it gives 1 for D behind C. -/
theorem same_runway_pairs :
    trigger 1 2 1 1 0 0 = 1 ∧ Triggered .B .A (.sameOrClose .same none) .met ∧
      trigger 1 1 1 1 0 0 = 6 ∧ Triggered .A .A (.sameOrClose .same none) .notApplicable ∧
      trigger 1 5 3 1 0 0 = 1 ∧ trigger 1 4 3 1 0 0 = 6 ∧
      Triggered .D .C (.sameOrClose .same none) .notApplicable ∧
      trigger 1 9 5 1 0 0 = 1 ∧ trigger 1 8 5 1 0 0 = 6 ∧ trigger 1 9 6 1 0 0 = 6 := by
  decide +kernel

/-- Parallel runways: 2499 feet apart requires the advisory and 2500 feet does not; an unknown
separation or relation is unknown.  The reading "at most 2500 feet" gives 1 at 2500. -/
theorem parallel_boundary :
    trigger 1 2 1 2 2499 1 = 1 ∧ Triggered .B .A (.sameOrClose .parallel (some 2499)) .met ∧
      trigger 1 2 1 2 2500 1 = 6 ∧
      Triggered .B .A (.sameOrClose .parallel (some 2500)) .notApplicable ∧
      trigger 1 2 1 2 0 0 = 4 ∧ Triggered .B .A (.sameOrClose .parallel none) .unknown ∧
      trigger 1 2 1 0 0 0 = 4 ∧ trigger 1 2 1 3 0 0 = 6 := by
  decide +kernel

/-- 3-10-4(d)(1): every arrival behind an applicable departure of A through E, so A behind B
requires the advisory, which the groups of 3-10-3(b) do not list; F does not; the external wake
fact unknown is unknown, conflicting is inconsistent, and a path not behind rotation does not
apply.  The reading that (d)(1) uses the groups of 3-10-3(b) gives 6 for A behind B. -/
theorem crossing_departure :
    trigger 2 1 2 1 1 1 = 1 ∧ Triggered .A .B (.crossingDeparture .yes .yes .yes) .met ∧
      trigger 2 9 5 1 1 1 = 1 ∧ trigger 2 9 6 1 1 1 = 6 ∧
      trigger 2 1 2 1 1 0 = 4 ∧ trigger 2 1 2 1 1 3 = 5 ∧
      Triggered .A .B (.crossingDeparture .yes .yes .conflict) .inconsistent ∧
      trigger 2 1 2 1 2 1 = 6 := by
  decide +kernel

/-- 3-10-4(d)(2): a VFR follower behind an arriving A through D, and a VFR I behind an arriving E;
not a VFR H behind E, not an IFR follower, and unknown when VFR is unknown. -/
theorem vfr_crossing :
    trigger 3 9 5 1 1 0 = 1 ∧ Triggered .I .E (.vfrCrossing .yes .yes) .met ∧
      trigger 3 8 5 1 1 0 = 6 ∧ trigger 3 1 4 1 1 0 = 1 ∧ trigger 3 1 4 2 1 0 = 6 ∧
      trigger 3 1 4 0 1 0 = 4 := by
  decide +kernel

/-- Malformed trigger words: an unknown trigger, a category outside A through I, a relation word
above 3, a separation without a parallel relation, and a third word under (d)(2). -/
theorem trigger_invalid :
    trigger 4 2 1 1 0 0 = 0 ∧ trigger 1 0 1 1 0 0 = 0 ∧ trigger 1 2 10 1 0 0 = 0 ∧
      trigger 1 2 1 4 0 0 = 0 ∧ trigger 1 2 1 1 100 1 = 0 ∧ trigger 3 9 5 1 1 1 = 0 ∧
      trigger 2 1 2 4 1 1 = 0 := by
  decide +kernel

/-! ## The advisory -/

def full : Advisory := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

/-- Every item given to the follower about the leader meets the duty. -/
theorem advisory_given :
    advisory 1 1 1 1 1 1 1 1 1 1 = (1, 1, 1, 1) ∧ full.Caution .yes .met ∧
      full.Position .yes .met ∧ full.Altitude .yes .met ∧ full.Direction .yes .met := by
  decide +kernel

/-- The position missing: failed when the opportunity has closed on a complete record, unknown on
an incomplete record, and pending while open.  The reading that absence from an incomplete record
proves the omission gives 2 for the second. -/
theorem position_missing :
    advisory 1 1 1 1 2 1 1 1 1 1 = (1, 2, 1, 1) ∧
      ({ full with position := .no } : Advisory).Position .yes .failed ∧
      advisory 1 1 1 1 2 1 1 1 2 1 = (1, 4, 1, 1) ∧
      ({ full with position := .no, complete := .no } : Advisory).Position .yes .unknown ∧
      advisory 1 1 1 1 2 1 1 1 1 2 = (1, 3, 1, 1) := by
  decide +kernel

/-- A complete advisory to the other aircraft, or about the wrong traffic, satisfies no item.
The reading that the content alone answers the duty gives 1. -/
theorem wrong_message :
    advisory 1 2 1 1 1 1 1 1 1 1 = (2, 2, 2, 2) ∧
      ({ full with toFollower := .no } : Advisory).Caution .yes .failed ∧
      advisory 1 1 2 1 1 1 1 1 1 1 = (2, 2, 2, 2) ∧
      ({ full with aboutLeader := .no } : Advisory).Direction .yes .failed := by
  decide +kernel

/-- The altitude: required when the controller knew it; not applicable on verified lack of
knowledge; unknown on an absent record of knowledge whether stated or not.  The reading that an
absent record means the controller did not know gives 6 for the third. -/
theorem altitude_knowledge :
    advisory 1 1 1 1 1 2 1 1 1 1 = (1, 1, 2, 1) ∧
      advisory 1 1 1 1 1 2 1 2 1 1 = (1, 1, 6, 1) ∧
      ({ full with altitude := .no, altitudeKnown := .no } : Advisory).Altitude .yes
        .notApplicable ∧
      advisory 1 1 1 1 1 2 1 0 1 1 = (1, 1, 4, 1) ∧
      ({ full with altitude := .no, altitudeKnown := .unknown } : Advisory).Altitude .yes
        .unknown ∧
      advisory 1 1 1 1 1 1 1 0 1 1 = (1, 1, 4, 1) := by
  decide +kernel

/-- The trigger's judgment: not applicable makes every item not applicable; unknown leaves a
missing item unknown and a given item unknown, between met and not applicable; inconsistent
makes a missing item inconsistent.  Conflicting evidence that an item was stated is inconsistent,
never met. -/
theorem advisory_applicability :
    advisory 6 2 2 2 2 2 2 1 1 1 = (6, 6, 6, 6) ∧ advisory 4 1 1 2 2 2 2 1 1 1 = (4, 4, 4, 4) ∧
      advisory 4 1 1 1 1 1 1 1 1 1 = (4, 4, 4, 4) ∧ advisory 5 1 1 2 2 2 2 1 1 1 = (5, 5, 5, 5) ∧
      advisory 1 1 1 3 1 1 1 1 1 1 = (5, 1, 1, 1) ∧
      ({ full with caution := .conflict } : Advisory).Caution .yes .inconsistent := by
  decide +kernel

/-- Malformed advisory words: an applicability word that no trigger returns, and a fact word above
3. -/
theorem advisory_invalid :
    advisory 2 1 1 1 1 1 1 1 1 1 = (0, 0, 0, 0) ∧ advisory 1 1 1 1 1 1 1 1 1 4 = (0, 0, 0, 0) := by
  decide +kernel

/-! ## Separation on a crossing runway -/

/-- The required interval of 3-10-4(c) is that of 3-9-6(f) and (g)(1) for every pair. -/
theorem required_is_wake_interval : ∀ f ∈ wakes, ∀ l ∈ wakes, Required f l = Wake.interval l f := by
  decide +kernel

/-- Interval boundaries with radar separation not established after the opportunity closed:
behind A, 179 seconds fails and 180 meets; behind B, 119 fails and 120 meets; ranges from 179 to
180 and from 119 to 120 straddle the requirement and are unknown, and a range from 180 to 181
meets it; a range from 170 to 190 is unknown, and a missing interval is unknown.  The reading that
180 must be exceeded gives 2 at 180, and the reading that a range ending at the requirement fails
gives 2 for the range from 179 to 180. -/
theorem interval_boundaries :
    separation 1 2 1 2 1 1 179 179 = (2, 2, 2) ∧ separation 1 2 1 2 1 1 180 180 = (2, 1, 1) ∧
      separation 1 2 1 3 2 1 119 119 = (2, 2, 2) ∧ separation 1 2 1 3 2 1 120 120 = (2, 1, 1) ∧
      separation 1 2 1 2 1 1 179 180 = (2, 4, 4) ∧ separation 1 2 1 2 1 1 180 181 = (2, 1, 1) ∧
      separation 1 2 1 3 2 1 119 120 = (2, 4, 4) ∧
      separation 1 2 1 2 1 1 170 190 = (2, 4, 4) ∧ separation 1 2 1 2 1 0 0 0 = (2, 4, 4) := by
  decide +kernel

/-- An invalid range (low end above high end) and a range word without the timed flag are
malformed. -/
theorem interval_invalid :
    separation 1 2 1 2 1 1 190 170 = (0, 0, 0) ∧ separation 1 2 1 2 1 0 180 180 = (0, 0, 0) ∧
      separation 1 2 1 2 1 2 180 180 = (0, 0, 0) ∧ separation 1 2 1 0 1 1 180 180 = (0, 0, 0) := by
  decide +kernel

/-- The two methods: appropriate radar separation meets the duty when the interval fails, and the
interval meets it without radar separation.  The reading that only the interval counts gives 2
for the first. -/
theorem two_methods :
    separation 1 1 1 2 1 1 60 60 = (1, 2, 1) ∧ separation 1 2 1 2 1 1 200 200 = (2, 1, 1) := by
  decide +kernel

/-- An unlisted pair, A behind B, is outside the interval test: the interval method is not
applicable and gives no positive finding, so only radar separation meets the duty; the listed pair
B behind A at the same 500 seconds meets it by the interval.  The reading that a pair needing no
interval meets the duty gives 1 for the first. -/
theorem unlisted_pair :
    separation 1 2 1 1 2 1 500 500 = (2, 6, 2) ∧ separation 1 2 1 2 1 1 500 500 = (2, 1, 1) ∧
      separation 1 1 1 1 2 1 500 500 = (1, 6, 1) := by
  decide +kernel

/-- Radar separation unknown with the interval failed is unknown; while the opportunity is open
the duty is pending with the interval failed, and unknown with the interval straddling or
missing, since that interval may already meet it; not applicable gives 6 for each result.  The
reading that an open duty is pending whatever the interval gives 3 for the third. -/
theorem separation_evidence :
    separation 1 0 1 2 1 1 60 60 = (4, 2, 4) ∧ separation 1 2 2 2 1 1 60 60 = (3, 2, 3) ∧
      separation 1 2 2 2 1 1 170 190 = (3, 4, 4) ∧ separation 1 2 2 2 1 0 0 0 = (3, 4, 4) ∧
      separation 2 2 1 2 1 1 60 60 = (6, 6, 6) := by
  decide +kernel

/-- The specification's judgments of two of the boundary cases, through `separation_spec`. -/
theorem interval_judgments :
    (separationOf 1 2 1 2 1 1 180 180).Duty .met ∧
      (separationOf 1 2 1 2 1 1 179 179).Duty .failed ∧
      (separationOf 1 2 1 2 1 1 170 190).Interval .unknown := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((separation_spec 1 2 1 2 1 1 180 180).2 (by decide) .met).2.2).mp (by decide)
  · exact (((separation_spec 1 2 1 2 1 1 179 179).2 (by decide) .failed).2.2).mp (by decide)
  · exact (((separation_spec 1 2 1 2 1 1 170 190).2 (by decide) .unknown).2.1).mp (by decide)

/-! ## Visual separation -/

/-- Instructions given and traffic advisories missing are separate judgments: failed on a complete
closed record, unknown on an incomplete one, pending while open, and not applicable without
visual separation. -/
theorem visual_items :
    visual 1 1 2 1 1 = (1, 2) ∧ (⟨.yes, .yes, .no, .yes, .yes⟩ : Visual).Advisories .failed ∧
      visual 1 1 2 2 1 = (1, 4) ∧ visual 1 1 2 1 2 = (1, 3) ∧ visual 2 2 2 1 1 = (6, 6) := by
  decide +kernel

/-! ## Runway and wind on a military clearance -/

def windAll : Wind := ⟨.yes, .land, .yes, .yes, .yes, .yes, .no, .no, .yes⟩

/-- A military clearance to land with every item meets each; the velocity missing on a complete
record fails it alone. -/
theorem wind_items :
    wind 1 1 1 1 1 1 2 2 1 = (1, 1, 1) ∧ windAll.Runway .met ∧ windAll.Velocity .met ∧
      wind 1 1 1 1 1 2 2 2 1 = (1, 1, 2) ∧
      ({ windAll with velocity := .no } : Wind).Velocity .failed := by
  decide +kernel

/-- A calm wind: with the host's interpretation that it states direction and velocity, both are
met; with the interpretation that it does not, both fail; with no interpretation, both are
unknown. -/
theorem calm_wind :
    wind 1 1 1 1 2 2 1 1 1 = (1, 1, 1) ∧ wind 1 1 1 1 2 2 1 2 1 = (1, 2, 2) ∧
      wind 1 1 1 1 2 2 1 0 1 = (1, 4, 4) := by
  decide +kernel

/-- The rule does not apply to another provider, to an instruction to continue, or to a clearance
addressed to another aircraft; an unknown kind and an incomplete record leave missing items
unknown.  The reading that applies the military rule to every provider gives 2 for the first. -/
theorem wind_scope :
    wind 2 1 1 2 2 2 2 2 1 = (6, 6, 6) ∧ wind 1 6 1 2 2 2 2 2 1 = (6, 6, 6) ∧
      wind 1 1 2 2 2 2 2 2 1 = (6, 6, 6) ∧ wind 1 0 1 2 2 2 2 2 1 = (4, 4, 4) ∧
      wind 1 1 1 2 2 2 2 2 2 = (4, 4, 4) ∧ wind 1 8 1 1 1 1 2 2 1 = (0, 0, 0) := by
  decide +kernel

/-! ## Assistance while withholding a landing clearance -/

/-- All available assistance provided, with its extent known and complete, meets the duty, with
or without an apparent violation by the pilot; an omission, which the host records when some but
not all available help was provided, fails it after the opportunity closes, with or without an
apparent violation; the duty is pending while the opportunity is open; an unknown extent is
unknown; without withholding it does not apply.  The reversed reading that an apparent violation
excuses the omission gives 6 for the fourth. -/
theorem assistance :
    assist 1 1 1 1 2 = 1 ∧ assist 1 1 1 1 1 = 1 ∧ (⟨.yes, .yes, .yes, .yes, .no⟩ : Assist).Duty .met ∧
      assist 1 1 2 1 2 = 2 ∧ assist 1 1 2 1 1 = 2 ∧
      (⟨.yes, .yes, .no, .yes, .yes⟩ : Assist).Duty .failed ∧
      assist 1 1 2 2 1 = 3 ∧ assist 1 2 2 1 2 = 4 ∧ assist 1 0 1 1 2 = 4 ∧ assist 2 1 2 1 1 = 6 ∧
      assist 1 1 2 1 4 = 0 := by
  decide +kernel

end Demos.ATC.ArrivalDuty.Cases
