module

public import Demos.ATC.RadarHistory

@[expose] public section

/-! Kernel cases of the establishment procedure for one encounter: leader `L` of category B and
follower `F` of category D, whose cell of Table 5-5-1 is 4 NM (4000), clause 3-9-6(f), the method
applicable and authorized, and a complete record.  `summary` gives the established fact, the
airborne fact, the timing finding, and the overall finding; `host` gives the words of the
`substitute` reply that the host's calls produce. -/

namespace Demos.ATC.RadarHistory.Cases

open Demos.ATC.RadarWake
open Demos.ATC.RadarHistory

def L : Ident := ⟨11, 1⟩
def F : Ident := ⟨22, 1⟩

def enc : Encounter :=
  { clause := .f396, leader := L, follower := F, leaderClass := .B, followerClass := .D,
    method := .yes, authorized := .yes, complete := true }

/-- A report of the encounter's pair. -/
def rep (lo hi : UInt64) (c : Fact := .yes) : Report := ⟨L, F, c, lo, hi⟩

def obs (lo hi : UInt64) (c : Fact := .yes) : Event := .report (rep lo hi c)

/-- The follower's liftoff marker on visit 1. -/
def up (r : Option Report := none) : Event := .liftoff F r

def summary (e : Encounter) (h : List Event) : Fact × Fact × Grade × Grade :=
  (establishment e h, airborne e h, (assess e h).timing, (assess e h).overall)

theorem report_at_other_liftoff :
    let concurrent : Event := .liftoff L (some (rep 4000 4020))
    summary enc [concurrent] = (.yes, .no, .met, .met) ∧
    summary enc [concurrent, up] = (.yes, .yes, .met, .met) ∧
    summary enc [up, concurrent] = (.no, .yes, .failed, .failed) ∧
    summary enc [up (some ⟨F, L, .yes, 4000, 4020⟩)] = (.no, .yes, .failed, .failed) := by
  decide +kernel

/-- An earlier success, the first success exactly at liftoff in the marker's report, and a report
at liftoff 1 milli-NM short of the minimum. -/
theorem earlier_success :
    summary enc [obs 4000 4200, up] = (.yes, .yes, .met, .met) ∧
      summary enc [obs 3000 3500, up (some (rep 4000 4100))] = (.yes, .yes, .met, .met) ∧
      summary enc [obs 3000 3500, up (some (rep 3999 3999))] =
        (.no, .yes, .failed, .failed) := by
  decide +kernel

/-- A first success just too late: after the liftoff marker it has no effect, and the same report
before the marker establishes. -/
theorem too_late :
    summary enc [obs 3000 3500, up (some (rep 3900 3999)), obs 4000 4000] =
        (.no, .yes, .failed, .failed) ∧
      summary enc [obs 3000 3500, obs 4000 4000, up (some (rep 3900 3999))] =
        (.yes, .yes, .met, .met) := by
  decide +kernel

/-- Short samples: pending before the liftoff, failed after it, and no samples at all. -/
theorem short_samples :
    summary enc [obs 3000 3500] = (.no, .no, .pending, .pending) ∧
      summary enc [obs 3000 3500, up] = (.no, .yes, .failed, .failed) ∧
      summary enc [] = (.no, .no, .pending, .pending) ∧
      summary enc [up] = (.no, .yes, .failed, .failed) := by
  decide +kernel

/-- Straddling and missing samples: unknown, and the boundary at the minimum. -/
theorem straddle_and_missing :
    summary enc [obs 3999 4000, up] = (.unknown, .yes, .unknown, .unknown) ∧
      summary enc [obs 4000 4000, up] = (.yes, .yes, .met, .met) ∧
      summary enc [obs 5000 5000 .unknown, up] = (.unknown, .yes, .unknown, .unknown) ∧
      summary enc [obs 5000 5000 .no, up] = (.unknown, .yes, .unknown, .unknown) := by
  decide +kernel

/-- Incomplete coverage: unknown without a meeting sample, yes with one. -/
theorem incomplete :
    summary { enc with complete := false } [obs 3000 3500, up] =
        (.unknown, .yes, .unknown, .unknown) ∧
      summary { enc with complete := false } [obs 4000 4200, up] = (.yes, .yes, .met, .met) := by
  decide +kernel

/-- Contradiction: reversed bounds and a conflict on currency outrank a meeting sample. -/
theorem contradiction :
    summary enc [obs 4000 4200, obs 4100 4000, up] =
        (.conflict, .yes, .inconsistent, .inconsistent) ∧
      summary enc [obs 4000 4200, obs 4000 4200 .conflict, up] =
        (.conflict, .yes, .inconsistent, .inconsistent) ∧
      summary enc [obs 4000 4200, up, obs 4100 4000] = (.yes, .yes, .met, .met) := by
  decide +kernel

/-- Wrong aircraft: a report of another leader, of the leader on another visit, or of the
reversed pair is no sample, a contradicting report of another pair has no effect, and the liftoff
marker of another aircraft, the leader included, neither ends the samples nor makes the follower
airborne. -/
theorem wrong_aircraft :
    summary enc [.report ⟨⟨99, 1⟩, F, .yes, 4000, 4200⟩, up] = (.no, .yes, .failed, .failed) ∧
      summary enc [.report ⟨⟨11, 2⟩, F, .yes, 4000, 4200⟩, up] = (.no, .yes, .failed, .failed) ∧
      summary enc [.report ⟨F, L, .yes, 4000, 4200⟩, up] = (.no, .yes, .failed, .failed) ∧
      summary enc [obs 4000 4200, .report ⟨⟨99, 1⟩, F, .yes, 4100, 4000⟩, up] =
        (.yes, .yes, .met, .met) ∧
      summary enc [.liftoff ⟨99, 1⟩ none, obs 4000 4200, up] = (.yes, .yes, .met, .met) ∧
      summary enc [.liftoff L none, obs 4000 4200, up] = (.yes, .yes, .met, .met) ∧
      summary enc [.liftoff ⟨99, 1⟩ none, obs 3000 3500] = (.no, .no, .pending, .pending) ∧
      summary enc [.liftoff L (some (rep 4000 4200)), up] = (.yes, .yes, .met, .met) := by
  decide +kernel

/-- A repeated visit: the follower's first visit, with its own success and liftoff, has no effect
on the second visit's encounter, and the first visit's encounter ends at its own liftoff. -/
theorem repeated_visit :
    let F2 : Ident := ⟨22, 2⟩
    let h : List Event := [.report ⟨L, F, .yes, 4000, 4200⟩, .liftoff F none,
      .report ⟨L, F2, .yes, 3000, 3500⟩, .liftoff F2 none]
    summary { enc with follower := F2 } h = (.no, .yes, .failed, .failed) ∧
      summary enc h = (.yes, .yes, .met, .met) ∧
      summary { enc with follower := F2 }
          [.liftoff F none, .report ⟨L, F2, .yes, 4000, 4200⟩, .liftoff F2 none] =
        (.yes, .yes, .met, .met) ∧
      summary { enc with follower := F2 } [.liftoff F none, .report ⟨L, F2, .yes, 3000, 3500⟩] =
        (.no, .no, .pending, .pending) := by
  decide +kernel

/-- A disallowed clause fails the substitution with every other finding met, and an empty cell
never establishes. -/
theorem clause_and_cell :
    (assess { enc with clause := .i396 } [obs 4000 4200, up]) =
        ⟨.failed, .failed, .met, .met, .met, .met⟩ ∧
      summary { enc with leaderClass := .F, followerClass := .I } [obs 9000 9000, up] =
        (.no, .yes, .failed, .failed) ∧
      summary { enc with leaderClass := .F, followerClass := .I, complete := false }
          [obs 9000 9000, up] = (.unknown, .yes, .unknown, .failed) ∧
      (assess { enc with leaderClass := .F, followerClass := .I } [obs 9000 9000, up]).cell =
        .failed := by
  decide +kernel

/-- The host's words: the overall and timing words of the `substitute` reply and its code, and
on an empty cell the fold of a `none` reply as no. -/
theorem host_words :
    ((host enc [obs 4000 4200, up]).1.overall, (host enc [obs 4000 4200, up]).1.timing,
        (host enc [obs 4000 4200, up]).2) = (0, 0, 0) ∧
      (host enc [obs 3000 3500, up (some (rep 3900 3999)), obs 4000 4000]).1.timing = 1 ∧
      (host enc [obs 3000 3500]).1.timing = 2 ∧
      (host enc [obs 3999 4000, up]).1.timing = 3 ∧
      (host enc [obs 4100 4000, up]).1.timing = 4 ∧
      (host { enc with clause := .i396 } [obs 4000 4200, up]).1.clause = 1 ∧
      ((host { enc with leaderClass := .F, followerClass := .I } [obs 9000 9000, up]).1.timing,
        (host { enc with leaderClass := .F, followerClass := .I } [obs 9000 9000, up]).1.cell) =
        (1, 1) := by
  decide +kernel

/-- Later events after the liftoff marker leave the findings unchanged. -/
theorem later_events :
    assess enc ([obs 3000 3500, up] ++ [obs 4000 4200, .liftoff F (some (rep 5000 5000))]) =
      assess enc [obs 3000 3500, up] :=
  assess_append enc ⟨up, by simp, rfl⟩ _

theorem cell_BD : Table551 .B .D 4000 := by simp [Table551]

/-- The witnesses of a straddle: the realization at the lower ends puts the sample at 3999 and
falls short, and the one at the upper ends puts it at 4000 and reaches the minimum. -/
theorem straddle_witness :
    let h := [obs 3999 4000, up]
    Realizes enc h (low h) none ∧ ¬ Establishes enc h 4000 (low h) none ∧
      Realizes enc h (high h 4000) (missingAt enc 4000) ∧
      Establishes enc h 4000 (high h 4000) (missingAt enc 4000) ∧
      low h 0 = 3999 ∧ high h 4000 0 = 4000 := by
  intro h
  have k : Established enc h = .unknown := by rw [← establishment_eq]; decide +kernel
  exact ⟨(unknown_witnesses cell_BD k).1, (unknown_witnesses cell_BD k).2.1,
    (unknown_witnesses cell_BD k).2.2.1, (unknown_witnesses cell_BD k).2.2.2, by decide +kernel,
    by decide +kernel⟩

#print axioms establishment_rule
#print axioms establishment_eq
#print axioms established_yes
#print axioms established_no
#print axioms established_conflict
#print axioms realizable
#print axioms yes_witness
#print axioms no_witness
#print axioms unknown_witnesses
#print axioms all_establish
#print axioms none_establish
#print axioms samples_iff
#print axioms assess_eq
#print axioms assess_append
#print axioms established_append
#print axioms timing_history
#print axioms positive_iff
#print axioms series
#print axioms host_eq
#print axioms earlier_success
#print axioms too_late
#print axioms short_samples
#print axioms straddle_and_missing
#print axioms incomplete
#print axioms contradiction
#print axioms wrong_aircraft
#print axioms repeated_visit
#print axioms clause_and_cell
#print axioms host_words
#print axioms later_events
#print axioms straddle_witness

end Demos.ATC.RadarHistory.Cases
