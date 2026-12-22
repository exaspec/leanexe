module

public import Demos.ATC.RetentionProof

@[expose] public section

/-! Cases of the retention row, checked by kernel evaluation.  Each case states the words that the
call returns, and most also state the specification's findings or disposition for the same row.
The rows are abstract: a record of each class maintained in the authorized manner, with no request
and a complete inventory unless the case says otherwise. -/

namespace Demos.ATC.Retention.Cases

/-- No facts. -/
def bare : Facts := ⟨false, false, false, false, false⟩

/-- A maintained record of class `k` whose class clock is `c`. -/
def plain (k : Kind) (c : Clock) : Row := ⟨k, bare, .yes, .unknown, c, .unknown, .absent, .complete⟩

/-- The classes whose rule needs no facts. -/
def simple : List Kind :=
  [.personnel, .rescue, .fuelInspection, .fuelTraining, .selfInspection, .access, .condition,
    .risk, .communication]

/-- At every class without facts, one complete interval short of the term is pending and the term
itself has elapsed: 24 for classes 1, 2, and 6, 36 for class 9, and 12 for the others. -/
theorem class_boundaries :
    simple.map (fun k => (k.months,
        (plain k (.elapsed (k.months - 1).toUInt64)).call,
        (plain k (.elapsed k.months.toUInt64)).call)) =
      [(24, (2, 1), (3, 16)), (24, (2, 1), (3, 16)), (12, (2, 1), (3, 16)), (12, (2, 1), (3, 16)),
        (12, (2, 1), (3, 16)), (24, (2, 1), (3, 16)), (12, (2, 1), (3, 16)), (36, (2, 1), (3, 16)),
        (12, (2, 1), (3, 16))] ∧
    simple.all (fun k => decide (finding (plain k (.elapsed (k.months - 1).toUInt64)) .general =
        .pending ∧ finding (plain k (.elapsed k.months.toUInt64)) .general = .elapsed)) := by
  decide +kernel

/-- An accident or incident with an air carrier aircraft before June 9, 2004 has a class 7 term
and a separate description and date check. -/
theorem class7_boundary :
    let at11 : Row := { plain .incident (.elapsed 11) with facts := { bare with aircraft := true } }
    let at12 : Row := { plain .incident (.elapsed 12) with facts := { bare with aircraft := true } }
    at11.call = (2562, 1) ∧ at12.call = (2563, 16) ∧ finding at11 .general = .pending ∧
      finding at12 .general = .elapsed ∧ ¬ Applies at11 .incidentTerm := by
  decide +kernel

/-- Class 9 with required mitigations: the analysis clock has ended at 36, and the mitigation
clock is pending at 11 and elapsed at 12. -/
theorem mitigation_boundary :
    let at11 : Row := { plain .risk (.elapsed 36) with
      facts := { bare with mitigations := true }, secondary := .elapsed 11 }
    let at12 : Row := { plain .risk (.elapsed 36) with
      facts := { bare with mitigations := true }, secondary := .elapsed 12 }
    at11.call = (2, 1) ∧ at12.call = (3, 16) ∧ finding at11 .general = .pending ∧
      finding at12 .general = .elapsed := by
  decide +kernel

/-- Two clocks of class 9 with opposing results: an ended analysis clock and a running mitigation
clock, and the reverse, both retain the record. -/
theorem risk_opposing :
    let late : Row := { plain .risk (.elapsed 40) with
      facts := { bare with mitigations := true }, secondary := .elapsed 5 }
    let early : Row := { plain .risk (.elapsed 10) with
      facts := { bare with mitigations := true }, secondary := .elapsed 20 }
    late.call = (2, 1) ∧ early.call = (2, 1) ∧ Retain late ∧ Retain early := by
  decide +kernel

/-- An unknown completion of required mitigations: with the analysis clock ended the class 9
term is unknown and never elapsed, and with the analysis clock running the record is retained
regardless. -/
theorem unknown_mitigation :
    let ended : Row := { plain .risk (.elapsed 40) with
      facts := { bare with mitigations := true }, secondary := .unknown }
    let running : Row := { plain .risk (.elapsed 10) with
      facts := { bare with mitigations := true }, secondary := .unknown }
    ended.call = (5, 2) ∧ finding ended .general = .unknown ∧ Undetermined ended ∧
      ¬ TermsEnded ended ∧ running.call = (2, 1) ∧ finding running .general = .pending := by
  decide +kernel

/-- Class 6 training after June 9, 2004 with the description and date: the class 6 clock has
ended at 30 while 139.329(f)(1) stays pending throughout continuing access, then 23 complete
months after the access ended, and elapses at 24. -/
theorem access_clock :
    let base : Row := { plain .access (.elapsed 30) with
      facts := { bare with recent := true }, content := .yes }
    let continuing : Row := { base with secondary := .running }
    let at23 : Row := { base with secondary := .elapsed 23 }
    let at24 : Row := { base with secondary := .elapsed 24 }
    continuing.call = (3 + 8 * 1 + 64 * 2, 1) ∧ at23.call = (3 + 8 * 1 + 64 * 2, 1) ∧
      at24.call = (3 + 8 * 1 + 64 * 3, 16) ∧ finding continuing .general = .elapsed ∧
      finding continuing .trainingTerm = .pending ∧ finding continuing .trainingContent = .met ∧
      finding at24 .trainingTerm = .elapsed := by
  decide +kernel

/-- Training under 139.329 before June 9, 2004 falls under class 6 alone. -/
theorem access_before :
    let r : Row := plain .access (.elapsed 23)
    r.call = (2, 1) ∧ ¬ Applies r .trainingTerm ∧ ¬ Applies r .trainingContent := by
  decide +kernel

/-- An incident with a pedestrian alone after June 9, 2004: class 7 does not apply, and
139.329(f)(2) is pending at 11 and elapsed at 12, with its content met.  For a record of an earlier
event the description and date check remains. -/
theorem pedestrian :
    let base : Row := { plain .incident .unknown with
      facts := { bare with pedestrian := true, recent := true }, content := .yes }
    let at11 : Row := { base with secondary := .elapsed 11 }
    let at12 : Row := { base with secondary := .elapsed 12 }
    let old : Row := { plain .incident .unknown with facts := { bare with pedestrian := true } }
    at11.call = (512 * 1 + 4096 * 2, 1) ∧ at12.call = (512 * 1 + 4096 * 3, 16) ∧
      finding at11 .general = .notApplicable ∧ finding at11 .incidentTerm = .pending ∧
      old.call = (2560, 16) ∧ finding old .incidentContent = .unknown ∧
      ¬ Applies old .incidentTerm ∧ TermsEnded old := by
  decide +kernel

/-- Class 7 and 139.329(f)(2) on the same incident with an air carrier aircraft, with the two
clocks giving opposing results. -/
theorem incident_both :
    let r : Row := { plain .incident (.elapsed 12) with
      facts := { bare with aircraft := true, recent := true }, content := .yes,
      secondary := .elapsed 11 }
    r.call = (3 + 512 * 1 + 4096 * 2, 1) ∧ finding r .general = .elapsed ∧
      finding r .incidentTerm = .pending := by
  decide +kernel

/-- A request to furnish: pending while not answered, met when furnished in the authorized
manner, failed when refused, and unknown or inconsistent as the evidence is.  The request changes
neither the term finding nor the disposition, so a record whose terms have ended keeps
disposition 16 with a pending request. -/
theorem furnish :
    let outstanding : Row := { plain .condition (.elapsed 12) with request := .outstanding }
    let furnished : Row := { plain .condition (.elapsed 5) with request := .furnished }
    let refused : Row := { plain .condition (.elapsed 5) with request := .refused }
    let unknown : Row := { plain .condition (.elapsed 5) with request := .unknown }
    let contradicted : Row := { plain .condition (.elapsed 5) with request := .inconsistent }
    outstanding.call = (3 + 32768 * 2, 16) ∧ furnished.call = (2 + 32768 * 1, 1) ∧
      refused.call = (2 + 32768 * 4, 1) ∧ unknown.call = (2 + 32768 * 5, 1) ∧
      contradicted.call = (2 + 32768 * 6, 1) ∧ finding outstanding .furnish = .pending := by
  decide +kernel

/-- An accident or incident after June 9, 2004 with none of the listed parties falls under no
rule.  For a ground vehicle the class 7 term applies at both dates and the term of
139.329(f)(2) only at the later date. -/
theorem parties :
    let none : Row := { plain .incident .unknown with facts := { bare with recent := true } }
    let vehicleBefore : Row := { plain .incident (.elapsed 11) with
      facts := { bare with vehicle := true } }
    let vehicleAfter : Row := { plain .incident (.elapsed 12) with
      facts := { bare with vehicle := true, recent := true }, content := .yes,
      secondary := .elapsed 12 }
    none.call = (0, 16) ∧ ¬ Applies none .general ∧ ¬ Applies none .incidentTerm ∧
      vehicleBefore.call = (2562, 1) ∧ ¬ Applies vehicleBefore .incidentTerm ∧
      vehicleAfter.call = (3 + 512 * 1 + 4096 * 3, 16) := by
  decide +kernel

/-- An unknown or a contradictory access clock of 139.329(f)(1), a contradictory analysis clock
of class 9 beside a running mitigation clock, which still requires retention, and beside an
unknown mitigation clock, which leaves the term contradictory and not undetermined. -/
theorem unsettled_clocks :
    let base : Row := { plain .access (.elapsed 30) with
      facts := { bare with recent := true }, content := .yes }
    let unknown : Row := { base with secondary := .unknown }
    let contradicted : Row := { base with secondary := .inconsistent }
    let risk : Row := { plain .risk .inconsistent with
      facts := { bare with mitigations := true }, secondary := .running }
    let riskUnknown : Row := { risk with secondary := .unknown }
    unknown.call = (3 + 8 * 1 + 64 * 5, 2) ∧ contradicted.call = (3 + 8 * 1 + 64 * 6, 4) ∧
      risk.call = (6, 5) ∧ Retain risk ∧ Contradictory risk ∧ riskUnknown.call = (6, 4) ∧
      ¬ Undetermined riskUnknown := by
  decide +kernel

/-- A record not maintained while its term runs fails and is still to be retained.  Unknown or
contradictory evidence that it is maintained gives an unknown or inconsistent finding while the
term runs, with the retention bit set, and is not read after the term.  A contradictory clock is
inconsistent, an unknown clock is unknown and never elapsed, and a missing description and date
fails the content requirement. -/
theorem evidence :
    let lost : Row := { plain .condition (.elapsed 5) with held := .no }
    let unheld : Row := { plain .condition (.elapsed 5) with held := .unknown }
    let unheldAfter : Row := { plain .condition (.elapsed 12) with held := .unknown }
    let contradicted : Row := plain .condition .inconsistent
    let doubtful : Row := { plain .condition (.elapsed 5) with held := .inconsistent }
    let unknown : Row := plain .condition .unknown
    let missing : Row := { plain .access (.elapsed 30) with
      facts := { bare with recent := true }, content := .no, secondary := .running }
    lost.call = (4, 1) ∧ unheld.call = (5, 1) ∧ unheldAfter.call = (3, 16) ∧
      contradicted.call = (6, 4) ∧ doubtful.call = (6, 1) ∧ Retain unheld ∧ ¬ Undetermined unheld ∧
      unknown.call = (5, 2) ∧ missing.call = (3 + 8 * 4 + 64 * 2, 1) ∧
      finding unknown .general ≠ .elapsed := by
  decide +kernel

/-- An incomplete inventory withholds the positive disposition even when every term has ended,
and another duty that requires retention sets the retention bit. -/
theorem inventory :
    let incomplete : Row := { plain .condition (.elapsed 12) with inventory := .incomplete }
    let other : Row := { plain .condition (.elapsed 12) with inventory := .other }
    incomplete.call = (3, 8) ∧ ¬ TermsEnded incomplete ∧ other.call = (3, 1) := by
  decide +kernel

/-- The largest count is an elapsed term, with no wrap, and words that differ from valid ones only
above bit 31 keep their full value: a count of 2^32 + 3 has elapsed, and a class, a judgment, or a
request of 2^32 plus a valid code is malformed. -/
theorem largest_count :
    (plain .condition (.elapsed 0xFFFFFFFFFFFFFFFF)).call = (3, 16) ∧
      (plain .condition (.elapsed 0x100000003)).call = (3, 16) ∧
      retention 0x100000008 0 1 0 2 5 0 0 0 1 = (0, 0) ∧
      retention 8 0 0x100000001 0 2 5 0 0 0 1 = (0, 0) ∧
      retention 8 0 1 0 2 5 0 0 0x100000001 1 = (0, 0) := by
  decide +kernel

/-- Malformed words: a class outside 1 to 10, facts the class does not define, a judgment or a
status out of range, a count without an elapsed status, a clock or content word that no
applicable rule reads, a request above 5, and an inventory above 2.  The last row is the
well-formed pedestrian row beside them. -/
theorem malformed :
    retention 0 0 1 0 2 5 0 0 0 1 = (0, 0) ∧ retention 11 0 1 0 2 5 0 0 0 1 = (0, 0) ∧
      retention 1 1 1 0 2 5 0 0 0 1 = (0, 0) ∧ retention 7 32 1 0 2 5 0 0 0 1 = (0, 0) ∧
      retention 1 0 4 0 2 5 0 0 0 1 = (0, 0) ∧ retention 1 0 1 1 2 5 0 0 0 1 = (0, 0) ∧
      retention 1 0 1 0 4 0 0 0 0 1 = (0, 0) ∧ retention 1 0 1 0 0 5 0 0 0 1 = (0, 0) ∧
      retention 7 12 1 1 2 5 2 11 0 1 = (0, 0) ∧ retention 1 0 1 0 2 5 2 3 0 1 = (0, 0) ∧
      retention 9 0 1 0 2 40 1 0 0 1 = (0, 0) ∧ retention 1 0 1 0 2 5 0 0 6 1 = (0, 0) ∧
      retention 1 0 1 0 2 5 0 0 0 3 = (0, 0) ∧ retention 6 8 1 1 2 30 4 0 0 1 = (0, 0) ∧
      retention 6 8 1 1 2 30 1 5 0 1 = (0, 0) ∧ retention 7 12 1 1 0 0 2 11 0 1 = (8704, 1) := by
  decide +kernel

end Demos.ATC.Retention.Cases
