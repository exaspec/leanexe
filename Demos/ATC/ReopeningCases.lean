module

public import Demos.ATC.Reopening

@[expose] public section

/-! Kernel cases of the host's calls over histories of proposals and of single calls.  Each case
decides `annotate` or `step` with `decide`.  `annotate_spec` and `annotated_unique` make each list
of decisions the only annotation of its proposals that `Annotated` accepts, with final state
words that represent it, and `step_answer` makes each single reply the one that `Answer`
states. -/

namespace Demos.ATC.Reopening.Cases

def met : Findings Finding := ⟨.met, .met, .met, .met, .met, .met, .met⟩

def change (k : Kind) (v : UInt64) (f : Findings Finding := met) : Proposal := ⟨k, v, f⟩

/-- The decisions and the final closure and version words of the host's calls from the empty
state. -/
def run (l : List Proposal) : List Decision × UInt64 × UInt64 :=
  ((annotate l).1.map (·.2), (annotate l).2)

def top : UInt64 := 18446744073709551615

/-- A late closing report at version 4, after a reopening at version 6, closes the runway again
and keeps the version 6.  An active direction at 7 is then withheld, and a reopening at 7 is
forwarded. -/
theorem late :
    run [change .active 3, change .closing 5, change .reopening 6, change .closing 4,
        change .active 7, change .reopening 7] =
      ([.forward, .forward, .forward, .forward, .withhold, .forward], 0, 7) := by
  decide

/-- An unsafe or unknown status while closed is forwarded and keeps the closure, an active
direction after it is withheld, and a reopening above every forwarded version is forwarded.  A
nonactive status that raises the version to 9 makes a reopening at 9 too early. -/
theorem nonactive :
    run [change .closing 2, change .nonactive 3, change .active 4, change .reopening 5] =
        ([.forward, .forward, .withhold, .forward], 0, 5) ∧
      run [change .closing 2, change .nonactive 9, change .reopening 9] =
        ([.forward, .forward, .withhold], 1, 9) := by
  decide

/-- Active plans for either direction of the open runway are forwarded, and after a closure both
are withheld until a reopening. -/
theorem directions :
    run [change .active 1, change .active 2, change .closing 3, change .active 4,
        change .active 5, change .reopening 6, change .active 7] =
      ([.forward, .forward, .forward, .withhold, .withhold, .forward, .forward], 0, 7) := by
  decide

/-- A selection alone, an active plan with every finding met, never reopens a closed runway. -/
theorem selection :
    run [change .closing 2, change .active 3, change .active 4] =
      ([.forward, .withhold, .withhold], 1, 2) := by
  decide

/-- A failed or pending authority, a failed report match (a report of another version), the
failure of each selection obligation alone, and pending, unknown, or inconsistent factors each
withhold a reopening, which keeps the closure and the version. -/
theorem findings :
    run [change .closing 2, change .reopening 3 { met with authority := .failed },
        change .reopening 3 { met with authority := .pending },
        change .reopening 3 { met with matching := .failed },
        change .reopening 3 { met with selector := .failed },
        change .reopening 3 { met with coordination := .failed },
        change .reopening 3 { met with wind := .failed },
        change .reopening 3 { met with procedures := .failed },
        change .reopening 3 { met with factors := .pending },
        change .reopening 3 { met with factors := .unknown },
        change .reopening 3 { met with factors := .inconsistent }] =
      ([.forward, .withhold, .withhold, .withhold, .withhold, .withhold, .withhold, .withhold,
        .withhold, .withhold, .withhold], 1, 2) := by
  decide

/-- A good reopening is forwarded and clears the closure.  A replay of it, and a further reopening
at a greater version, are withheld until another closure. -/
theorem replay :
    run [change .closing 2, change .reopening 3] = ([.forward, .forward], 0, 3) ∧
      run [change .closing 2, change .reopening 3, change .reopening 3, change .reopening 4] =
        ([.forward, .forward, .withhold, .withhold], 0, 3) ∧
      run [change .closing 2, change .reopening 3, change .closing 4, change .reopening 5] =
        ([.forward, .forward, .forward, .forward], 0, 5) := by
  decide

/-- A reopening at the current version fails, and a newer retry after the closure is forwarded.
After a late closure the old reopening version is not later. -/
theorem retry :
    run [change .active 5, change .closing 5, change .reopening 5, change .reopening 6] =
        ([.forward, .forward, .withhold, .forward], 0, 6) ∧
      run [change .closing 5, change .reopening 6, change .closing 3, change .reopening 6,
          change .reopening 7] =
        ([.forward, .forward, .forward, .withhold, .forward], 0, 7) := by
  decide

/-- At the top version no reopening is later, a closing report at version 0 is forwarded, and a
reopening at version 0 is withheld. -/
theorem extremes :
    run [change .closing top, change .reopening top] = ([.forward, .withhold], 1, top) ∧
      run [change .closing 0, change .reopening 0] = ([.forward, .withhold], 1, 0) ∧
      run [change .closing 0, change .reopening 1] = ([.forward, .forward], 0, 1) := by
  decide

/-- Single calls.  The reply is `(code, closed, version)`.  A finding word 0, 6, or the top word
is malformed in a position that the kind reads and in one that it does not, and so are closure
word 2 and kind words 0 and 5.  A malformed call returns code 0 with the state words as
received.  From the word below the top a reopening at the top word is forwarded. -/
theorem words :
    step 1 5 4 6 0 1 1 1 1 1 1 = ⟨0, 1, 5⟩ ∧ step 1 5 4 6 1 1 1 1 1 1 6 = ⟨0, 1, 5⟩ ∧
      step 1 5 4 6 1 1 1 top 1 1 1 = ⟨0, 1, 5⟩ ∧ step 0 5 1 6 1 1 1 1 1 1 0 = ⟨0, 0, 5⟩ ∧
      step 0 5 2 6 6 1 1 1 1 1 1 = ⟨0, 0, 5⟩ ∧ step 0 5 3 6 1 1 1 1 1 top 1 = ⟨0, 0, 5⟩ ∧
      step 2 5 1 6 1 1 1 1 1 1 1 = ⟨0, 2, 5⟩ ∧ step 0 5 0 6 1 1 1 1 1 1 1 = ⟨0, 0, 5⟩ ∧
      step 1 5 5 6 1 1 1 1 1 1 1 = ⟨0, 1, 5⟩ ∧ step top 5 1 6 1 1 1 1 1 1 1 = ⟨0, top, 5⟩ ∧
      step 0 5 1 6 5 5 5 5 5 5 5 = ⟨1, 1, 6⟩ ∧
      step 1 (top - 1) 4 top 1 1 1 1 1 1 1 = ⟨1, 0, top⟩ ∧
      step 1 top 4 top 1 1 1 1 1 1 1 = ⟨2, 1, top⟩ ∧
      step 0 top 3 0 1 1 1 1 1 1 1 = ⟨1, 0, top⟩ := by
  decide

/-- Complete evidence through FacilityPlan's calls for the opening of airport 10, runway 4, at
version 7, from closure word 1 and current version 6: airport management (actor 1), the exact
report, the tower supervisor's selection with every finding met, and one known factor that was
considered, forward.  A report of change number 6, of airport 11, of runway 5, or of a closing
(action 2), an air traffic control actor (3), another person as selector (3), an affected
facility without coordination, competing wind considerations not preferred, procedures that do
not comply, and a known factor not considered each withhold (code 2).  An actor word 6 and a
factor item 9 are malformed and give code 0. -/
theorem evidence :
    let e : Evidence := ⟨1, 10, 4, 7, 1, 1, 0, 0, 0, 0, 0, 1, [(1, 1, 1, 1)]⟩
    let call (e : Evidence) :=
      (step 1 6 4 7 (FacilityPlan.authority 0 e.actor).a
        (FacilityPlan.report 0 10 4 7 1 e.airport e.runway e.number e.action).a
        (FacilityPlan.selection 0 e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).a
        (FacilityPlan.selection 0 e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).b
        (FacilityPlan.selection 0 e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).c
        (FacilityPlan.selection 0 e.selector e.delegation e.affected e.coordinated e.competing
          e.windFirst e.compliant).d
        (factorsWord e)).code
    call e = 1 ∧ call { e with number := 6 } = 2 ∧ call { e with airport := 11 } = 2 ∧
      call { e with runway := 5 } = 2 ∧ call { e with action := 2 } = 2 ∧
      call { e with actor := 3 } = 2 ∧ call { e with selector := 3 } = 2 ∧
      call { e with affected := 1 } = 2 ∧ call { e with competing := 1 } = 2 ∧
      call { e with compliant := 0 } = 2 ∧ call { e with factors := [(1, 1, 1, 0)] } = 2 ∧
      call { e with actor := 6 } = 0 ∧ call { e with factors := [(1, 9, 1, 1)] } = 0 := by
  decide

#print axioms late
#print axioms nonactive
#print axioms directions
#print axioms selection
#print axioms findings
#print axioms replay
#print axioms retry
#print axioms extremes
#print axioms words
#print axioms evidence

end Demos.ATC.Reopening.Cases
