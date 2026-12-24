module

public import Demos.ATC.VehicleStopExport

@[expose] public section

/-! Cases of the post-stop restriction.  The vehicle 7 has visits 70 to 77 on runway A, whose
airport and strip words are 1 and 4, and its route crossed no runway first.  The vehicle 8 has
visit 80 on runway A after crossing another runway.  Runway B has the words 1 and 13, and runway C,
which intersects A, the words 2 and 9.  The vehicle 9 has visit 90 on runway A.

For each scenario, `trace` gives the three result words of each call of `observe` in order, from
the state word 1, and `specTrace` gives, for the history of the events so far, the state word that
`layout` reads from the specification's predicates and the codes of `judged` for the bar and the
violation; the two agree, and both equal the words that the scenario states.  The record theorems
state the combined criterion with `Convoy.Authorized` on the records of the stopped work and the
coverage scenarios and on a record with no access basis. -/

namespace Demos.ATC.VehicleStop.Cases

open Demos.ATC.Convoy (Binding)
open Demos.ATC.VehicleStop.Words
open Demos.ATC.Convoy.Words (runwayOf)

/-- The words of a visit of runway A. -/
def onA (participant key previous : UInt64) : Visit := ⟨participant, key, 1, 4, previous⟩

def ev (participant visit : UInt64) (x : Signal) : Input := ⟨participant, visit, x⟩

def stop (p k : UInt64) : Input := ev p k (.convoy .stopCall)
def freshA (p k : UInt64) : Input := ev p k (.fresh 1 4)
def crossA (p k : UInt64) : Input := ev p k (.convoy (.cross 1 4))
def entry (p k : UInt64) : Input := ev p k (.convoy .entered)
def propose (p k : UInt64) : Input := ev p k (.convoy .proposed)

/-- The three result words of each call, from the state word 1. -/
def trace (v : Visit) (is : List Input) : List (UInt64 × UInt64 × UInt64) :=
  (is.foldl (fun (acc : UInt64 × List (UInt64 × UInt64 × UInt64)) i =>
    let out := observe v.participant v.key v.airport v.strip v.previous acc.1 i.signal.tag
      i.participant i.visit i.signal.runway.1 i.signal.runway.2
    (out.1, acc.2 ++ [out])) (1, [])).2

/-- The state word that the specification gives evidence: bit `j` for each record that it may
stand for, with `j` the sum of 1 for the record of the previous crossing, 2 for `Barred`, and 4
for `Violation` of that record. -/
def layout (b : Binding UInt64) (es : List Evidence) : UInt64 :=
  (completions es).foldl (fun m fs => m ||| ((1 : UInt64) <<<
    ((if Item.fact .prior ∈ fs then 1 else 0) +
      (if Barred b.runway b.predecessor fs then 2 else 0) +
      (if Violation b.runway b.predecessor fs then 4 else 0)))) 0

/-- The state word and the codes of the specification after each event, for the binding of the
visit's words. -/
def specTrace (v : Visit) (is : List Input) : List (UInt64 × UInt64 × UInt64) :=
  let b := v.binding
  (List.range is.length).map fun n =>
    let es := evidence b ((is.take (n + 1)).map Input.event)
    (layout b es, (judged (Barred b.runway b.predecessor) es).code,
      (judged (Violation b.runway b.predecessor) es).code)

/-! ## Scenarios -/

/-- Stopped work: the vehicle works on A, a proposed entry meets the rule, a stop transmission
bars it, the vehicle's readback does not lift it, a proposed entry fails, the vehicle enters
anyway, a fresh instruction lifts the bar, and a later entry meets the rule while the violation
stays. -/
def stoppedWork : List Input :=
  [ev 7 70 (.convoy (.work 1 4)), propose 7 70, stop 7 70, ev 7 70 (.convoy .readback),
    propose 7 70, entry 7 70, freshA 7 70, entry 7 70]

def stoppedWorkWords : List (UInt64 × UInt64 × UInt64) :=
  [(1, 1, 1), (1, 1, 1), (4, 2, 1), (4, 2, 1), (4, 2, 1), (64, 2, 2), (16, 1, 2), (16, 1, 2)]

/-- Coverage: the vehicle's work on C covers crossing A, and a stop bars it.  A fresh instruction
to the vehicle 9, one to the vehicle 7 on its visit 72, and one to the vehicle 7 for runway B
change nothing; the entry is a violation.  A fresh instruction for A lifts the bar, and a second
entry meets the rule. -/
def coverage : List Input :=
  [ev 7 71 (.convoy (.cover 2 9)), stop 7 71, freshA 9 90, freshA 7 72,
    ev 7 71 (.fresh 1 13), entry 7 71, freshA 7 71, entry 7 71]

def coverageWords : List (UInt64 × UInt64 × UInt64) :=
  [(1, 1, 1), (4, 2, 1), (4, 2, 1), (4, 2, 1), (4, 2, 1), (64, 2, 2), (16, 1, 2), (16, 1, 2)]

/-- Repeated stops: a closure of A with its letter of agreement, a stop, a fresh instruction, and a
second stop, which bars again.  Work on A, coverage by work on C, a restriction, a cancellation,
a letter of agreement and a closure of A, the reopening, an emergency call, the vehicle's
acknowledgment, a verified stop short, the release reports, and a proposal lift nothing; a
crossing instruction for A lifts the bar, and the entry meets the rule. -/
def repeated : List Input :=
  [ev 7 73 (.convoy (.closed 1 4)), ev 7 73 (.convoy (.loa 1 4)), stop 7 73, freshA 7 73,
    stop 7 73, ev 7 73 (.convoy (.work 1 4)), ev 7 73 (.convoy (.cover 2 9)),
    ev 7 73 (.convoy .restrict), ev 7 73 (.convoy .cancel), ev 7 73 (.convoy (.loa 1 4)),
    ev 7 73 (.convoy (.closed 1 4)), ev 7 73 (.convoy (.reopened 1 4)),
    ev 7 73 (.convoy .emergencyCall), ev 7 73 (.convoy .acknowledge),
    ev 7 73 (.convoy .stopShort), ev 7 73 (.convoy .completionReport),
    ev 7 73 (.convoy .stopReport), propose 7 73, crossA 7 73, entry 7 73]

def repeatedWords : List (UInt64 × UInt64 × UInt64) :=
  [(1, 1, 1), (1, 1, 1), (4, 2, 1), (1, 1, 1)] ++ List.replicate 14 (4, 2, 1) ++
    [(1, 1, 1), (1, 1, 1)]

/-- Attribution: after a stop, a fresh instruction to the vehicle 9 with no visit key and one to
the vehicle 7 on its visit 72 concern other visits and change nothing.  One that names the visit's
key with the vehicle 9 contradicts the binding and leaves the rule unknown, and the entry is then
possibly a violation. -/
def attribution : List Input :=
  [stop 7 76, freshA 9 0, freshA 7 72, freshA 9 76, entry 7 76]

def attributionWords : List (UInt64 × UInt64 × UInt64) :=
  [(4, 2, 1), (4, 2, 1), (4, 2, 1), (5, 3, 1), (65, 3, 3)]

/-- Missing and contradictory names, each from a state that it changes: a stop that names the
visit's key with the vehicle 9 may bar the visit, a fresh instruction to the vehicle 7 lifts that
possible bar, a known stop bars it, a fresh instruction with the participant missing may lift it,
and an entry with the participant missing may be a violation. -/
def missing : List Input :=
  [freshA 7 77, stop 9 77, freshA 7 77, stop 7 77, freshA 0 77, entry 0 77]

def missingWords : List (UInt64 × UInt64 × UInt64) :=
  [(1, 1, 1), (5, 3, 1), (1, 1, 1), (4, 2, 1), (5, 3, 1), (69, 3, 3)]

/-- An incomplete record: after a stop, a fresh instruction to the vehicle 7 whose visit the host
could not resolve leaves the rule unknown, as do one whose participant it could not resolve and
one that names the visit's key with the vehicle 9, which contradicts the binding.  The first entry
is then possibly a violation.  A known fresh instruction lifts the bar, and the violation finding
stays unknown.  A stop and an entry with every name missing, or with the participant missing, may
concern the visit and leave both findings unknown. -/
def incomplete : List Input :=
  [ev 7 74 (.convoy (.work 1 4)), stop 7 74, freshA 7 0, propose 7 74, freshA 0 74, freshA 9 74,
    entry 7 74, freshA 7 74, stop 0 0, entry 0 74]

def incompleteWords : List (UInt64 × UInt64 × UInt64) :=
  [(1, 1, 1), (4, 2, 1), (5, 3, 1), (5, 3, 1), (5, 3, 1), (5, 3, 1), (65, 3, 3), (17, 1, 3),
    (85, 3, 3), (85, 3, 3)]

/-- A premature crossing instruction: the vehicle 8 crosses another runway before A.  After a
stop, a crossing instruction for A before the record of the previous crossing lifts nothing.
After that record, a crossing instruction for A with a missing strip word leaves the rule unknown,
and a crossing instruction for A lifts the bar. -/
def premature : List Input :=
  [stop 8 80, crossA 8 80, ev 8 80 (.convoy .prior), ev 8 80 (.convoy (.cross 1 0)),
    crossA 8 80, entry 8 80]

def prematureWords : List (UInt64 × UInt64 × UInt64) :=
  [(4, 2, 1), (4, 2, 1), (8, 2, 1), (10, 3, 1), (2, 1, 1), (2, 1, 1)]

/-- Unrelated events and a group: stops to the vehicle 9 and to the vehicle 7 on its visit 72,
and a readback by the vehicle 9, leave the visit 75 unbarred.  After a stop to each, one fresh
instruction to the vehicles 7 and 9, recorded as one event for each addressed visit, lifts the bar
of each visit only through its own event, and both entries meet the rule. -/
def group : List Input :=
  [stop 9 90, stop 7 72, ev 9 90 (.convoy .readback), propose 7 75, stop 7 75, freshA 9 90,
    freshA 7 75, entry 7 75, entry 9 90]

def groupWords : List (UInt64 × UInt64 × UInt64) :=
  [(1, 1, 1), (1, 1, 1), (1, 1, 1), (1, 1, 1), (4, 2, 1), (4, 2, 1), (1, 1, 1), (1, 1, 1),
    (1, 1, 1)]

def groupWordsNine : List (UInt64 × UInt64 × UInt64) :=
  [(4, 2, 1), (4, 2, 1), (4, 2, 1), (4, 2, 1), (4, 2, 1), (1, 1, 1), (1, 1, 1), (1, 1, 1),
    (1, 1, 1)]

/-- The premature scenario under the other binding of the route: without a previous runway the
first crossing instruction lifts the bar, so a host that cannot tell the route reports the rule
for an entry after it as unknown. -/
def prematureUnbound : List (UInt64 × UInt64 × UInt64) :=
  [(4, 2, 1), (1, 1, 1), (2, 1, 1), (2, 1, 1), (2, 1, 1), (2, 1, 1)]

/-! ## The calls against the specification -/

theorem stoppedWork_words :
    trace (onA 7 70 0) stoppedWork = stoppedWorkWords ∧
      specTrace (onA 7 70 0) stoppedWork = stoppedWorkWords := by
  constructor <;> decide +kernel

theorem coverage_words :
    trace (onA 7 71 0) coverage = coverageWords ∧
      specTrace (onA 7 71 0) coverage = coverageWords := by
  constructor <;> decide +kernel

theorem repeated_words :
    trace (onA 7 73 0) repeated = repeatedWords ∧
      specTrace (onA 7 73 0) repeated = repeatedWords := by
  constructor <;> decide +kernel

theorem attribution_words :
    trace (onA 7 76 0) attribution = attributionWords ∧
      specTrace (onA 7 76 0) attribution = attributionWords := by
  constructor <;> decide +kernel

theorem missing_words :
    trace (onA 7 77 0) missing = missingWords ∧
      specTrace (onA 7 77 0) missing = missingWords := by
  constructor <;> decide +kernel

theorem incomplete_words :
    trace (onA 7 74 0) incomplete = incompleteWords ∧
      specTrace (onA 7 74 0) incomplete = incompleteWords := by
  constructor <;> decide +kernel

theorem premature_words :
    trace (onA 8 80 1) premature = prematureWords ∧
      specTrace (onA 8 80 1) premature = prematureWords := by
  constructor <;> decide +kernel

theorem group_words :
    trace (onA 7 75 0) group = groupWords ∧ specTrace (onA 7 75 0) group = groupWords ∧
      trace (onA 9 90 0) group = groupWordsNine ∧
      specTrace (onA 9 90 0) group = groupWordsNine := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem premature_route :
    trace (onA 8 80 0) premature = prematureUnbound ∧
      specTrace (onA 8 80 0) premature = prematureUnbound ∧
      (trace (onA 8 80 0) premature)[1]? ≠ (trace (onA 8 80 1) premature)[1]? := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The actual call at the entry of the stopped work, on the state word that the earlier calls
returned, reports the violation as failed, and `Breach` fails on that history. -/
theorem stoppedWork_call (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit) :
    Answers compiled.module env store (onA 7 70 0) (run (onA 7 70 0) (stoppedWork.take 5))
        (entry 7 70).signal.tag (entry 7 70).participant (entry 7 70).visit
        (entry 7 70).signal.runway.1 (entry 7 70).signal.runway.2 (fun out => out.2.2 = 2) ∧
      Breach (onA 7 70 0).binding ((stoppedWork.take 5 ++ [entry 7 70]).map Input.event)
        .failed := by
  have s := series env store (onA 7 70 0) (by decide) _ (Visit.binds_binding _)
    (stoppedWork.take 5) (entry 7 70)
  have codes : (judged (Violation (onA 7 70 0).binding.runway (onA 7 70 0).binding.predecessor)
      (evidence (onA 7 70 0).binding ((stoppedWork.take 5 ++ [entry 7 70]).map Input.event))).code
        = 2 := by
    decide +kernel
  have br : Breach (onA 7 70 0).binding ((stoppedWork.take 5 ++ [entry 7 70]).map Input.event)
      .failed := by
    apply (judged_iff _ _).mpr
    revert codes
    cases judged (Violation (onA 7 70 0).binding.runway (onA 7 70 0).binding.predecessor)
      (evidence (onA 7 70 0).binding ((stoppedWork.take 5 ++ [entry 7 70]).map Input.event)) <;>
      decide
  refine ⟨s.mono fun _ _ ⟨hs, out, hv, _, _, b⟩ => ⟨hs, out, hv, ?_⟩, br⟩
  exact (b .failed).mpr br

/-! ## The combined criterion on records -/

def runwayA : Runway := runwayOf 1 4
def runwayC : Runway := runwayOf 2 9

/-- The record of the stopped work, with its convoy facts and the fresh instruction. -/
def workRecord : List Item :=
  [.fact (.work runwayA), .fact .proposed, .fact .stopCall, .fact .readback, .fact .proposed,
    .fact .entered, .fresh runwayA, .fact .entered]

/-- Work on A authorizes the first entry under the convoy model, the stop makes it a violation and
a combined conflict, and the fresh instruction permits the second entry; the violation remains. -/
theorem work_record :
    Convoy.Authorized runwayA false (convoy (workRecord.take 5)) ∧
      ¬Permitted runwayA false (workRecord.take 5) ∧
      Permitted runwayA false (workRecord.take 7) ∧
      ¬Convoy.Conflict runwayA false (convoy workRecord) ∧
      Violation runwayA false workRecord ∧ Conflict runwayA false workRecord := by
  decide +kernel

/-- The record of the coverage scenario as the visit 71 sees it: the fresh instructions to other
visits are records of those visits, and the fresh instruction for runway B, which the identity
check drops, stays here to show that it lifts nothing. -/
def coverRecord : List Item :=
  [.fact (.cover runwayC), .fact .stopCall, .fresh (runwayOf 1 13), .fact .entered,
    .fresh runwayA, .fact .entered]

theorem cover_record :
    Convoy.Covered (convoy (coverRecord.take 3)) ∧ ¬Permitted runwayA false (coverRecord.take 3) ∧
      Permitted runwayA false (coverRecord.take 5) ∧
      ¬Convoy.Conflict runwayA false (convoy coverRecord) ∧
      Violation runwayA false coverRecord ∧ Conflict runwayA false coverRecord := by
  decide +kernel

/-- A fresh instruction without an access basis permits no entry: after a stop and a fresh
instruction, an entry with no basis is a conflict of the convoy model and no violation. -/
theorem fresh_without_basis :
    ¬Barred runwayA false [.fact .stopCall, .fresh runwayA] ∧
      ¬Permitted runwayA false [.fact .stopCall, .fresh runwayA] ∧
      Conflict runwayA false [.fact .stopCall, .fresh runwayA, .fact .entered] ∧
      ¬Violation runwayA false [.fact .stopCall, .fresh runwayA, .fact .entered] := by
  decide +kernel

#print axioms stoppedWork_words
#print axioms coverage_words
#print axioms repeated_words
#print axioms attribution_words
#print axioms missing_words
#print axioms incomplete_words
#print axioms premature_words
#print axioms group_words
#print axioms premature_route
#print axioms stoppedWork_call
#print axioms work_record
#print axioms cover_record
#print axioms fresh_without_basis

end Demos.ATC.VehicleStop.Cases
