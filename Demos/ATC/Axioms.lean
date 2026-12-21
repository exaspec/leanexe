module

public import Demos.ATC.Cases
import Lean

/-! Audit every theorem in the ATC namespace, including generated lemmas.
The named reports also give a short list of entry points for proof replay. -/

open Lean Elab Command in
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let theorems := env.constants.toList.filterMap fun (n, info) =>
    if (`Demos.ATC).isPrefixOf n && info matches .thmInfo _ then some n else none
  if theorems.isEmpty then throwError "No ATC theorems to check"
  for n in theorems do
    for ax in ← collectAxioms n do
      unless permitted.contains ax do
        throwError "{n} uses forbidden axiom {ax}"
  logInfo m!"Checked the axiom dependencies of {theorems.length} ATC theorems"

#print axioms Demos.ATC.authorize_iff
#print axioms Demos.ATC.run_sound
#print axioms Demos.ATC.no_conflicting_authorizations
#print axioms Demos.ATC.crossing_authorized
#print axioms Demos.ATC.departure_identity
#print axioms Demos.ATC.crossing_possible
#print axioms Demos.ATC.completion_order
#print axioms Demos.ATC.readback_obligations
#print axioms Demos.ATC.gap_blocks
#print axioms Demos.ATC.journal_after_gap
#print axioms Demos.ATC.outstanding_after_gap
#print axioms Demos.ATC.crossing_evidence
#print axioms Demos.ATC.Wake.assess_iff
#print axioms Demos.ATC.Wake.hold_exact
#print axioms Demos.ATC.Words.crossingMet_iff
#print axioms Demos.ATC.Words.crossing_eq
#print axioms Demos.ATC.Words.crossing_check
#print axioms Demos.ATC.Words.crossing_iff
#print axioms Demos.ATC.Words.crossing_reachable
#print axioms Demos.ATC.Words.crossing_positive
#print axioms Demos.ATC.Words.wakeMet_iff
#print axioms Demos.ATC.Cases.scenario_answers
