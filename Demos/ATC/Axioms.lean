module

public import Demos.ATC.Cases
public import Demos.ATC.VortexProof
public import Demos.ATC.SpacingProof
public import Demos.ATC.TaxiCoverage
public import Demos.ATC.TaxiHost
public import Demos.ATC.IssuedHost
public import Demos.ATC.IssuedStop
public import Demos.ATC.StopRelease
public import Demos.ATC.IssuedCases
public import Demos.ATC.TaxiCases
public import Demos.ATC.TimedFootprint
public import Demos.ATC.Findings
public import Demos.ATC.Readback
import Lean

/-! Audit every visible ATC declaration.  Imported theorems can appear as
axiom constants in a module.  Filtering for theorem bodies would skip them. -/

open Lean Elab Command in
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let declarations := env.constants.toList.filterMap fun (n, _) =>
    if (`Demos.ATC).isPrefixOf (privateToUserName n) then some n else none
  unless declarations.contains ``Demos.ATC.run_sound do
    throwError "Missing Demos.ATC.run_sound in the axiom audit"
  for n in declarations do
    for ax in ← collectAxioms n do
      unless permitted.contains ax do
        throwError "{n} uses forbidden axiom {ax}"
  logInfo m!"Checked the axiom dependencies of {declarations.length} ATC declarations"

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
#print axioms Demos.ATC.Stream.Fields.plan_injective
#print axioms Demos.ATC.Stream.Fields.valid_iff
#print axioms Demos.ATC.Stream.Fields.samePlan_eq
#print axioms Demos.ATC.Stream.decode_gap
#print axioms Demos.ATC.Stream.reply_injective
#print axioms Demos.ATC.Stream.advance_eq
#print axioms Demos.ATC.Stream.pack_spec
#print axioms Demos.ATC.Stream.process_eq
#print axioms Demos.ATC.Stream.bad_state
#print axioms Demos.ATC.Stream.trace_eq
#print axioms Demos.ATC.Stream.stream_sound
#print axioms Demos.ATC.Stream.next_accepted
#print axioms Demos.ATC.Wake.assess_iff
#print axioms Demos.ATC.Wake.hold_exact
#print axioms Demos.ATC.Words.crossingMet_iff
#print axioms Demos.ATC.Words.crossing_eq
#print axioms Demos.ATC.Words.crossing_check
#print axioms Demos.ATC.Words.crossing_iff
#print axioms Demos.ATC.Words.crossing_reachable
#print axioms Demos.ATC.Words.crossing_positive
#print axioms Demos.ATC.Words.wakeMet_iff
#print axioms Demos.ATC.Words.classWords
#print axioms Demos.ATC.Words.classOf_classWord
#print axioms Demos.ATC.Words.classWord_classOf
#print axioms Demos.ATC.Words.wakeMet_true
#print axioms Demos.ATC.Words.wake_iff
#print axioms Demos.ATC.Words.wake_word
#print axioms Demos.ATC.Words.wake_assess
#print axioms Demos.ATC.Words.wake_boundary
#print axioms Demos.ATC.Cases.scenario_answers
#print axioms Demos.ATC.Cases.wake_threshold
#print axioms Demos.ATC.Authority.refused_unchanged
#print axioms Demos.ATC.Authority.local_step
#print axioms Demos.ATC.Authority.active_cons
#print axioms Demos.ATC.Authority.enabled_iff
#print axioms Demos.ATC.Authority.answer_iff
#print axioms Demos.ATC.Authority.commit_represents
#print axioms Demos.ATC.Authority.execute_sound
#print axioms Demos.ATC.Authority.next_iff
#print axioms Demos.ATC.Authority.exclusive
#print axioms Demos.ATC.Authority.intervening_release
#print axioms Demos.ATC.Authority.local_safe
#print axioms Demos.ATC.Authority.outstanding_active
#print axioms Demos.ATC.Authority.outstanding_blocks_grant
#print axioms Demos.ATC.Recovery.ordered_iff
#print axioms Demos.ATC.Recovery.restore_iff
#print axioms Demos.ATC.Recovery.receive_next
#print axioms Demos.ATC.Recovery.restore_next
#print axioms Demos.ATC.Recovery.stale
#print axioms Demos.ATC.Recovery.blocked_stays
#print axioms Demos.ATC.Recovery.resume
#print axioms Demos.ATC.Recovery.restart
#print axioms Demos.ATC.Recovery.duplicate_iff
#print axioms Demos.ATC.Recovery.blocked_stream
#print axioms Demos.ATC.Recovery.invalid_blocks
#print axioms Demos.ATC.Recovery.consume_history
#print axioms Demos.ATC.Recovery.processed_iff
#print axioms Demos.ATC.Recovery.stream_sound
#print axioms Demos.ATC.Shared.Slot.canonical_iff
#print axioms Demos.ATC.Shared.Slot.read_injective
#print axioms Demos.ATC.Shared.select_eq
#print axioms Demos.ATC.Shared.advance_frame
#print axioms Demos.ATC.Shared.resolve
#print axioms Demos.ATC.Shared.shared_agrees
#print axioms Demos.ATC.Shared.shared_rejects
#print axioms Demos.ATC.Shared.shared_storage
#print axioms Demos.ATC.Shared.shared_allows
#print axioms Demos.ATC.Shared.represented_empty
#print axioms Demos.ATC.Shared.represented_exists
#print axioms Demos.ATC.Shared.Storage.empty_represents
#print axioms Demos.ATC.Shared.Invocation.ofTable_bound
#print axioms Demos.ATC.Shared.Invocation.selected
#print axioms Demos.ATC.Shared.Storage.Represents.load
#print axioms Demos.ATC.Shared.Storage.Represents.preserve
#print axioms Demos.ATC.Shared.Storage.Represents.accountsFor
#print axioms Demos.ATC.Routing.Designator.reciprocal_runway
#print axioms Demos.ATC.Routing.Designator.reciprocal_reciprocal
#print axioms Demos.ATC.Routing.Designator.reciprocal_ne
#print axioms Demos.ATC.Routing.validate_iff
#print axioms Demos.ATC.Routing.validate_eq_none
#print axioms Demos.ATC.Routing.route_vertices
#print axioms Demos.ATC.Routing.route_append_iff
#print axioms Demos.ATC.Routing.crossings_eq
#print axioms Demos.ATC.Routing.route_nil_iff
#print axioms Demos.ATC.Routing.taxi_step_iff
#print axioms Demos.ATC.Routing.requirement_step_iff
#print axioms Demos.ATC.Routing.plan_assignment
#print axioms Demos.ATC.Routing.Cases.reciprocal_names
#print axioms Demos.ATC.Routing.Cases.circuit_twice
#print axioms Demos.ATC.Routing.Cases.sink_route
#print axioms Demos.ATC.Routing.Cases.unknown_endpoint
#print axioms Demos.ATC.Routing.Cases.labelled_edges
#print axioms Demos.ATC.Routing.Cases.rejected
#print axioms Demos.ATC.Routing.Trip.check_iff
#print axioms Demos.ATC.Routing.reported_iff
#print axioms Demos.ATC.Routing.mayCross_iff
#print axioms Demos.ATC.Routing.eligible_step
#print axioms Demos.ATC.Transfer.criteria_iff
#print axioms Demos.ATC.Transfer.reply_iff
#print axioms Demos.ATC.Transfer.history
#print axioms Demos.ATC.Transfer.next_iff
#print axioms Demos.ATC.Transfer.contact_keeps_control
#print axioms Demos.ATC.Readback.other_key
#print axioms Demos.ATC.Readback.update_status
#print axioms Demos.ATC.Readback.duties
#print axioms Demos.ATC.Findings.characterize
#print axioms Demos.ATC.Findings.unknown_iff
#print axioms Demos.ATC.Findings.endorse_iff
#print axioms Demos.ATC.Findings.deadline_iff
#print axioms Demos.ATC.Footprint.passage
#print axioms Demos.ATC.Footprint.assess_iff
#print axioms Demos.ATC.Footprint.clock_exact
#print axioms Demos.ATC.Footprint.timed_iff_beyond
#print axioms Demos.ATC.Routing.route_walk
#print axioms Demos.ATC.Taxi.run_iff
#print axioms Demos.ATC.Taxi.prefix_iff
#print axioms Demos.ATC.Taxi.judged_unique
#print axioms Demos.ATC.Taxi.deviated_first
#print axioms Demos.ATC.Taxi.complete_trip
#print axioms Demos.ATC.Taxi.eligible_iff
#print axioms Demos.ATC.Taxi.clears_iff
#print axioms Demos.ATC.Taxi.Cases.exception_grants_nothing
#print axioms Demos.ATC.Issued.prefix_agrees
#print axioms Demos.ATC.Issued.free_run_iff
#print axioms Demos.ATC.Issued.grant_iff
#print axioms Demos.ATC.Issued.joint_exclusive
#print axioms Demos.ATC.Issued.completion_restores
#print axioms Demos.ATC.Issued.stop_restores
#print axioms Demos.ATC.Issued.judge_grant_iff
#print axioms Demos.ATC.Issued.optional_issue_reservation
#print axioms Demos.ATC.Issued.complete_strip
#print axioms Demos.ATC.Issued.stop_iff
#print axioms Demos.ATC.Issued.retire_iff
#print axioms Demos.ATC.Issued.stop_effect
#print axioms Demos.ATC.Issued.next_grant
#print axioms Demos.ATC.Issued.closeStop_history
#print axioms Demos.ATC.Issued.observe_replay
#print axioms Demos.ATC.Issued.unresolved_replay
#print axioms Demos.ATC.Issued.valid_iff
#print axioms Demos.ATC.Issued.Slots.Represents.verdict
#print axioms Demos.ATC.Issued.shared_fold
#print axioms Demos.ATC.Issued.shared_book
#print axioms Demos.ATC.Issued.fold_perm
#print axioms Demos.ATC.Issued.judge_fold
#print axioms Demos.ATC.Taxi.taxi_step
#print axioms Demos.ATC.Taxi.feed_judged
#print axioms Demos.ATC.Taxi.issueCalls_iff
#print axioms Demos.ATC.Taxi.linked
#print axioms Demos.ATC.Taxi.host_faithful
#print axioms Demos.ATC.Taxi.history_words
#print axioms Demos.ATC.Taxi.complete_words
#print axioms Demos.ATC.Taxi.due_words
#print axioms Demos.ATC.Taxi.covered_iff
#print axioms Demos.ATC.Issued.shared_saves
#print axioms Demos.ATC.Issued.strip_eq_max
#print axioms Demos.ATC.Spacing.srs_iff
#print axioms Demos.ATC.Spacing.same_exact
#print axioms Demos.ATC.Spacing.converge_exact
#print axioms Demos.ATC.Spacing.paths_exact
#print axioms Demos.ATC.Vortex.geometry_exact
#print axioms Demos.ATC.Vortex.seconds_exact
#print axioms Demos.ATC.Vortex.elapsed_exact
#print axioms Demos.ATC.Vortex.exception_exact
