module

public import Demos.ATC.ArrivalProof

@[expose] public section

/-! Kernel tests of the arrival crossing criteria.  Each test states the expected words twice:
once for the reference evaluator, which decides the specification through the splits of the
record, and once for the checker.  A result is the stage and the outcomes of (a), (b), (c),
(g)(3), and their disjunction: stage 1 awaits the marking crossing, 2 follows it, 3 follows the
completion, and 4 marks a malformed record; outcome 1 is met, 2 failed, and 3 pending.  Keys 1
and 2 are abstract interaction keys. -/

namespace Demos.ATC.Arrival.Cases

open Fact

abbrev Result := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- The checker's assessment after the calls for `fs`, all observed for key 1. -/
def check (fs : List Fact) : Result :=
  assess (trace 1 ((fs.map fun f => (⟨1, f⟩ : Observation)).map Observation.words))

/-- The reference assessment of the same facts. -/
def spec (fs : List Fact) : Result := reference fs

/-- The replies of the checker to the calls for `h`, in order, for the key `k`. -/
def replies (k : UInt64) (h : List Observation) : List UInt64 :=
  (h.foldl (fun (acc : UInt64 × List UInt64) o =>
    let r := observe k acc.1 o.key (tag o.fact)
    (r.1, acc.2 ++ [r.2])) (0, [])).2

/-- The replies that `reply` specifies for the calls for `rest` after `past`. -/
def specReplies (k : UInt64) : List Observation → List Observation → List UInt64
  | _, [] => []
  | past, o :: rest => reply k (facts k past) o :: specReplies k (past ++ [o]) rest

def one (fs : List Fact) : List Observation := fs.map fun f => ⟨1, f⟩

/-- The reference and the checker both give `r` for the facts `fs` of key 1. -/
def gives (fs : List Fact) (r : Result) : Bool := spec fs == r && check fs == r

/-- The checker's replies and the specified replies to the calls for `h` of key `k` are both
`rs`. -/
def answers (k : UInt64) (h : List Observation) (rs : List UInt64) : Bool :=
  replies k h == rs && specReplies k [] h == rs

/-! ## A dated record

On March 22, 2026, at LaGuardia, the controller issued a crossing to a vehicle at 23:37:04.  The
crew's readback and the vehicle's start of movement followed at 23:37:07.  The arrival crossed
the landing threshold at 23:37:11 while the vehicle still approached the runway.  By 23:37:17 the
vehicle's entry was recorded and the arrival had touched down short of the point.  No earlier
passage of the point, completed landing roll, or land and hold short arrangement is on record.
The source is the preliminary account of NTSB DCA26MA161, pages 3 and 4, which reports evidence
and makes no finding about cause or legal liability.  The order of entry and touchdown within
the second at 23:37:17 is not established, so both orders are possible histories. -/

def dated : List Fact := [clearance, readback, motion, threshold, marking, touchdown]
def datedSwapped : List Fact := [clearance, readback, motion, threshold, touchdown, marking]

/-- No alternative is met in either order.  Before entry, (a) has already failed and the
others await the marking crossing. -/
theorem dated_case :
    gives dated (2, 2, 2, 2, 2, 2) ∧
      gives datedSwapped (2, 2, 2, 2, 2, 2) ∧
      gives (dated.take 3) (1, 3, 3, 3, 3, 3) ∧
      gives (dated.take 4) (1, 2, 3, 3, 3, 3) ∧
      answers 1 (one dated) [1, 1, 1, 1, 1, 1] := by
  decide +kernel

/-- A counterfactual: the vehicle completes the crossing before the threshold. -/
def completedFirst : List Fact :=
  [clearance, readback, motion, marking, completion, threshold, touchdown]

theorem completed_first_case :
    gives completedFirst (3, 1, 2, 2, 2, 1) ∧
      gives (completedFirst.take 4) (2, 3, 2, 2, 2, 3) := by
  decide +kernel

/-- Counterfactuals with a stop instruction: after entry the vehicle stops on the runway
without vacating it, and before entry it stops short.  A stop is no completion, and a record
without a marking crossing awaits the trigger. -/
def stoppedOn : List Fact := [clearance, readback, motion, marking, stop, threshold, touchdown]
def stoppedShort : List Fact := [clearance, readback, motion, stop, threshold, touchdown]

theorem stop_cases :
    gives stoppedOn (2, 2, 2, 2, 2, 2) ∧
      gives (stoppedOn.take 5) (2, 3, 2, 2, 2, 3) ∧
      gives stoppedShort (1, 2, 3, 3, 3, 3) := by
  decide +kernel

/-! ## Each alternative alone -/

theorem only_completed_first :
    gives [marking, completion, threshold] (3, 1, 2, 2, 2, 1) ∧
      gives [marking, completion] (3, 1, 2, 2, 2, 1) ∧
      gives [marking, threshold, completion] (3, 2, 2, 2, 2, 2) := by
  decide +kernel

theorem only_passed :
    gives [threshold, passed, marking] (2, 2, 1, 2, 2, 1) ∧
      gives [threshold, marking, passed] (2, 2, 2, 2, 2, 2) := by
  decide +kernel

theorem only_holding_short :
    gives [threshold, touchdown, rollout, holdAck, marking] (2, 2, 2, 1, 2, 1) ∧
      gives [threshold, holdAck, touchdown, rollout, marking] (2, 2, 2, 1, 2, 1) ∧
      gives [threshold, rollout, exitAck, marking] (2, 2, 2, 1, 2, 1) ∧
      gives [threshold, exitSeen, rollout, marking] (2, 2, 2, 1, 2, 1) := by
  decide +kernel

/-- With the threshold still ahead, (a) is pending and the disjunction is met by (g)(3). -/
theorem only_land_and_hold_short :
    gives [lahsoAck, beyond, informed, marking] (2, 3, 2, 2, 1, 1) ∧
      gives [informed, lahsoAck, beyond, marking, threshold] (2, 2, 2, 2, 1, 1) := by
  decide +kernel

/-- Two alternatives met at once. -/
theorem two_alternatives :
    gives [threshold, passed, rollout, holdAck, marking] (2, 2, 1, 1, 2, 1) := by
  decide +kernel

/-! ## Missing evidence -/

/-- Touchdown alone does not complete the landing roll, a landing roll completed after the
marking crossing comes too late, an unacknowledged instruction is no acknowledgment, and each
part of (g)(3) is required. -/
theorem missing_evidence :
    gives [threshold, touchdown, holdAck, marking] (2, 2, 2, 2, 2, 2) ∧
      gives [threshold, holdAck, marking, rollout] (2, 2, 2, 2, 2, 2) ∧
      gives [threshold, rollout, instructed, marking] (2, 2, 2, 2, 2, 2) ∧
      gives [threshold, lahsoAck, beyond, marking] (2, 2, 2, 2, 2, 2) ∧
      gives [threshold, lahsoAck, informed, marking] (2, 2, 2, 2, 2, 2) ∧
      gives [threshold, beyond, informed, marking] (2, 2, 2, 2, 2, 2) := by
  decide +kernel

/-- With the threshold ahead and every ordinary antecedent missing, (a) keeps the disjunction
pending after entry. -/
theorem pending_after_entry :
    gives [lahsoAck, beyond, marking] (2, 3, 2, 2, 2, 3) := by
  decide +kernel

/-- All antecedents without a marking crossing await the trigger: nothing is met. -/
theorem awaiting_trigger :
    gives [passed, rollout, holdAck, lahsoAck, beyond, informed] (1, 3, 3, 3, 3, 3) := by
  decide +kernel

/-! ## Late and early antecedents -/

/-- An acknowledgment after the marking crossing repairs nothing, and its reply is 4.  The same
acknowledgment at its place before the crossing, as a corrected record evaluated from its start,
meets (c). -/
theorem late_and_early :
    gives [threshold, rollout, marking, holdAck] (2, 2, 2, 2, 2, 2) ∧
      answers 1 (one [threshold, rollout, marking, holdAck]) [1, 1, 1, 4] ∧
      gives [threshold, rollout, holdAck, marking] (2, 2, 2, 1, 2, 1) ∧
      gives [marking, informed, beyond, lahsoAck, passed] (2, 3, 2, 2, 2, 3) ∧
      answers 1 (one [marking, informed, beyond, lahsoAck, passed]) [1, 4, 4, 4, 4] := by
  decide +kernel

/-! ## Duplicate and out-of-order observations -/

theorem malformed_records :
    gives [marking, marking] (4, 0, 0, 0, 0, 0) ∧
      gives [threshold, marking, threshold] (4, 0, 0, 0, 0, 0) ∧
      gives [marking, completion, completion] (4, 0, 0, 0, 0, 0) ∧
      gives [completion] (4, 0, 0, 0, 0, 0) ∧
      gives [completion, marking, threshold] (4, 0, 0, 0, 0, 0) ∧
      answers 1 (one [marking, completion, marking, passed]) [1, 1, 3, 3] := by
  decide +kernel

/-- Repeated antecedents and repeated observations without effect are well formed. -/
theorem repeated_antecedents :
    gives [holdAck, holdAck, rollout, rollout, clearance, clearance, marking]
      (2, 3, 2, 1, 2, 1) := by
  decide +kernel

/-! ## Several keys -/

/-- Two vehicles of a convoy with keys 1 and 2 cross ahead of one arrival.  The host delivers
the threshold crossing to both keys.  The second vehicle's completion does not finish the
first vehicle's crossing. -/
def convoy : List Observation :=
  [⟨1, marking⟩, ⟨2, marking⟩, ⟨2, completion⟩, ⟨1, threshold⟩, ⟨2, threshold⟩]

theorem convoy_case :
    (assess (trace 1 (convoy.map Observation.words)) == (2, 2, 2, 2, 2, 2) &&
      reference (facts 1 convoy) == (2, 2, 2, 2, 2, 2) &&
      assess (trace 2 (convoy.map Observation.words)) == (3, 1, 2, 2, 2, 1) &&
      reference (facts 2 convoy) == (3, 1, 2, 2, 2, 1)) ∧
      answers 1 convoy [1, 2, 2, 1, 2] := by
  decide +kernel

/-! ## Words outside the domain -/

theorem invalid_words :
    (observe 1 0 1 0 == (0, 0) && observe 1 0 1 18 == (0, 0) &&
      observe 1 4096 1 1 == (4096, 0) && observe 1 2 1 1 == (2, 0) &&
      observe 1 1025 1 1 == (1025, 0) && observe 1 0 2 1 == (0, 2)) ∧
    (assess 2 == (0, 0, 0, 0, 0, 0) && assess 1025 == (0, 0, 0, 0, 0, 0) &&
      assess 2048 == (0, 0, 0, 0, 0, 0) && assess 1024 == (4, 0, 0, 0, 0, 0) &&
      assess 0 == (1, 3, 3, 3, 3, 3)) := by
  decide +kernel

end Demos.ATC.Arrival.Cases
