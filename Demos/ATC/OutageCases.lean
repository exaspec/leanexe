module

public import Demos.ATC.OutageProof

@[expose] public section

/-! Cases of the outage evidence.  Each case states, for a stream of events, the outcomes that the
specification gives the findings of a change's record and the words that `outage` returns after
the stream, so that a wrong specification and a wrong program both fail.  The proposal cases state
`Proposal` with `Demos.ATC.Rescue.Operation` and the word of `permit` on the reply of
`Rescue.Words.capability`.  Most cases falsify a tempting weaker reading, which the case's
documentation names with the outcome that the reading would give.  The kernel checks every case.

Times are seconds.  The change of key 1 is a partial reduction (unable to provide the required
Index, capability not zero) and the change of key 2 the later transition to zero capability,
which the host supplies under a fresh key. -/

namespace Demos.ATC.Outage.Cases

open Demos.ATC.Outage Demos.ATC.Outage.Words
open Demos.ATC.Rescue (Outcome Outcome.code)

def yes : Option Bool := some true
def no : Option Bool := some false
def unk : Option Bool := none

def outcomes : List Outcome := [.met, .failed, .pending, .unknown, .inconsistent]

/-- The outcomes that the specification gives each finding of a record, in the order carriers,
content, closure, inspector, operations, available, and closed. -/
def spec (rs : List (Act × UInt64)) : List (List Outcome) :=
  [outcomes.filter (decide <| Carriers rs ·), outcomes.filter (decide <| Content rs ·),
    outcomes.filter (decide <| Closure rs ·), outcomes.filter (decide <| Inspector rs ·),
    outcomes.filter (decide <| Operations rs ·), outcomes.filter (decide <| Available rs ·),
    outcomes.filter (decide <| Closed rs ·)]

/-- The finding words of the change `k` after the stream, in the same order. -/
def codes (k : UInt64) (es : List Event) : List UInt64 :=
  let w := outageWords k es
  [w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
    w.2.2.2.2.2.2.2.2.2]

/-- The specification gives the change `k` after the stream exactly the outcomes `os`, one for
each finding, and the words are their codes. -/
def Gives (k : UInt64) (es : List Event) (os : List Outcome) : Prop :=
  spec (recordOf k es) = os.map ([·]) ∧ codes k es = os.map Outcome.code

instance (k : UInt64) (es : List Event) (os : List Outcome) : Decidable (Gives k es os) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## A partial reduction -/

def reduced : List Event :=
  [⟨1, .change yes no, 100⟩, ⟨1, .carriers yes yes yes, 200⟩, ⟨1, .notam yes no, 300⟩]

/-- A partial reduction with notice to every listed carrier and a matching NOTAM before the
boundary meets the notice duties.  The closure and the inspector notice are not required, and the
capability is available. -/
theorem reduction_notified :
    Gives 1 reduced [.met, .met, .met, .met, .met, .met, .pending] ∧
      Gives 1 (reduced ++ [⟨1, .due, 400⟩]) [.met, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-- The NOTAM alone does not notify the carriers: their duty is pending before the boundary and
failed after it.  The reading that the NOTAM answers the notice to carriers gives met. -/
theorem notam_not_carriers :
    let es := [⟨1, .change yes no, 100⟩, ⟨1, .notam yes no, 300⟩]
    Gives 1 es [.pending, .met, .met, .met, .met, .met, .pending] ∧
      Gives 1 (es ++ [⟨1, .due, 400⟩]) [.failed, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-- A notice from an incomplete carrier list, a notice that does not match the change, and a
notice by an inappropriate channel each fail the duty; a notice whose list the host cannot show
complete leaves it unknown.  The reading that a notice to some carriers suffices gives met. -/
theorem carrier_notice :
    let at_ (c : Act) : List Event :=
      [⟨1, .change yes no, 100⟩, ⟨1, c, 200⟩, ⟨1, .notam yes no, 300⟩, ⟨1, .due, 400⟩]
    Gives 1 (at_ (.carriers no yes yes)) [.failed, .met, .met, .met, .met, .met, .pending] ∧
      Gives 1 (at_ (.carriers yes no yes)) [.failed, .met, .met, .met, .met, .met, .pending] ∧
      Gives 1 (at_ (.carriers yes yes no)) [.failed, .met, .met, .met, .met, .met, .pending] ∧
      Gives 1 (at_ (.carriers unk yes yes)) [.unknown, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-! ## The boundary -/

/-- The host's boundary is an event, and the stream's order decides an event at the same second:
a notice before the boundary event meets the duty, and one after it does not.  The reading that a
notice at the boundary's second counts in either order gives met for the second stream. -/
theorem boundary_order :
    let pre := [⟨1, .change yes no, 100⟩, ⟨1, .notam yes no, 300⟩]
    Gives 1 (pre ++ [⟨1, .carriers yes yes yes, 400⟩, ⟨1, .due, 400⟩])
        [.met, .met, .met, .met, .met, .met, .pending] ∧
      Gives 1 (pre ++ [⟨1, .due, 400⟩, ⟨1, .carriers yes yes yes, 400⟩])
        [.failed, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-- Without the boundary event, unmet duties stay pending however late the record runs: the model
takes no numeric limit.  The reading that a fixed interval closes the duty gives failed. -/
theorem no_numeric_limit :
    Gives 2 [⟨2, .change yes yes, 1000⟩, ⟨2, .clock, 1000000⟩]
      [.pending, .pending, .pending, .pending, .pending, .failed, .pending] := by
  decide +kernel

/-! ## Zero capability -/

def zeroNotified : List Event :=
  [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩, ⟨2, .notam yes yes, 1020⟩,
    ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩]

/-- At zero, notice to every carrier, a matching NOTAM closing the airport to air carrier
operations, and the inspector notice with the closure meet every immediate duty.  The capability
is not available, the airport is closed, and with no operation and no return the operations
finding is pending. -/
theorem zero_notified :
    Gives 2 zeroNotified [.met, .met, .met, .met, .pending, .failed, .met] := by
  decide +kernel

/-- At zero, a NOTAM of rescue and firefighting unavailable, whose content states the change, that
does not close the airport meets the content duty and fails the closure; a NOTAM of reduced Index
misstates the change and fails both.  The inspector notice cannot accompany a closure that was not
issued, so it fails too.  The reading that any NOTAM of the change answers the closure gives met,
and the reading that the inspector notice stands alone gives met for the inspector. -/
theorem zero_without_closure :
    let at_ (n : Act) : List Event := [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
      ⟨2, n, 1020⟩, ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩]
    Gives 2 (at_ (.notam yes no)) [.met, .met, .failed, .failed, .pending, .failed, .pending] ∧
      Gives 2 (at_ (.notam no no)) [.met, .failed, .failed, .failed, .pending, .failed, .pending] := by
  decide +kernel

/-- At zero, the inspector notice is a separate duty: the closure without it fails it, a notice
that did not accompany the closure fails it, and one whose accompaniment is unknown leaves it
unknown.  The reading that the closing NOTAM informs the inspector gives met. -/
theorem inspector_separate :
    let pre := [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
      ⟨2, .notam yes yes, 1020⟩]
    Gives 2 (pre ++ [⟨2, .due, 1300⟩]) [.met, .met, .met, .failed, .pending, .failed, .met] ∧
      Gives 2 (pre ++ [⟨2, .inspector no, 1030⟩, ⟨2, .due, 1300⟩])
        [.met, .met, .met, .failed, .pending, .failed, .met] ∧
      Gives 2 (pre ++ [⟨2, .inspector unk, 1030⟩, ⟨2, .due, 1300⟩])
        [.met, .met, .met, .unknown, .pending, .failed, .met] := by
  decide +kernel

/-- The inspector notice accompanies the closure notice, so it is met only with a closing NOTAM
before the boundary: a notice with no closing NOTAM fails, and so does a notice before the
boundary whose closing NOTAM came after it.  The reading that the host's accompaniment alone meets
the duty gives met for both. -/
theorem inspector_needs_closure :
    Gives 2 [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
        ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩]
        [.met, .failed, .failed, .failed, .pending, .failed, .pending] ∧
      Gives 2 [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
        ⟨2, .notam yes no, 1020⟩, ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩,
        ⟨2, .notam yes yes, 1400⟩]
        [.met, .met, .failed, .failed, .pending, .failed, .met] := by
  decide +kernel

/-- A capability below Index A is no proof of zero.  With zero unknown, the closure and the
inspector notice are unknown after the boundary and the capability is unknown; with zero absent,
neither is required and the capability is available.  The reading that below Index A means zero
gives failed for the first, and the reading that it means some capability gives met. -/
theorem below_a :
    let rec_ (z : Option Bool) : List Event := [⟨1, .change yes z, 100⟩,
      ⟨1, .carriers yes yes yes, 200⟩, ⟨1, .notam yes no, 300⟩, ⟨1, .due, 400⟩]
    Gives 1 (rec_ unk) [.met, .met, .unknown, .unknown, .pending, .unknown, .pending] ∧
      Gives 1 (rec_ no) [.met, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-- A corrected NOTAM after the boundary closes the airport now, and the missed immediate closure
stays failed; an inspector notice after the boundary is late too.  The reading that the correction
repairs the immediate duty gives met. -/
theorem corrected_notam :
    let pre := [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
      ⟨2, .notam yes no, 1020⟩, ⟨2, .due, 1300⟩]
    Gives 2 pre [.met, .met, .failed, .failed, .pending, .failed, .pending] ∧
      Gives 2 (pre ++ [⟨2, .notam yes yes, 1400⟩, ⟨2, .inspector yes, 1410⟩])
        [.met, .met, .failed, .failed, .pending, .failed, .met] := by
  decide +kernel

/-! ## Notices of another change -/

def partialThenZero : List Event :=
  [⟨1, .change yes no, 100⟩, ⟨1, .carriers yes yes yes, 200⟩, ⟨1, .notam yes no, 300⟩,
    ⟨1, .due, 400⟩, ⟨2, .change yes yes, 1000⟩, ⟨2, .due, 1300⟩]

/-- The transition from the partial reduction to zero is a fresh change, and the notices of the
earlier change do not answer it: the notice to carriers and the NOTAM content of the zero change
fail, and the findings of the partial reduction stay met.  The reading that any notice in the
stream answers the change gives met for those two; the closure and the inspector notice fail
under both readings, since the partial reduction has neither. -/
theorem superseded_notice :
    Gives 2 partialThenZero [.failed, .failed, .failed, .failed, .pending, .failed, .pending] ∧
      Gives 1 partialThenZero [.met, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-- Notices of another change issued after the zero change and before its boundary, a closing
NOTAM and an inspector notice among them, answer none of the zero change's duties; the same
notices under the zero change's key answer all four.  The reading that any notice in the stream
answers the change gives met for all four. -/
theorem other_change_notices :
    let notices (k : UInt64) : List Event := [⟨k, .carriers yes yes yes, 1100⟩,
      ⟨k, .notam yes yes, 1110⟩, ⟨k, .inspector yes, 1120⟩]
    let es (k : UInt64) : List Event :=
      [⟨1, .change yes no, 100⟩, ⟨2, .change yes yes, 1000⟩] ++ notices k ++ [⟨2, .due, 1300⟩]
    Gives 2 (es 1) [.failed, .failed, .failed, .failed, .pending, .failed, .pending] ∧
      Gives 2 (es 2) [.met, .met, .met, .met, .pending, .failed, .met] := by
  decide +kernel

/-- Notices under the change's key whose content does not state the change, with the closure held
fixed: the notice to carriers and the NOTAM content fail, and the closing NOTAM still meets the
closure and the inspector notice.  The reading that any notice of the change answers its content
gives met.  A notice that concerns another change, such as a stale notice of an earlier change,
belongs to that change's record (`other_change_notices`). -/
theorem content_mismatch :
    Gives 2 [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes no yes, 1010⟩,
        ⟨2, .notam no yes, 1020⟩, ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩]
      [.failed, .failed, .met, .met, .pending, .failed, .met] := by
  decide +kernel

/-! ## Operations and the return of capability -/

/-- An air carrier operation observed at zero capability fails the operations finding even after
every notice, and within the 48 hours of (g)(3).  The reading that the notices or the replacement
interval permit operations gives met. -/
theorem operation_at_zero :
    Gives 2 (zeroNotified ++ [⟨2, .operation, 3600⟩])
      [.met, .met, .met, .met, .failed, .failed, .met] := by
  decide +kernel

/-- A return to available capability makes the capability available and keeps every earlier
finding: the failed operation and the failed closure stay failed.  An operation after the return
is no finding.  The reading that the return clears the record gives met for both. -/
theorem restoration_keeps :
    let pre := [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
      ⟨2, .notam yes no, 1020⟩, ⟨2, .due, 1300⟩]
    Gives 2 (pre ++ [⟨2, .operation, 3600⟩, ⟨2, .restored, 7200⟩])
        [.met, .met, .failed, .failed, .failed, .met, .pending] ∧
      Gives 2 (zeroNotified ++ [⟨2, .restored, 7200⟩, ⟨2, .operation, 7300⟩])
        [.met, .met, .met, .met, .met, .met, .met] := by
  decide +kernel

/-- The host records an observed air carrier operation under the key of every change of the
stream: during zero capability it fails the zero change's operations finding and is no finding of
the partial reduction. -/
theorem operation_every_change :
    let es := partialThenZero ++ [⟨1, .operation, 1400⟩, ⟨2, .operation, 1400⟩]
    Gives 2 es [.failed, .failed, .failed, .failed, .failed, .failed, .pending] ∧
      Gives 1 es [.met, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-! ## Unknown, incomplete, and contradictory records -/

/-- A change whose facts are unknown requires the notices only possibly: after the boundary
without notices the duties are unknown, an operation is unknown, and the capability is unknown.
Full notices meet every duty.  Reading unknown facts as absent gives met, and as established gives
failed. -/
theorem unknown_facts :
    let pre := [⟨2, .change unk unk, 1000⟩]
    Gives 2 (pre ++ [⟨2, .due, 1300⟩, ⟨2, .operation, 1400⟩])
        [.unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .pending] ∧
      Gives 2 (pre ++ [⟨2, .carriers yes yes yes, 1010⟩, ⟨2, .notam yes yes, 1020⟩,
          ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩])
        [.met, .met, .met, .met, .pending, .unknown, .met] := by
  decide +kernel

/-- A NOTAM whose closure is unknown leaves the immediate closure unknown at zero, the inspector
notice that accompanied it unknown, and `Closed` unknown. -/
theorem closure_unknown :
    Gives 2 [⟨2, .change yes yes, 1000⟩, ⟨2, .carriers yes yes yes, 1010⟩,
        ⟨2, .notam yes unk, 1020⟩, ⟨2, .inspector yes, 1030⟩, ⟨2, .due, 1300⟩]
      [.met, .met, .unknown, .unknown, .pending, .failed, .unknown] := by
  decide +kernel

/-- A change that states zero capability with the airport able, an event before the change, a
second change under one key, and a decreasing time each make every finding inconsistent.  A
change that has no record requires nothing. -/
theorem contradictions :
    Gives 2 [⟨2, .change no yes, 1000⟩] [.inconsistent, .inconsistent, .inconsistent,
        .inconsistent, .inconsistent, .inconsistent, .inconsistent] ∧
      Gives 2 [⟨2, .notam yes yes, 900⟩, ⟨2, .change yes yes, 1000⟩] [.inconsistent,
        .inconsistent, .inconsistent, .inconsistent, .inconsistent, .inconsistent,
        .inconsistent] ∧
      Gives 2 [⟨2, .change yes no, 1000⟩, ⟨2, .change yes yes, 1100⟩] [.inconsistent,
        .inconsistent, .inconsistent, .inconsistent, .inconsistent, .inconsistent,
        .inconsistent] ∧
      Gives 2 [⟨2, .change yes yes, 1000⟩, ⟨2, .notam yes yes, 990⟩] [.inconsistent,
        .inconsistent, .inconsistent, .inconsistent, .inconsistent, .inconsistent,
        .inconsistent] ∧
      Gives 3 partialThenZero [.met, .met, .met, .met, .met, .met, .pending] := by
  decide +kernel

/-! ## A proposed operation -/

open Demos.ATC.Rescue (Operation ready conditionsRun Change Lapse Response Restoration
  Restriction lossWords)
open Demos.ATC.Rescue.Words (capability)

/-- The coverage reply of `Rescue.capability` for an operation after the operational record
`pre`. -/
def coverage (pre : List Change) (r l p : Option Nat) : UInt64 :=
  let w := (Change.operation r l p).words
  (capability (conditionsRun pre) w.1 w.2.1 w.2.2.1 w.2.2.2).2

/-- The proposal for the operation `r l p` after the operational record `pre` and the stream `es`,
with the capability word over the keys `ks`: the specification gives the outcome `o`, and the
permit word is its code. -/
def Proposes (pre : List Change) (r l p : Option Nat) (ks : List UInt64) (es : List Event)
    (o : Outcome) : Prop :=
  Proposal (Operation r l p (ready pre)) (Capability es) o ∧
    permit (coverage pre r l p) (capWord ks es) = o.code

instance (pre : List Change) (r l p : Option Nat) (ks : List UInt64) (es : List Event)
    (o : Outcome) : Decidable (Proposes pre r l p ks es o) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Index A required and provided, with the partial reduction available, permits the operation;
at zero it fails even after every notice; after the return of capability it is permitted. -/
theorem proposal_capability :
    Proposes [] (some 1) (some 1) (some 1) [1] reduced .met ∧
      Proposes [] (some 1) (some 1) (some 1) [2] zeroNotified .failed ∧
      Proposes [] (some 1) (some 1) (some 1) [2] (zeroNotified ++ [⟨2, .restored, 7200⟩]) .met := by
  decide +kernel

/-- The capability now reads every change of the stream: after the transition to zero, the
superseded partial reduction, which stays available, does not make the operation favorable, and a
key without events changes nothing.  The reading that the capability of one chosen change decides
gives met for the partial reduction's key and for a key without events. -/
theorem every_change :
    Proposes [] (some 1) (some 1) (some 1) [1, 2] partialThenZero .failed ∧
      Proposes [] (some 1) (some 1) (some 1) [1, 2, 3] partialThenZero .failed ∧
      Proposes [] (some 1) (some 1) (some 1) [3, 2] zeroNotified .failed ∧
      Proposes [] (some 1) (some 1) (some 1) [1, 2]
        (partialThenZero ++ [⟨2, .restored, 7200⟩]) .met ∧
      (Available (recordOf 1 partialThenZero) .met ∧ Available (recordOf 3 zeroNotified) .met) := by
  decide +kernel

/-- A return to available capability gives no authority by itself: with the provided capability
below Index A for a required Index A, the coverage fails and so does the operation.  The reading
that the return permits operations gives met. -/
theorem restoration_not_authority :
    Proposes [] (some 1) (some 1) (some 0) [2] (zeroNotified ++ [⟨2, .restored, 7200⟩]) .failed := by
  decide +kernel

/-- The loss record of (g)(3) within its 48 hours, with both notices, holds no finding against an
operation that the provided Index does not cover: its response is met and its restoration and
restriction pending.  The proposal still fails on the coverage of (a), and at zero it fails on the
capability now, since neither reads the loss record.  The reading that the 48 hours waive (a) or
the closure at zero gives met. -/
theorem window_never_waives :
    let loss := [(Lapse.lost, 1000), (.unavailable, 1100), (.regional, 1200),
      (.carriers true, 1300), (.operation (some false), 3600)]
    (Response loss .met ∧ Restoration loss .pending ∧ Restriction loss .pending ∧
      (lossWords loss).2.2.2.2 = (1, 3, 3)) ∧
      Proposes [] (some 3) (some 3) (some 2) [1] reduced .failed ∧
      Proposes [] (some 1) (some 1) (some 1) [2] zeroNotified .failed := by
  decide +kernel

/-- Unknown coverage with the capability available, and known coverage with the capability
unknown, are unknown; a contradictory change record with coverage met is inconsistent, and with
coverage failed the operation fails. -/
theorem proposal_unknown :
    Proposes [] (some 1) (some 1) none [1] reduced .unknown ∧
      Proposes [] (some 1) (some 1) (some 1) [2] [⟨2, .change unk unk, 1000⟩] .unknown ∧
      Proposes [] (some 1) (some 1) (some 1) [2] [⟨2, .change no yes, 1000⟩] .inconsistent ∧
      Proposes [] (some 1) (some 1) (some 0) [2] [⟨2, .change no yes, 1000⟩] .failed ∧
      Proposes [] (some 1) (some 1) (some 1) [1, 2]
        [⟨1, .change unk unk, 100⟩, ⟨2, .change no yes, 1000⟩] .inconsistent ∧
      Proposes [] (some 1) (some 1) (some 1) [1, 2]
        [⟨1, .change unk unk, 100⟩, ⟨2, .change yes yes, 1000⟩] .failed := by
  decide +kernel

end Demos.ATC.Outage.Cases
