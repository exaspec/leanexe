module

public import Demos.ATC.ArrivalMessagesProof

@[expose] public section

/-! Cases of a wake turbulence advisory split over several transmissions.  Each case states the
host's four results, caution, position, altitude, and direction, for the advisory to the follower
(aircraft 101, visit 1) about the leader (aircraft 202, visit 1) in encounter 7, with the trigger
of 3-10-3(b) for a B behind an A on the same runway, which requires the advisory.  Results are 1
met, 2 failed, 3 pending, 4 unknown, 5 inconsistent, and 6 not applicable; knowledge and coverage
words are 1 established, 2 excluded, and 0 unknown.  The kernel checks every case. -/

namespace Demos.ATC.ArrivalMessages.Cases

open Demos.ATC.ArrivalDuty Demos.ATC.ArrivalMessages

def follower : Party := ⟨101, 1⟩
def leader : Party := ⟨202, 1⟩
def k : Keys := ⟨7, follower, leader⟩

def msg (c p a d : Fact) : Contents := ⟨c, p, a, d⟩
def tx (keys : Keys) (c : Contents) : Event := .transmission keys c

/-- The host's results after the history, with the controller's knowledge of the altitude and the
coverage of the record. -/
def run (es : List Event) (known complete : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  host k es 1 2 1 1 0 0 known complete

/-- Two transmissions, caution and position in one and altitude and direction in the other, meet
every item; either alone leaves the other two failed on a complete closed record.  An altitude
stated in a transmission leaves the controller's knowledge as the caller gave it, so a stated
altitude that the controller verifiably did not know is not applicable (`altitude_knowledge`). -/
theorem split_statements :
    let es := [tx k (msg .yes .yes .no .no), tx k (msg .no .no .yes .yes), .closure k]
    run es 1 1 = (1, 1, 1, 1) ∧ aggregate k es = ⟨.yes, .yes, .yes, .yes⟩ ∧
      run [tx k (msg .yes .yes .no .no), .closure k] 1 1 = (1, 1, 2, 2) ∧
      run [tx k (msg .no .no .yes .yes), .closure k] 1 1 = (2, 2, 1, 1) := by
  decide +kernel

/-- A transmission to the same follower aircraft in another visit, to another aircraft, about
another traffic aircraft, about the same traffic aircraft in another visit, or in another
encounter supplies nothing to this advisory: the direction stays failed. -/
theorem other_keys :
    let first := tx k (msg .yes .yes .yes .no)
    let direction := msg .no .no .no .yes
    run [first, tx ⟨7, ⟨101, 2⟩, leader⟩ direction, .closure k] 1 1 = (1, 1, 1, 2) ∧
      run [first, tx ⟨7, ⟨303, 1⟩, leader⟩ direction, .closure k] 1 1 = (1, 1, 1, 2) ∧
      run [first, tx ⟨7, follower, ⟨203, 1⟩⟩ direction, .closure k] 1 1 = (1, 1, 1, 2) ∧
      run [first, tx ⟨7, follower, ⟨202, 2⟩⟩ direction, .closure k] 1 1 = (1, 1, 1, 2) ∧
      run [first, tx ⟨8, follower, leader⟩ direction, .closure k] 1 1 = (1, 1, 1, 2) ∧
      addressed k [first, tx ⟨8, follower, leader⟩ direction, .closure k] =
        [msg .yes .yes .yes .no] := by
  decide +kernel

/-- An altitude stated to the leader about the follower, the reversed pair, is no altitude for
this advisory, so the altitude that the controller knew fails. -/
theorem wrong_altitude_recipient :
    run [tx k (msg .yes .yes .no .yes), tx ⟨7, leader, follower⟩ (msg .no .no .yes .no),
      .closure k] 1 1 = (1, 1, 2, 1) := by
  decide +kernel

/-- A direction stated after the closure marker is late: the direction fails, and the late
transmission changes nothing, as `after_closure` states for every history.  Without the marker
the advisory is open and the direction is pending. -/
theorem late_completion :
    let es := [tx k (msg .yes .yes .yes .no), .closure k]
    run (es ++ [tx k (msg .no .no .no .yes)]) 1 1 = (1, 1, 1, 2) ∧
      run (es ++ [tx k (msg .no .no .no .yes)]) 1 1 = run es 1 1 ∧
      run [tx k (msg .yes .yes .yes .no)] 1 1 = (1, 1, 1, 3) ∧
      run [tx k (msg .yes .yes .yes .no), tx k (msg .no .no .no .yes)] 1 1 = (1, 1, 1, 1) := by
  decide +kernel

/-- `required_delivered` on the split history: the left side, the host's results, holds by the
kernel, and the equivalence yields that the trigger's judgment of the encounter is met and that
each required item was supplied by a transmission with the keys before the marker. -/
theorem split_required :
    let es := [tx k (msg .yes .yes .no .no), tx k (msg .no .no .yes .yes), .closure k]
    ∃ jt : Judgment, Triggered (wakeOf 2) (wakeOf 1) (triggerOf 1 1 0 0) jt ∧ jt = .met ∧
      ((run es 1 1).1 = 1 ∧ (run es 1 1).2.1 = 1 ∧ (run es 1 1).2.2.2 = 1 ∧
        (Fact.ofWord 1 = .yes → (run es 1 1).2.2.1 = 1)) ∧
      (∃ x, Event.transmission k x ∈ beforeClosure k es ∧ x.caution = .yes) ∧
      (∃ x, Event.transmission k x ∈ beforeClosure k es ∧ x.position = .yes) ∧
      (∃ x, Event.transmission k x ∈ beforeClosure k es ∧ x.direction = .yes) ∧
      (∃ x, Event.transmission k x ∈ beforeClosure k es ∧ x.altitude = .yes) := by
  intro es
  obtain ⟨jt, ht, h⟩ := required_delivered k es (t := 1) (f := 2) (l := 1) (a := 1) (b := 0)
    (c := 0) (known := 1) (complete := 1) (by decide) (by decide) (by decide)
  have lhs : (run es 1 1).1 = 1 ∧ (run es 1 1).2.1 = 1 ∧ (run es 1 1).2.2.2 = 1 ∧
      (Fact.ofWord 1 = .yes → (run es 1 1).2.2.1 = 1) := by
    decide +kernel
  obtain ⟨hm, dc, dp, dd, da⟩ := h.mp lhs
  exact ⟨jt, ht, hm, lhs, dc, dp, dd, da rfl⟩

/-- A closure marker of another advisory, whether it differs in the traffic, the recipient, the
encounter, or only in a visit, does not close this one. -/
theorem unrelated_closure :
    let first := tx k (msg .yes .yes .yes .no)
    run [first, .closure ⟨7, follower, ⟨203, 1⟩⟩] 1 1 = (1, 1, 1, 3) ∧
      run [first, .closure ⟨7, ⟨101, 2⟩, leader⟩] 1 1 = (1, 1, 1, 3) ∧
      run [first, .closure ⟨7, follower, ⟨202, 2⟩⟩] 1 1 = (1, 1, 1, 3) ∧
      run [first, .closure ⟨7, ⟨101, 2⟩, ⟨202, 2⟩⟩] 1 1 = (1, 1, 1, 3) ∧
      run [first, .closure ⟨7, ⟨303, 1⟩, leader⟩] 1 1 = (1, 1, 1, 3) ∧
      run [first, .closure ⟨8, follower, leader⟩] 1 1 = (1, 1, 1, 3) ∧
      run [first, .closure ⟨8, ⟨303, 1⟩, leader⟩] 1 1 = (1, 1, 1, 3) := by
  decide +kernel

/-- The altitude missing: failed when the controller knew it, not applicable on verified lack of
knowledge, and unknown on an absent record of knowledge; the knowledge is one input of the
encounter, whatever the transmissions state. -/
theorem altitude_knowledge :
    let es := [tx k (msg .yes .yes .no .yes), .closure k]
    run es 1 1 = (1, 1, 2, 1) ∧ run es 2 1 = (1, 1, 6, 1) ∧ run es 0 1 = (1, 1, 4, 1) ∧
      run [tx k (msg .yes .yes .yes .yes), .closure k] 2 1 = (1, 1, 6, 1) ∧
      run [tx k (msg .yes .yes .yes .yes), .closure k] 0 1 = (1, 1, 4, 1) := by
  decide +kernel

/-- Conflicting evidence of the caution in the only transmission is inconsistent, and unknown
evidence is unknown; a transmission that supplied the caution meets it whatever the other one's
evidence. -/
theorem conflict :
    run [tx k (msg .conflict .yes .yes .yes), .closure k] 1 1 = (5, 1, 1, 1) ∧
      run [tx k (msg .unknown .yes .yes .yes), .closure k] 1 1 = (4, 1, 1, 1) ∧
      run [tx k (msg .conflict .yes .yes .yes), tx k (msg .yes .no .no .no), .closure k] 1 1 =
        (1, 1, 1, 1) := by
  decide +kernel

/-- The position missing: failed on a complete record and unknown on an incomplete one. -/
theorem coverage :
    let es := [tx k (msg .yes .no .yes .yes), .closure k]
    run es 1 1 = (1, 2, 1, 1) ∧ run es 1 2 = (1, 4, 1, 1) := by
  decide +kernel

/-- A transmission with the keys that supplies no item counts for nothing, and the identity of
the transmission alone meets no item. -/
theorem identity_alone :
    run [tx k (msg .no .no .no .no), .closure k] 1 1 = (2, 2, 2, 2) ∧
      run [.closure k] 1 1 = (2, 2, 2, 2) := by
  decide +kernel

/-- When the trigger does not apply, a D behind a C, every item is not applicable. -/
theorem not_required :
    host k [.closure k] 1 4 3 1 0 0 1 1 = (6, 6, 6, 6) := by
  decide +kernel

/-! ## Pooling by aircraft alone -/

/-- A host that pools the transmissions of the encounter by the aircraft identities alone,
ignoring the visits and the closure marker. -/
def pooledByAircraft (keys : Keys) (es : List Event) : Contents :=
  (es.filterMap fun
    | .transmission k' c =>
      if k'.encounter = keys.encounter ∧ k'.recipient.aircraft = keys.recipient.aircraft ∧
          k'.traffic.aircraft = keys.traffic.aircraft then some c else none
    | .closure _ => none).foldl Contents.or .none

/-- A direction stated to the same aircraft in another visit about the same leader aircraft in
another visit completes the advisory for a host that pools by aircraft, while the keyed host
finds the direction missing and failed. -/
theorem pooling_counterexample :
    let es := [tx k (msg .yes .yes .yes .no), tx ⟨7, ⟨101, 2⟩, ⟨202, 2⟩⟩ (msg .no .no .no .yes),
      .closure k]
    pooledByAircraft k es = ⟨.yes, .yes, .yes, .yes⟩ ∧
      (aggregate k es).direction = .no ∧ run es 1 1 = (1, 1, 1, 2) := by
  decide +kernel

end Demos.ATC.ArrivalMessages.Cases
