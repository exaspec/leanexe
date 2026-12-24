module

public import Demos.ATC.ArrivalDutyProof

@[expose] public section

/-! A wake turbulence advisory of `Demos.ATC.ArrivalDuty` split over several transmissions within
one encounter.  The module adds no compiled program: the host gathers the transmissions and calls
the existing `trigger` and `advisory` exports.

Each participant is an aircraft identity and a visit (`Party`), and an advisory's keys are the
encounter identifier and the ordered pair of the recipient, the follower, and the traffic, the
leader (`Keys`).  The history holds transmissions, each with its keys and four content facts for
the wake caution, the position, the altitude, and the direction (`Contents`), and closure markers
with keys (`Event`).  A content fact asserts that this transmission supplied the item: an
excluded item is absent from this transmission and denies no other transmission.

The host takes the transmissions with exactly the encounter's keys before the first closure
marker with those keys (`addressed`), and folds each item by `Fact.or` from `.no` (`aggregate`).
Transmissions with other keys, transmissions after that marker, and markers with other keys do
not count.  A history with a matching marker is closed; one without is open.  The host then calls
`trigger` on the typed trigger's words and `advisory` on its reply, with both identity words 1
(established, since the keys filtered the transmissions), the four aggregated items, the caller's
altitude knowledge and coverage, and the closure (`host`).  A transmission that supplies no item
adds `.no` to every item, so the identity of a transmission alone supplies nothing.

Combining fragments is a project interpretation of how several transmissions jointly supply the
advisory's information.

The host's duties, which no theorem assumes: unambiguous identities and visits, with no radio
parsing; the history in the order of occurrence; transmissions with the advisory's keys only when
they are fragments of this same advisory whose contents still apply; true content facts; trigger
words that describe the keyed pair, the recipient as the follower and the traffic as the leader,
with the traffic geometry and known wake categories; a closure marker when the opportunity for
the advisory closes, so that a later advisory for the same pair takes a new encounter identifier;
the completeness of the record of communications; and the controller's timely knowledge of the
traffic's altitude, one fact for the encounter, independent of whether any transmission includes
the altitude.  The theorems assume only valid words: trigger words that `triggerOk` accepts, and
knowledge and coverage words at most 3.

The decisions that carry over from `Demos.ATC.ArrivalDuty`: the wake categories are known; one
interpretation of a calm wind serves both direction and velocity; and a clearance addressed to
another aircraft is not this visit's clearance, whose inapplicability the host must not use to
excuse a missing communication.  `Judged` reports an undetermined judgment as inconsistent
whenever a fact of the duty conflicts, and so may diagnose a conflict that is not essential to the
difference between the readings. -/

namespace Demos.ATC.ArrivalMessages

open Demos.ATC.ArrivalDuty

/-- An aircraft identity and its visit. -/
structure Party where
  aircraft : UInt64
  visit : UInt64
  deriving DecidableEq, Repr

/-- The keys of an advisory: the encounter, the recipient, and the traffic. -/
structure Keys where
  encounter : UInt64
  recipient : Party
  traffic : Party
  deriving DecidableEq, Repr

/-- What one transmission supplied of the four items. -/
structure Contents where
  caution : Fact
  position : Fact
  altitude : Fact
  direction : Fact
  deriving DecidableEq, Repr

inductive Event where
  | transmission (keys : Keys) (contents : Contents)
  | closure (keys : Keys)
  deriving DecidableEq, Repr

def Contents.none : Contents := ⟨.no, .no, .no, .no⟩

def Contents.or (a b : Contents) : Contents :=
  ⟨a.caution.or b.caution, a.position.or b.position, a.altitude.or b.altitude,
    a.direction.or b.direction⟩

/-- The events before the first closure marker of the keys `k`. -/
def beforeClosure (k : Keys) (es : List Event) : List Event :=
  es.takeWhile (· != .closure k)

/-- A closure marker of the keys `k` is in the history. -/
def Closed (k : Keys) (es : List Event) : Prop := Event.closure k ∈ es

instance (k : Keys) (es : List Event) : Decidable (Closed k es) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- The contents of the transmissions with the keys `k` before the first closure marker of `k`. -/
def addressed (k : Keys) (es : List Event) : List Contents :=
  (beforeClosure k es).filterMap fun
    | .transmission k' c => if k' = k then some c else none
    | .closure _ => none

/-- The host's aggregate: each item folded by `Fact.or` from `.no`. -/
def aggregate (k : Keys) (es : List Event) : Contents :=
  (addressed k es).foldl Contents.or .none

/-- The policy for one item, over the facts that the addressed transmissions give it: supplied
when some transmission supplied it; otherwise conflicting when the evidence of some transmission
conflicts; otherwise unknown when the evidence of some transmission is unknown; and absent when
every transmission excluded it, or none was addressed. -/
def Supplied (ms : List Fact) : Fact → Prop
  | .yes => .yes ∈ ms
  | .conflict => .yes ∉ ms ∧ .conflict ∈ ms
  | .unknown => .yes ∉ ms ∧ .conflict ∉ ms ∧ .unknown ∈ ms
  | .no => ∀ m ∈ ms, m = .no

/-- The judgment of one item under the applicability `app`: ArrivalDuty's communication duty with
the item supplied as the policy says, the caller's coverage, and the closure. -/
def ItemJudged (app : Fact) (ms : List Fact) (complete closed : Fact) (j : Judgment) : Prop :=
  ∃ s, Supplied ms s ∧ Judged communication [app, s, complete, closed] j

/-- The closure as a fact. -/
def closedFact (k : Keys) (es : List Event) : Fact := Fact.ofBool (decide (Closed k es))

/-- The host's calls for the advisory with the keys `k` after the history `es`: `trigger` on the
words `t f l a b c` of the typed trigger, then `advisory` on its reply with identity words 1, the
aggregated items, the caller's knowledge and coverage words, and the closure word, 1 when closed
and 2 when open. -/
def host (k : Keys) (es : List Event) (t f l a b c known complete : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let g := aggregate k es
  Words.advisory (Words.trigger t f l a b c) 1 1 g.caution.word g.position.word g.altitude.word
    g.direction.word known complete (closedFact k es).word

end Demos.ATC.ArrivalMessages
