module

public import Demos.ATC.LedgerHost
public import Demos.ATC.Model
public import Demos.ATC.ConvoyCheck

@[expose] public section

/-! Kernel tests of the shared ledger.  The tests of the trace, the monitor stream, and the group
state the expected replies twice: once for the specification, decided over the records, and once
for the machine.  The smaller tests state the machine's replies, which `replies_exact` equates
with the specification's.  Runway A is one physical runway, whose two designators resolve to one
key, and runway B is another runway of the same airport.  Keys and identities are abstract
numbers. -/

namespace Demos.ATC.Ledger.Cases

open Demos.ATC Demos.ATC.Ledger

def runwayA : Runway := ⟨⟨1⟩, ⟨4⟩⟩
def runwayB : Runway := ⟨⟨1⟩, ⟨13⟩⟩

/-- 1 an arrival on A, 2 a departure on A, 3 a tug on A, 4 an inspection crew on A, 5 a vehicle
that enters A without a grant, 6 a departure on B, 7 a later departure on A by the aircraft of
visit 2, which is a new visit, and 8 a crossing of B. -/
def bind : Nat → Visit Runway
  | 1 => ⟨runwayA, .arrival⟩
  | 2 => ⟨runwayA, .departure⟩
  | 3 => ⟨runwayA, .tug⟩
  | 4 => ⟨runwayA, .vehicle⟩
  | 5 => ⟨runwayA, .vehicle⟩
  | 6 => ⟨runwayB, .departure⟩
  | 7 => ⟨runwayA, .departure⟩
  | _ => ⟨runwayB, .crossing⟩

/-- The complete roster of runway A. -/
def rosterA : List Nat := [1, 2, 3, 4, 5, 7]

/-! ## The trace -/

def trace : List (Input Runway Nat) :=
  [ -- The arrival is granted A and cleared to land; the departure on B is granted independently.
    .propose 1 rosterA true [.met, .met], .observe 1 .issued, .propose 6 [6] true [.met],
    -- The departure on A waits for the arrival.  The arrival lands, and a vehicle enters A
    -- without a grant.
    .propose 2 rosterA true [.met], .observe 1 .occupied, .observe 5 .entered,
    -- A change of shift and a closure of A leave every duty in force.
    .notice runwayA .shift, .notice runwayA .closure,
    -- An early release with a pending check and one with no checks fail; a valid one succeeds.
    .reconcile 1 [.met, .pending], .reconcile 1 [], .reconcile 1 [.met, .met],
    -- The intrusion blocks the tug, and an incomplete roster is refused.
    .propose 3 rosterA true [.met], .propose 3 rosterA false [.met],
    -- A stale release of the arrival and a release of the departure, which holds nothing, have
    -- no effect.  The intrusion is reconciled under the same evidence policy.
    .reconcile 1 [.met], .reconcile 2 [.met], .reconcile 5 [.met],
    -- The tug is granted and has not yet been instructed; a duplicate grant is refused.
    .propose 3 rosterA true [.met], .propose 3 rosterA true [.met],
    -- A renewed record of the vehicle reopens its duty, and its reconciliation leaves the tug's
    -- grant in force: the crew still waits.
    .observe 5 .entered, .reconcile 5 [.met], .propose 4 rosterA true [.met],
    -- The tug is released, and the crew is granted, enters, and is released.
    .reconcile 3 [.met], .propose 4 rosterA true [.met], .observe 4 .entered,
    .reconcile 4 [.met],
    -- The departure is granted and B is released.
    .propose 2 rosterA true [.met], .reconcile 6 [.met], .observe 2 .issued,
    .observe 2 .entered, .reconcile 2 [.met],
    -- The departure's key cannot be granted again; the aircraft's later departure is a new visit.
    .propose 2 rosterA true [.met], .propose 7 rosterA true [.met],
    -- The vehicle, used by its observation alone, cannot be granted, and a late release of the
    -- first departure leaves the later one's grant.
    .propose 5 rosterA true [.met], .reconcile 2 [.met],
    -- The later departure is instructed.  On B, empty, inconsistent, and failed checks are
    -- refused, and a roster that lists the departure's open duty on A does not block B.
    .observe 7 .issued, .propose 8 [6, 8] true [], .propose 8 [6, 8] true [.met, .inconsistent],
    .propose 8 [6, 8] true [.failed, .pending], .propose 8 [6, 7, 8] true [.met, .met],
    -- A refused release keeps the departure's grant and duty; an endorsed one ends both.
    .reconcile 7 [.met, .failed], .reconcile 7 [.met]]

def expected : List Reply :=
  [.granted, .recorded, .granted,
    .held, .recorded, .recorded,
    .recorded, .recorded,
    .unendorsed .pending, .unendorsed .unknown, .reconciled,
    .outstanding, .incomplete,
    .unmatched, .unmatched, .reconciled,
    .granted, .reused,
    .recorded, .reconciled, .held,
    .reconciled, .granted, .recorded,
    .reconciled,
    .granted, .reconciled, .recorded,
    .recorded, .reconciled,
    .reused, .granted,
    .reused, .unmatched,
    .recorded, .unendorsed .unknown, .unendorsed .inconsistent,
    .unendorsed .failed, .granted,
    .unendorsed .failed, .reconciled]

/-- The specification and the machine both give the expected replies. -/
theorem trace_replies : specReplies bind trace = expected ∧ replies bind trace = expected := by
  decide +kernel

/-! ## The formal statements on the trace -/

/-- The intrusion opens a duty without a grant, and the duty survives the shift, the closure, the
attempted releases of the arrival, the valid release of the arrival, the refused proposals, and
the stale and cross-key releases. -/
theorem intrusion_persists :
    Open (labels bind (trace.take 6)) 5 ∧ ¬ Holds (labels bind (trace.take 6)) 5 ∧
      Open (labels bind (trace.take 15)) 5 ∧
      ¬ Active bind (labels bind (trace.take 15)) runwayA := by
  decide +kernel

/-- The vehicle's renewed duty and its reconciliation leave the tug's grant in force. -/
theorem cross_key_release :
    Open (labels bind (trace.take 19)) 5 ∧ Holds (labels bind (trace.take 19)) 3 ∧
      ¬ Open (labels bind (trace.take 20)) 5 ∧ Holds (labels bind (trace.take 20)) 3 := by
  decide +kernel

/-- A late release of the first departure leaves the later departure's grant, a refused release
of the later departure keeps its grant and duty while B is granted, and the endorsed release ends
both. -/
theorem late_and_refused_releases :
    Holds (labels bind (trace.take 34)) 7 ∧
      Holds (labels bind (trace.take 40)) 7 ∧ Open (labels bind (trace.take 40)) 7 ∧
      Holds (labels bind (trace.take 40)) 8 ∧
      ¬ Holds (labels bind (trace.take 41)) 7 ∧ ¬ Open (labels bind (trace.take 41)) 7 := by
  decide +kernel

/-- The complete roster of A covers A after the whole trace. -/
theorem rosterA_covers : Covers bind (labels bind trace) runwayA rosterA := by
  intro j on _
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;>
    simp_all [bind, rosterA, runwayA, runwayB]

/-- The record's visit, if it has an open duty after the records `L`, is listed. -/
def ListedIfOpen (L : List (Record Runway Nat)) (roster : List Nat) (y : Record Runway Nat) :
    Prop :=
  match y.input.subject with
  | some j => Open L j → j ∈ roster
  | none => True

instance (L : List (Record Runway Nat)) (roster : List Nat) (y : Record Runway Nat) :
    Decidable (ListedIfOpen L roster y) := by
  unfold ListedIfOpen
  split
  · exact inferInstanceAs (Decidable (_ → _))
  · exact isTrue trivial

/-- After the intrusion, the early releases, and the arrival's valid release, the vehicle alone has
an open duty on A, so the roster that lists only the vehicle covers A, while the roster without it
does not (`roster_trust`). -/
theorem vehicle_covers : Covers bind (labels bind (trace.take 11)) runwayA [5] := by
  intro j _ o
  have all : ∀ y ∈ labels bind (trace.take 11),
      ListedIfOpen (labels bind (trace.take 11)) [5] y := by
    decide +kernel
  obtain ⟨y, mem, op⟩ := live_mem o
  obtain ⟨o', -, e⟩ := (opening_iff (b := y.accepted)).mp op
  have := all y mem
  unfold ListedIfOpen at this
  rw [e] at this
  exact this o

/-- A refused release leaves the vehicle's duty, which then blocks the crew. -/
theorem refused_release :
    replies bind [.observe 5 .entered, .reconcile 5 [.pending], .propose 4 rosterA true [.met]] =
      [.recorded, .unendorsed .pending, .outstanding] := by
  decide +kernel

/-- A grant followed by an intrusion: the tug's roster covers A at its grant, the tug holds A, the
vehicle has an open duty, and that duty was opened after the grant. -/
def afterGrant : List (Input Runway Nat) :=
  [.propose 3 [3, 5] true [.met], .observe 5 .entered]

theorem after_grant :
    (∀ g t k roster cs, afterGrant = g ++ .propose k roster true cs :: t →
      Covers bind (labels bind g) (bind k).runway roster) ∧
    Holds (labels bind afterGrant) 3 ∧ Open (labels bind afterGrant) 5 ∧
    ∃ u y w, labels bind afterGrant = u ++ y :: w ∧ Granted 3 y ∧ ¬ Open u 5 ∧
      (∀ z ∈ w, ¬ Released 3 z) ∧ ∃ z ∈ w, Opening 5 z := by
  have cover : ∀ g t k roster cs, afterGrant = g ++ .propose k roster true cs :: t →
      Covers bind (labels bind g) (bind k).runway roster := by
    intro g t k roster cs e
    cases g with
    | nil =>
      intro j _ o
      exact absurd o not_live_nil
    | cons x g =>
      cases g with
      | nil => simp [afterGrant] at e
      | cons x' g => simp [afterGrant] at e
  have hk : Holds (labels bind afterGrant) 3 := by decide +kernel
  have oj : Open (labels bind afterGrant) 5 := by decide +kernel
  exact ⟨cover, hk, oj, duty_after_grant bind afterGrant cover hk oj rfl⟩

/-- An intrusion followed by a grant on a roster that omits it, which does not cover A: the tug
holds A and the vehicle has an open duty, but the duty was opened before the grant, so the
conclusion of `duty_after_grant` fails without its hypothesis. -/
def beforeGrant : List (Input Runway Nat) :=
  [.observe 5 .entered, .propose 3 [3] true [.met]]

theorem before_grant :
    ¬ Covers bind (labels bind [.observe 5 .entered]) runwayA [3] ∧
      Holds (labels bind beforeGrant) 3 ∧ Open (labels bind beforeGrant) 5 ∧
      ¬ ∃ u y w, labels bind beforeGrant = u ++ y :: w ∧ Granted 3 y ∧ ¬ Open u 5 ∧
        (∀ z ∈ w, ¬ Released 3 z) ∧ ∃ z ∈ w, Opening 5 z := by
  refine ⟨fun cover => ?_, by decide +kernel, by decide +kernel, ?_⟩
  · have := cover 5 rfl (by decide +kernel)
    simp at this
  rintro ⟨u, y, w, e, g, -, -, z, mem, -⟩
  have records : labels bind beforeGrant =
      [⟨.observe 5 .entered, true⟩, ⟨.propose 3 [3] true [.met], true⟩] := by decide +kernel
  rw [records] at e
  match u, e with
  | [], e =>
    obtain ⟨rfl, -⟩ := List.cons.inj e
    exact g.2
  | [_], e =>
    obtain ⟨-, e⟩ := List.cons.inj e
    obtain ⟨-, rfl⟩ := List.cons.inj e
    simp at mem
  | _ :: _ :: _, e =>
    obtain ⟨-, e⟩ := List.cons.inj e
    obtain ⟨-, e⟩ := List.cons.inj e
    simp at e

/-- Runway B's grant and release interleave with A's inputs and change none of A's replies. -/
theorem independent_runway :
    specReplies bind (onRunway bind runwayA trace) =
      (List.zip trace expected |>.filter (fun p => decide (p.1.runway bind = runwayA))).map
        (·.2) := by
  decide +kernel

/-- The roster carries the caller's assertion.  A roster that omits the vehicle with the open duty
and is stated complete gets the tug a grant, and that roster does not cover A. -/
theorem roster_trust :
    specReply bind (labels bind (trace.take 11)) (.propose 3 [1, 2, 3, 4] true [.met]) = .granted ∧
      specReply bind (labels bind (trace.take 11)) (.propose 3 rosterA true [.met]) =
        .outstanding ∧
      ¬ Covers bind (labels bind (trace.take 11)) runwayA [1, 2, 3, 4] := by
  refine ⟨by decide +kernel, by decide +kernel, fun cover => ?_⟩
  have open5 : Open (labels bind (trace.take 11)) 5 := by decide +kernel
  have := cover 5 rfl open5
  simp at this

/-! ## Wrong machines -/

/-- The replies of any machine to a history. -/
def repliesWith {σ : Type} (start : σ) (f : σ → Input Runway Nat → σ × Reply)
    (h : List (Input Runway Nat)) : List Reply :=
  (h.foldl (fun (acc : σ × List Reply) x => ((f acc.1 x).1, acc.2 ++ [(f acc.1 x).2]))
    (start, [])).2

/-- A machine that refuses every proposal. -/
def neverGrant (st : State Runway Nat) : Input Runway Nat → State Runway Nat × Reply
  | .propose .. => (st, .held)
  | x => step bind st x

/-- A machine that trusts a reconciling visit as the owner of its runway and frees the runway. -/
def trustOwner (st : State Runway Nat) : Input Runway Nat → State Runway Nat × Reply
  | .reconcile k cs =>
    let r := (bind k).runway
    let reply := releaseReply (st.owner r) k (st.slot k) (summary cs)
    if reply = .reconciled then
      (⟨put st.owner r none, put st.slot k (releaseSlot (st.slot k))⟩, reply)
    else (st, reply)
  | x => step bind st x

/-- Both wrong machines give replies other than the specification's on the trace.  The first
refuses the arrival's grant.  The second frees runway A at the vehicle's reconciliation, grants
the crew while the tug holds A, and then finds no open item for the tug's release. -/
theorem wrong_machines :
    repliesWith State.empty neverGrant trace ≠ expected ∧
      (repliesWith State.empty trustOwner trace)[20]? = some .granted ∧
      expected[20]? = some .held ∧
      (repliesWith State.empty trustOwner trace)[21]? = some .unmatched ∧
      expected[21]? = some .reconciled := by
  decide +kernel

/-! ## External monitors -/

/-- The release requirement of visit `k`: after its latest proposal or opening, a clear
observation and then a report.  The monitor reads the stream and cannot see which proposal the
ledger granted, so every proposal of the visit restarts it: evidence before the grant never counts,
and a refused proposal after the grant can only delay a release. -/
def releaseMonitor (k : Nat) : Monitor (Action Runway Nat) (Option Observation) (Bool × Bool) where
  project
    | .observe j o => if j = k then some (some o) else none
    | .propose j .. => if j = k then some none else none
    | _ => none
  start := (false, false)
  step s e := match e with
    | none => (false, false)
    | some o =>
      if o.opens then (false, false)
      else match o with
        | .clear => (true, s.2)
        | .report => (s.1, s.2 || s.1)
        | _ => s
  result s := if s.2 then .met else .pending

/-- The grant requirement of runway `r`: failed while a closure is in force. -/
def openMonitor (r : Runway) : Monitor (Action Runway Nat) Notice Bool where
  project
    | .notice r' n => if r' = r then some n else none
    | _ => none
  start := false
  step closed n := match n with
    | .closure => true
    | .reopening => false
    | .shift => closed
  result closed := if closed then .failed else .met

def host : Host (Action Runway Nat) Runway Nat where
  action a := some a
  grantNeeds k := [(openMonitor (bind k).runway).eval]
  releaseNeeds k := [(releaseMonitor k).eval]

def keepOn (r : Runway) (a : Action Runway Nat) : Bool := decide (a.runway bind = r)

/-- Each runway's monitors read only items of that runway. -/
theorem host_local (r : Runway) : Local bind host r (keepOn r) where
  action a act e on := by
    simp only [host, Option.some.injEq] at e
    subst e
    simp [keepOn, on]
  grant k on f mem := by
    simp only [host, List.mem_singleton] at mem
    subst mem
    apply Monitor.within
    intro a some
    cases a with
    | notice r' n =>
      simp only [openMonitor] at some
      by_cases e : r' = (bind k).runway
      · simp [keepOn, Action.runway, e, on]
      · simp [e] at some
    | _ => simp [openMonitor] at some
  release k on f mem := by
    simp only [host, List.mem_singleton] at mem
    subst mem
    apply Monitor.within
    intro a some
    cases a with
    | observe j o =>
      simp only [releaseMonitor] at some
      by_cases e : j = k
      · simp [keepOn, Action.runway, e, on]
      · simp [e] at some
    | propose j roster complete =>
      simp only [releaseMonitor] at some
      by_cases e : j = k
      · simp [keepOn, Action.runway, e, on]
      · simp [e] at some
    | _ => simp [releaseMonitor] at some

/-- A stream whose checks come from the monitors.  The release of the arrival is pending before
any clear observation, pending again after a renewed entry discards the earlier clear observation
and report, and accepted after a clear observation and a report that follow the renewal.  A
closure of A fails the departure's grant until A reopens, and the departure on B is granted
meanwhile. -/
def stream : List (Action Runway Nat) :=
  [.propose 1 rosterA true, .observe 1 .issued, .observe 1 .entered, .reconcile 1,
    .observe 1 .clear, .observe 1 .report, .observe 1 .entered, .reconcile 1,
    .observe 1 .clear, .observe 1 .report, .reconcile 1,
    .notice runwayA .closure, .propose 2 rosterA true, .propose 6 [6] true,
    .notice runwayA .reopening, .propose 2 rosterA true]

def streamReplies : List Reply :=
  [.granted, .recorded, .recorded, .unendorsed .pending,
    .recorded, .recorded, .recorded, .unendorsed .pending,
    .recorded, .recorded, .reconciled,
    .recorded, .unendorsed .failed, .granted,
    .recorded, .granted]

theorem stream_replies :
    specReplies bind (host.inputs stream) = streamReplies ∧
      replies bind (host.inputs stream) = streamReplies := by
  decide +kernel

/-- Moving runway B's proposal to the start of the stream changes no reply to A's actions. -/
theorem stream_interleaving (act : Action Runway Nat) (on : act.runway bind = runwayA) :
    reply bind (host.inputs stream) (host.input stream act) =
      reply bind (host.inputs (.propose 6 [6] true :: stream.filter (· != .propose 6 [6] true)))
        (host.input (.propose 6 [6] true :: stream.filter (· != .propose 6 [6] true)) act) :=
  host_runway bind host (host_local runwayA) (by decide +kernel) on

/-- A host whose grant requirement for every visit reads the closures of runway B does not
project by runway, and B's closure changes the reply to a proposal on A. -/
def leaky : Host (Action Runway Nat) Runway Nat where
  action a := some a
  grantNeeds _ := [(openMonitor runwayB).eval]
  releaseNeeds k := [(releaseMonitor k).eval]

theorem leaky_interleaving :
    reply bind (leaky.inputs [.notice runwayB .closure])
        (leaky.input [.notice runwayB .closure] (.propose 2 rosterA true)) = .unendorsed .failed ∧
      reply bind (leaky.inputs []) (leaky.input [] (.propose 2 rosterA true)) = .granted := by
  decide +kernel

/-- Evidence recorded before the grant does not release it, also after a refused first proposal,
and a refused duplicate proposal between a clear observation and a report delays the release. -/
theorem early_evidence :
    replies bind (host.inputs [.observe 4 .clear, .observe 4 .report, .propose 4 rosterA true,
      .reconcile 4]) = [.recorded, .recorded, .granted, .unendorsed .pending] ∧
    replies bind (host.inputs [.propose 2 rosterA false, .observe 2 .clear, .observe 2 .report,
      .propose 2 rosterA true, .reconcile 2]) =
      [.incomplete, .recorded, .recorded, .granted, .unendorsed .pending] ∧
    replies bind (host.inputs [.propose 4 rosterA true, .observe 4 .entered, .observe 4 .clear,
      .propose 4 rosterA true, .observe 4 .report, .reconcile 4]) =
      [.granted, .recorded, .recorded, .reused, .recorded, .unendorsed .pending] := by
  decide +kernel

/-! ## A group through the convoy monitor -/

/-- Visit 9 is a group crossing of A whose members are the convoy visits 91 and 92, both addressed
at point 2 of A by position 1.  The members are convoy visits, not ledger visits.  The host
records each instruction to the group, each entry of the group, and each occupancy by the group
in every member's record, the occupancy as an entry, as the convoy model's `Convoy.group` does
for instructions.  The group's requirements apply to visit 9 alone. -/
def bindG : Nat → Visit Runway
  | 9 => ⟨runwayA, .crossing⟩
  | k => bind k

def member (k : Nat) : Convoy.Binding Nat := ⟨⟨k, ⟨⟨runwayA, ⟨2⟩⟩, ⟨k⟩, ⟨1⟩⟩⟩, false⟩

def members : List (Convoy.Binding Nat) := [member 91, member 92]

/-- The members are one addressed visit: the group's runway, one point, and one issuing
position. -/
theorem members_addressed :
    members.all (fun b => decide (b.runway = (bindG 9).runway) &&
      decide (b.visit.movement.point = ⟨runwayA, ⟨2⟩⟩) &&
      decide (b.visit.movement.issuer = ⟨1⟩)) = true := by
  decide

/-- The items of a stream: a ledger action, or a fact of one convoy member. -/
inductive Item where
  | act (a : Action Runway Nat)
  | fact (k : Nat) (f : Convoy.Fact)

def memberFacts (k : Nat) (h : List Item) : List Convoy.Fact :=
  h.filterMap fun
    | .fact j f => if j = k then some f else none
    | .act _ => none

/-- Every member, run through the convoy monitor on its own facts, is not outstanding, not on the
runway, and its record is not malformed. -/
def clearOn (fs : Convoy.Binding Nat → List Convoy.Fact) : Bool :=
  members.all fun b =>
    let s := (Convoy.run b (fs b)).summary b
    !s.outstanding && !s.occupies && !s.malformed

/-- The items after the latest that `p` accepts, or all of them. -/
def afterLast (p : Item → Bool) (h : List Item) : List Item :=
  (h.reverse.takeWhile fun a => !p a).reverse

/-- An opening observation of the group. -/
def groupOpening : Item → Bool
  | .act (.observe 9 o) => o.opens
  | _ => false

/-- The group was observed on the runway. -/
def groupEntered (h : List Item) : Bool :=
  h.any fun
    | .act (.observe 9 o) => o == .entered || o == .occupied
    | _ => false

/-- The group's grant requirement: fresh members, with no fact on record. -/
def membersFresh (h : List Item) : Result :=
  if members.all fun b => (memberFacts b.visit.key h).isEmpty then .met else .pending

/-- A clear observation and then a completion report, or, when neither the group nor the member
was observed on the runway, a cancellation, its acknowledgment, a stop short, and a stop
report. -/
def releasePath (entered : Bool) (fs : List Convoy.Fact) : Bool :=
  decide (List.Sublist [.clear, .completionReport] fs) ||
    (!entered && decide (List.Sublist [.cancel, .acknowledge, .stopShort, .stopReport] fs) &&
      !fs.contains .entered)

/-- The group's release requirement: every member clear on its whole record, with a release path
of every member after the group's latest opening observation. -/
def membersReleased (h : List Item) : Result :=
  if clearOn (fun b => memberFacts b.visit.key h) &&
      members.all (fun b =>
        releasePath (groupEntered h) (memberFacts b.visit.key (afterLast groupOpening h)))
  then .met else .pending

def groupHost : Host Item Runway Nat where
  action
    | .act a => some a
    | .fact .. => none
  grantNeeds k := if k = 9 then [membersFresh] else []
  releaseNeeds k := if k = 9 then [membersReleased] else []

/-- The group's release waits until the convoy monitor resolves both members: the leader's clear
observation and report leave the follower on the runway. -/
def groupStream : List Item :=
  [.act (.propose 9 [9] true), .fact 91 (.cross runwayA), .fact 92 (.cross runwayA),
    .act (.observe 9 .issued), .fact 91 .entered, .fact 92 .entered, .act (.observe 9 .entered),
    .fact 91 .clear, .fact 91 .completionReport, .act (.reconcile 9),
    .fact 92 .clear, .fact 92 .completionReport, .act (.reconcile 9)]

theorem group_replies :
    specReplies bindG (groupHost.inputs groupStream) =
        [.granted, .recorded, .recorded, .unendorsed .pending, .reconciled] ∧
      replies bindG (groupHost.inputs groupStream) =
        [.granted, .recorded, .recorded, .unendorsed .pending, .reconciled] := by
  decide +kernel

/-- A member with a record before the group's proposal is not fresh and blocks the grant; a
member clear observation without an entry is a malformed record that blocks the release; an
entry of the group after its release opens a duty that the earlier evidence does not release;
reports after a refused duplicate proposal do not release members still on the runway; and the
group's requirements serve no other visit. -/
theorem group_refusals :
    replies bindG (groupHost.inputs [.fact 91 (.cross runwayA), .act (.propose 9 [9] true)]) =
        [.unendorsed .pending] ∧
      replies bindG (groupHost.inputs [.act (.propose 9 [9] true), .fact 91 (.cross runwayA),
        .fact 92 (.cross runwayA), .act (.observe 9 .issued), .fact 91 .entered,
        .act (.observe 9 .entered), .fact 91 .clear, .fact 91 .completionReport, .fact 92 .clear,
        .fact 92 .completionReport, .act (.reconcile 9)]) =
        [.granted, .recorded, .recorded, .unendorsed .pending] ∧
      replies bindG (groupHost.inputs (groupStream ++ [.act (.observe 9 .entered),
        .act (.reconcile 9)])) =
        [.granted, .recorded, .recorded, .unendorsed .pending, .reconciled, .recorded,
          .unendorsed .pending] ∧
      replies bindG (groupHost.inputs [.act (.propose 9 [9] true), .fact 91 (.cross runwayA),
        .fact 92 (.cross runwayA), .fact 91 .entered, .fact 92 .entered,
        .act (.observe 9 .entered), .act (.propose 9 [9] true), .fact 91 .completionReport,
        .fact 92 .completionReport, .act (.reconcile 9)]) =
        [.granted, .recorded, .reused, .unendorsed .pending] ∧
      replies bindG (groupHost.inputs [.act (.propose 1 [1] true)]) =
        [.unendorsed .unknown] := by
  decide +kernel

/-- Releases that earlier forms of the requirement accepted: a member's agreement after the grant
with a closure after the crossing, completion reports with no clear observation and stop reports
with no cancellation after renewals that the host did not copy to the members, a stopped-short
path after a refused duplicate proposal while the members are on the runway, and a stopped-short
path after the group was observed occupying the runway. -/
theorem group_releases_refused :
    replies bindG (groupHost.inputs (groupStream.take 1 ++ [.fact 91 (.loa runwayA)] ++
        (groupStream.drop 1).dropLast ++ [.fact 91 (.closed runwayA), .act (.reconcile 9)])) =
        [.granted, .recorded, .recorded, .unendorsed .pending, .unendorsed .pending] ∧
      replies bindG (groupHost.inputs (groupStream ++ [.act (.observe 9 .entered),
        .fact 91 .completionReport, .fact 92 .completionReport, .act (.reconcile 9)])) =
        [.granted, .recorded, .recorded, .unendorsed .pending, .reconciled, .recorded,
          .unendorsed .pending] ∧
      replies bindG (groupHost.inputs (groupStream ++ [.act (.observe 9 .issued),
        .fact 91 .stopShort, .fact 91 .stopReport, .fact 92 .stopShort, .fact 92 .stopReport,
        .act (.reconcile 9)])) =
        [.granted, .recorded, .recorded, .unendorsed .pending, .reconciled, .recorded,
          .unendorsed .pending] ∧
      replies bindG (groupHost.inputs [.act (.propose 9 [9] true), .fact 91 (.cross runwayA),
        .fact 92 (.cross runwayA), .fact 91 .entered, .fact 92 .entered,
        .act (.observe 9 .entered), .act (.propose 9 [9] true), .fact 91 .cancel,
        .fact 91 .acknowledge, .fact 91 .stopShort, .fact 91 .stopReport, .fact 92 .cancel,
        .fact 92 .acknowledge, .fact 92 .stopShort, .fact 92 .stopReport,
        .act (.reconcile 9)]) =
        [.granted, .recorded, .reused, .unendorsed .pending] ∧
      replies bindG (groupHost.inputs [.act (.propose 9 [9] true), .fact 91 (.cross runwayA),
        .fact 92 (.cross runwayA), .act (.observe 9 .occupied), .fact 91 .cancel,
        .fact 91 .acknowledge, .fact 91 .stopShort, .fact 91 .stopReport, .fact 92 .cancel,
        .fact 92 .acknowledge, .fact 92 .stopShort, .fact 92 .stopReport,
        .act (.reconcile 9)]) =
        [.granted, .recorded, .unendorsed .pending] := by
  decide +kernel

end Demos.ATC.Ledger.Cases
