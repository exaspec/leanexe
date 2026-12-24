module

public import Demos.ATC.ConvoyVerified
public import Demos.ATC.ConvoyCalls
public import Verified.Call

@[expose] public section

/-! Calls of the compiled convoy checker, `atcConvoy.wasm`.

| Export | Entry | Arguments | Results |
|---|---|---|---|
| `observe` | 13 | key, airport, strip, previous, duty, authority, cover airport, cover strip, subject, tag, fact airport, fact strip | duty, authority, cover airport, cover strip, reply |
| `findings` | 18 | duty, authority, cover airport, cover strip | fifteen words |
| `start` | 19 | complete | occupied, blocked, doubtful |
| `tally` | 20 | airport, strip, occupied, blocked, doubtful, visit airport, visit strip, duty, authority, cover airport, cover strip | occupied, blocked, doubtful |
| `verdict` | 21 | occupied, blocked, doubtful | occupancy, grant |
| `details` | 22 | duty, authority, cover airport, cover strip | nine words |

Every export keeps the store and returns its Lean function's value on every word (`Interface`).
`Behavior` states the answers on arbitrary words: refused words, the unchanged state of another
visit, closure of valid states, agreement with the typed monitor for every valid state, and the
roster's soundness: a free runway or an allowed grant needs the complete word 1 and valid states
of every listed visit of the runway whose typed member shows no occupancy or outstanding
condition.  `Series` follows real calls over any stream and any finite list of visits: each call
takes the words that the previous call returned, the findings and details after every prefix are
the specification's predicates, each reply is the specified one, a fact of another visit leaves
the state, and the roster's calls give the specification's verdicts.

The theorems trust the caller for the following.  Each key binds one immutable visit, and the
binding words that the caller passes with it, the runway and the previous-runway word, are those
of that visit.  The state words passed to a call are the words that the previous call for the same
key returned, starting from four zeros.  `valid` refuses words out of range and a covering runway
without coverage, but accepts in-range words that no history reaches, and the theorems relate such
words to the typed monitor's member and not to any record.  A call with reply 0 records no fact:
the visit's record is then incomplete, so the caller passes a complete word other than 1 to every
roster that lists the visit, or withholds the verdicts.  A roster query passes one runway
`(ra, rs)` to every call, starts with `start` on the complete word, passes the tally words that
each `tally` call returned to the next call, one call for each listed visit with the state words
that the visit's latest call returned after every input up to the query, and reads `verdict` on
the last tally words.  A `verdict` call on other words answers for no roster.  The roster lists
every relevant participant of the runway with its own binding and state, and the complete word is
1 only for a complete roster.  An emergency alert without positive evidence of vehicles,
equipment, or personnel on the runway is an `emergencyCall`, which changes no state, so while
that evidence is missing the caller passes a complete word other than 1.  A conflicting grant
needs both verdict words 1, a free runway and an allowed grant: the pair (2, 1) arises from an
active emergency site, which occupies the runway without an outstanding member.  The facts, their
order, and their interpretation are the caller's evidence, as the documentation of
`Demos.ATC.Convoy` describes. -/

namespace Demos.ATC.Convoy.Words

open Wasm LeanExe.Pipeline Demos.ATC.Convoy

abbrev Five := UInt64 × UInt64 × UInt64 × UInt64 × UInt64
abbrev Three := UInt64 × UInt64 × UInt64

def Five.words (o : Five) : List UInt64 := [o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2]

def Details.words (r : Details) : List UInt64 :=
  [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2]

def Report.words (r : Report) : List UInt64 :=
  [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    r.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

/-- Every run of entry `entry` with the arguments `args` keeps the store and returns `out`. -/
def Returned (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (entry : Nat)
    (args out : List UInt64) : Prop :=
  Runs false env mod entry store (args.map Value.i64).reverse
    fun final vs => final = store ∧ vs = (out.map Value.i64).reverse

def observeArgs (key ra rs pred duty authority ca cs subject tag xa xs : UInt64) : List UInt64 :=
  [key, ra, rs, pred, duty, authority, ca, cs, subject, tag, xa, xs]

def tallyArgs (ra rs o b d ma ms duty authority ca cs : UInt64) : List UInt64 :=
  [ra, rs, o, b, d, ma, ms, duty, authority, ca, cs]

theorem observe_call (env : HostEnv Unit) (store : Store Unit)
    (key ra rs pred duty authority ca cs subject tag xa xs : UInt64) :
    Returned compiled.module env store 13
      (observeArgs key ra rs pred duty authority ca cs subject tag xa xs)
      (observe key ra rs pred duty authority ca cs subject tag xa xs |> Five.words) := by
  have h := compiled.observe.pure env store
    (key, ra, rs, pred, duty, authority, ca, cs, subject, tag, xa, xs)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem findings_call (env : HostEnv Unit) (store : Store Unit) (duty authority ca cs : UInt64) :
    Returned compiled.module env store 18 [duty, authority, ca, cs]
      (findings duty authority ca cs |> Report.words) := by
  have h := compiled.findings.pure env store (duty, authority, ca, cs)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem start_call (env : HostEnv Unit) (store : Store Unit) (complete : UInt64) :
    Returned compiled.module env store 19 [complete]
      [(start complete).1, (start complete).2.1, (start complete).2.2] := by
  have h := compiled.start.pure env store complete
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem tally_call (env : HostEnv Unit) (store : Store Unit)
    (ra rs o b d ma ms duty authority ca cs : UInt64) :
    Returned compiled.module env store 20 (tallyArgs ra rs o b d ma ms duty authority ca cs)
      [(tally ra rs o b d ma ms duty authority ca cs).1,
        (tally ra rs o b d ma ms duty authority ca cs).2.1,
        (tally ra rs o b d ma ms duty authority ca cs).2.2] := by
  have h := compiled.tally.pure env store (ra, rs, o, b, d, ma, ms, duty, authority, ca, cs)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem verdict_call (env : HostEnv Unit) (store : Store Unit) (o b d : UInt64) :
    Returned compiled.module env store 21 [o, b, d] [(verdict o b d).1, (verdict o b d).2] := by
  have h := compiled.verdict.pure env store (o, b, d)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem details_call (env : HostEnv Unit) (store : Store Unit) (duty authority ca cs : UInt64) :
    Returned compiled.module env store 22 [duty, authority, ca, cs]
      (details duty authority ca cs |> Details.words) := by
  have h := compiled.details.pure env store (duty, authority, ca, cs)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "observe", 13), (0, "findings", 18), (0, "start", 19),
    (0, "tally", 20), (0, "verdict", 21), (0, "details", 22), (3, "allocCount", 2),
    (3, "freeCount", 3), (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "observe" = some 13 ∧ mod.findExport "findings" = some 18 ∧
    mod.findExport "start" = some 19 ∧ mod.findExport "tally" = some 20 ∧
    mod.findExport "verdict" = some 21 ∧ mod.findExport "details" = some 22 ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[13]? =
      some ⟨List.replicate 12 .i64, List.replicate 5 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[18]? =
      some ⟨List.replicate 4 .i64, List.replicate 15 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[19]? =
      some ⟨List.replicate 1 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[20]? =
      some ⟨List.replicate 11 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[21]? =
      some ⟨List.replicate 3 .i64, List.replicate 2 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[22]? =
      some ⟨List.replicate 4 .i64, List.replicate 9 .i64⟩ ∧
    mod.imports = [] ∧ Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    ∀ env store,
      (∀ key ra rs pred duty authority ca cs subject tag xa xs,
        Returned mod env store 13
          (observeArgs key ra rs pred duty authority ca cs subject tag xa xs)
          (observe key ra rs pred duty authority ca cs subject tag xa xs |> Five.words)) ∧
      (∀ duty authority ca cs, Returned mod env store 18 [duty, authority, ca, cs]
          (findings duty authority ca cs |> Report.words)) ∧
      (∀ complete, Returned mod env store 19 [complete]
          [(start complete).1, (start complete).2.1, (start complete).2.2]) ∧
      (∀ ra rs o b d ma ms duty authority ca cs,
        Returned mod env store 20 (tallyArgs ra rs o b d ma ms duty authority ca cs)
          [(tally ra rs o b d ma ms duty authority ca cs).1,
            (tally ra rs o b d ma ms duty authority ca cs).2.1,
            (tally ra rs o b d ma ms duty authority ca cs).2.2]) ∧
      (∀ o b d, Returned mod env store 21 [o, b, d] [(verdict o b d).1, (verdict o b d).2]) ∧
      (∀ duty authority ca cs, Returned mod env store 22 [duty, authority, ca, cs]
          (details duty authority ca cs |> Details.words))

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial, fun env store =>
      ⟨observe_call env store, findings_call env store, start_call env store, tally_call env store,
        verdict_call env store, details_call env store⟩⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel


/-! ## Every input word -/

/-- The words that `observe` refuses: a previous-runway word above 1, state words that `valid`
refuses, and tag and runway words that `tagOk` refuses. -/
def Refused (pred duty authority ca cs tag xa xs : UInt64) : Prop :=
  pred > 1 ∨ valid duty authority ca cs = false ∨ tagOk tag xa xs = false

/-- The answer of `observe` to arbitrary words.  Reply 0 occurs exactly on refused words, and
returns the state words as received.  Unrefused words of another key return the state words with
reply 2.  Valid state words stay valid.  Unrefused words of the call's own key are the words of a
canonical state and of an event, and the result is the state `t` of the word step, whose member
is the typed monitor's step on the event's fact for every binding of the runway words and the
previous-runway word, with reply 3 when `t` records a malformed record and 1 otherwise. -/
def ObserveAnswer (key ra rs pred duty authority ca cs subject tag xa xs : UInt64) (out : Five) :
    Prop :=
  (out.2.2.2.2 = 0 ↔ Refused pred duty authority ca cs tag xa xs) ∧
  (Refused pred duty authority ca cs tag xa xs → out = (duty, authority, ca, cs, 0)) ∧
  (¬Refused pred duty authority ca cs tag xa xs → subject ≠ key →
    out = (duty, authority, ca, cs, 2)) ∧
  (valid duty authority ca cs = true → valid out.1 out.2.1 out.2.2.1 out.2.2.2.1 = true) ∧
  (¬Refused pred duty authority ca cs tag xa xs → subject = key →
    ∃ (w : State) (e : Event) (t : State), w.Canon ∧ w.words = (duty, authority, ca, cs) ∧
      e.tag = tag ∧ e.runway = (xa, xs) ∧ t = advance ra rs (pred == 1) w tag xa xs ∧ t.Canon ∧
      out = (packDuty t.duty, packAuthority t.authority, t.coverAirport, t.coverStrip,
        if t.duty.malformed then 3 else 1) ∧
      ∀ b : Binding UInt64, b.runway = runwayOf ra rs → b.predecessor = (pred == 1) →
        t.toMember = step b w.toMember e.fact)

/-- `observe` on the words of a canonical state and of an event. -/
theorem observe_event (key ra rs subject : UInt64) {pred : UInt64} (hp : ¬pred > 1) {w : State}
    (c : w.Canon) (e : Event) :
    observe key ra rs pred (packDuty w.duty) (packAuthority w.authority) w.coverAirport
        w.coverStrip subject e.tag e.runway.1 e.runway.2 =
      if subject = key then
        (packDuty (advance ra rs (pred == 1) w e.tag e.runway.1 e.runway.2).duty,
          packAuthority (advance ra rs (pred == 1) w e.tag e.runway.1 e.runway.2).authority,
          (advance ra rs (pred == 1) w e.tag e.runway.1 e.runway.2).coverAirport,
          (advance ra rs (pred == 1) w e.tag e.runway.1 e.runway.2).coverStrip,
          if (advance ra rs (pred == 1) w e.tag e.runway.1 e.runway.2).duty.malformed then 3
          else 1)
      else (packDuty w.duty, packAuthority w.authority, w.coverAirport, w.coverStrip, 2) := by
  have ok := tagOk_event e
  by_cases eq : subject = key
  · simp [observe, hp, valid_words c, ok, eq, unpack_words]
  · simp [observe, hp, valid_words c, ok, eq]

theorem observe_answer (key ra rs pred duty authority ca cs subject tag xa xs : UInt64) :
    ObserveAnswer key ra rs pred duty authority ca cs subject tag xa xs
      (observe key ra rs pred duty authority ca cs subject tag xa xs) := by
  by_cases r : Refused pred duty authority ca cs tag xa xs
  · have eq : observe key ra rs pred duty authority ca cs subject tag xa xs =
        (duty, authority, ca, cs, 0) := by
      unfold observe
      rw [ite_eq_left (by rcases r with r | r | r <;> simp [r])]
    rw [eq]
    exact ⟨⟨fun _ => r, fun _ => rfl⟩, fun _ => rfl, fun nr => absurd r nr, fun hv => hv,
      fun nr => absurd r nr⟩
  · have np : ¬pred > 1 := fun x => r (.inl x)
    have hv : valid duty authority ca cs = true := Bool.not_eq_false _ ▸ fun x => r (.inr (.inl x))
    have ht : tagOk tag xa xs = true := Bool.not_eq_false _ ▸ fun x => r (.inr (.inr x))
    obtain ⟨w, c, hw⟩ := valid_iff.mp hv
    obtain ⟨e, rfl, er⟩ := event_of_tagOk ht
    simp only [State.words, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    have ex : xa = e.runway.1 ∧ xs = e.runway.2 := by rw [er]; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := ex
    rw [observe_event key ra rs subject np c e]
    by_cases same : subject = key
    · rw [ite_eq_left same]
      refine ⟨⟨fun z => ?_, fun x => absurd x r⟩, fun x => absurd x r, fun _ ne => absurd same ne,
        fun _ => valid_words (canon_advance c e), fun _ _ => ⟨w, e, _, c, rfl, rfl, rfl, rfl,
          canon_advance c e, rfl, fun b hb hp => ?_⟩⟩
      · dsimp only at z
        split at z <;> simp at z
      · rw [← hp]
        exact advance_event b hb w e
    · rw [ite_eq_right same]
      exact ⟨⟨fun z => by simp at z, fun x => absurd x r⟩, fun x => absurd x r, fun _ _ => rfl,
        fun _ => valid_words c, fun _ x => absurd x same⟩

/-- The answer of `findings` to arbitrary words: fifteen zeros for state words that `valid`
refuses, and otherwise 1 followed by the criteria of the typed monitor's member that the words
encode, for every binding. -/
def FindingsAnswer (duty authority ca cs : UInt64) (r : Report) : Prop :=
  (valid duty authority ca cs = false → r = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) ∧
  (valid duty authority ca cs = true → ∃ w : State, w.Canon ∧ w.words = (duty, authority, ca, cs) ∧
    ∀ b : Binding UInt64,
      r = (1, bit w.toMember.occupied, bit w.toMember.site, bit w.toMember.issued.unresolved,
        bit w.toMember.working, bit w.toMember.covered, bit w.toMember.authorized,
        bit w.toMember.premature, bit w.toMember.conflict, bit w.toMember.inArea,
        bit (w.toMember.inArea && !(w.toMember.areaAgreement && w.toMember.radio)),
        bit w.toMember.areaConflict, bit w.toMember.crossed, bit w.toMember.malformed,
        bit (w.toMember.summary b).outstanding))

theorem findings_answer (duty authority ca cs : UInt64) :
    FindingsAnswer duty authority ca cs (findings duty authority ca cs) := by
  refine ⟨fun bad => by simp [findings, bad], fun hv => ?_⟩
  obtain ⟨w, c, hw⟩ := valid_iff.mp hv
  refine ⟨w, c, hw, fun b => ?_⟩
  simp only [State.words, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
  rw [findings_state c, summary_state]
  rfl

/-- The answer of `details` to arbitrary words: nine zeros for state words that `valid` refuses,
and otherwise 1 followed by the remaining flags of the typed monitor's member that the words
encode and the words of its covering runway, which are 0 unless coverage is in force. -/
def DetailsAnswer (duty authority ca cs : UInt64) (r : Details) : Prop :=
  (valid duty authority ca cs = false → r = (0, 0, 0, 0, 0, 0, 0, 0, 0)) ∧
  (valid duty authority ca cs = true → ∃ w : State, w.Canon ∧ w.words = (duty, authority, ca, cs) ∧
    w.toMember.coverRunway = runwayOf ca cs ∧
    r = (1, bit w.toMember.transit, bit w.toMember.closed, bit w.toMember.agreement,
      bit w.toMember.areaAgreement, bit w.toMember.radio, bit w.toMember.prior, ca, cs))

theorem details_answer (duty authority ca cs : UInt64) :
    DetailsAnswer duty authority ca cs (details duty authority ca cs) := by
  refine ⟨fun bad => by simp [details, bad], fun hv => ?_⟩
  obtain ⟨w, c, hw⟩ := valid_iff.mp hv
  refine ⟨w, c, hw, ?_⟩
  simp only [State.words, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
  exact ⟨rfl, details_state c⟩

/-- The roster's calls from the tally words `acc`: one `tally` call for each listed visit, each
taking the tally words that the previous call returned, and a `verdict` call that returns
`out`. -/
def RosterCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (ra rs : UInt64) :
    Three → List Listed → UInt64 × UInt64 → Prop
  | acc, [], out => Returned mod env store 21 [acc.1, acc.2.1, acc.2.2] [out.1, out.2]
  | acc, m :: ms, out =>
    Returned mod env store 20
      (tallyArgs ra rs acc.1 acc.2.1 acc.2.2 m.visit.airport m.visit.strip m.words.1 m.words.2.1
        m.words.2.2.1 m.words.2.2.2)
      [(tallyCall ra rs acc m).1, (tallyCall ra rs acc m).2.1, (tallyCall ra rs acc m).2.2] ∧
    RosterCalls mod env store ra rs (tallyCall ra rs acc m) ms out

/-- The roster's calls: `start` on the complete word, then the calls of `RosterCalls`. -/
def RosterRun (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit)
    (ra rs complete : UInt64) (ms : List Listed) (out : UInt64 × UInt64) : Prop :=
  Returned mod env store 19 [complete]
      [(start complete).1, (start complete).2.1, (start complete).2.2] ∧
    RosterCalls mod env store ra rs (start complete) ms out

theorem roster_calls (env : HostEnv Unit) (store : Store Unit) (ra rs : UInt64) (acc : Three)
    (ms : List Listed) :
    RosterCalls compiled.module env store ra rs acc ms
      (verdict (rawTally ra rs acc ms).1 (rawTally ra rs acc ms).2.1
        (rawTally ra rs acc ms).2.2) := by
  induction ms generalizing acc with
  | nil => exact verdict_call env store _ _ _
  | cons m ms ih => exact ⟨tally_call env store _ _ _ _ _ _ _ _ _ _ _, ih _⟩

theorem roster_run (env : HostEnv Unit) (store : Store Unit) (ra rs complete : UInt64)
    (ms : List Listed) :
    RosterRun compiled.module env store ra rs complete ms
      (verdict (tallyWords ra rs complete ms).1 (tallyWords ra rs complete ms).2.1
        (tallyWords ra rs complete ms).2.2) :=
  ⟨start_call env store complete, roster_calls env store ra rs (start complete) ms⟩

/-- Valid state words of every listed visit of the runway, whose typed member's summary shows no
occupancy and no malformed record for every binding. -/
def ClearMembers (ra rs : UInt64) (ms : List Listed) : Prop :=
  ∀ m ∈ ms, m.onRunway ra rs → m.ok ∧ ∀ b : Binding UInt64,
    (m.state.toMember.summary b).occupies = false ∧ (m.state.toMember.summary b).malformed = false

/-- Valid state words of every listed visit of the runway, whose typed member's summary shows no
outstanding condition and no malformed record for every binding. -/
def UnblockedMembers (ra rs : UInt64) (ms : List Listed) : Prop :=
  ∀ m ∈ ms, m.onRunway ra rs → m.ok ∧ ∀ b : Binding UInt64,
    (m.state.toMember.summary b).outstanding = false ∧
      (m.state.toMember.summary b).malformed = false

theorem clear_members {ra rs : UInt64} {ms : List Listed}
    (h : ∀ m ∈ ms, m.onRunway ra rs → m.ok ∧ m.state.duty.occupied = false ∧
      m.state.duty.site = false ∧ m.state.duty.malformed = false) : ClearMembers ra rs ms :=
  fun m mem on => by
    obtain ⟨ok, o, st, ml⟩ := h m mem on
    exact ⟨ok, fun b => by simp [summary_state, o, st, ml]⟩

theorem unblocked_members {ra rs : UInt64} {ms : List Listed}
    (h : ∀ m ∈ ms, m.onRunway ra rs → m.ok ∧ outstanding m.state = false ∧
      m.state.duty.malformed = false) : UnblockedMembers ra rs ms :=
  fun m mem on => by
    obtain ⟨ok, out, ml⟩ := h m mem on
    exact ⟨ok, fun b => by simp [summary_state, out, ml]⟩

/-- Every call on arbitrary words keeps the store and returns the answers above.  The roster's
calls on arbitrary words return a free runway only for starting tally words with no occupancy and
no doubt and a list whose visits of the runway all have valid state words whose typed member
shows no occupancy and no malformed record, and an allowed grant only for starting tally words
with no block and no doubt and a list whose visits of the runway all have valid state words whose
typed member shows no outstanding condition and no malformed record.  From `start`, either answer
needs the complete word 1. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ key ra rs pred duty authority ca cs subject tag xa xs, ∃ out : Five,
      Returned mod env store 13 (observeArgs key ra rs pred duty authority ca cs subject tag xa xs)
        (Five.words out) ∧
        ObserveAnswer key ra rs pred duty authority ca cs subject tag xa xs out) ∧
    (∀ duty authority ca cs, ∃ r : Report,
      Returned mod env store 18 [duty, authority, ca, cs] (Report.words r) ∧
        FindingsAnswer duty authority ca cs r) ∧
    (∀ duty authority ca cs, ∃ r : Details,
      Returned mod env store 22 [duty, authority, ca, cs] (Details.words r) ∧
        DetailsAnswer duty authority ca cs r) ∧
    (∀ (ra rs : UInt64) (acc : Three) (ms : List Listed), ∃ out : UInt64 × UInt64,
      RosterCalls mod env store ra rs acc ms out ∧
      (out.1 = 1 → acc.1 = 0 ∧ acc.2.2 = 0 ∧ ClearMembers ra rs ms) ∧
      (out.2 = 1 → acc.2.1 = 0 ∧ acc.2.2 = 0 ∧ UnblockedMembers ra rs ms)) ∧
    (∀ (ra rs complete : UInt64) (ms : List Listed), ∃ out : UInt64 × UInt64,
      RosterRun mod env store ra rs complete ms out ∧
      (out.1 = 1 → complete = 1 ∧ ClearMembers ra rs ms) ∧
      (out.2 = 1 → complete = 1 ∧ UnblockedMembers ra rs ms))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun key ra rs pred duty authority ca cs subject tag xa xs =>
      ⟨_, observe_call env store key ra rs pred duty authority ca cs subject tag xa xs,
        observe_answer key ra rs pred duty authority ca cs subject tag xa xs⟩,
    fun duty authority ca cs => ⟨_, findings_call env store duty authority ca cs,
      findings_answer duty authority ca cs⟩,
    fun duty authority ca cs => ⟨_, details_call env store duty authority ca cs,
      details_answer duty authority ca cs⟩,
    fun ra rs acc ms => ⟨_, roster_calls env store ra rs acc ms, fun free => ?_, fun allowed => ?_⟩,
    fun ra rs complete ms => ⟨_, roster_run env store ra rs complete ms, fun free => ?_,
      fun allowed => ?_⟩⟩
  · obtain ⟨o, d, rest⟩ := free_sound ra rs acc ms free
    exact ⟨o, d, clear_members rest⟩
  · obtain ⟨b, d, rest⟩ := allowed_sound ra rs acc ms allowed
    exact ⟨b, d, unblocked_members rest⟩
  · exact ⟨start_complete (.inl free),
      clear_members (free_sound ra rs (start complete) ms free).2.2⟩
  · exact ⟨start_complete (.inr allowed),
      unblocked_members (allowed_sound ra rs (start complete) ms allowed).2.2⟩

/-! ## Real calls over streams and rosters -/

/-- The `findings` and `details` calls on the words `w` return the specification's findings and
remaining flags of the visit's facts after the inputs `past`. -/
def Reads (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (v : Visit)
    (b : Binding UInt64) (w : Words) (past : List Input) : Prop :=
  Returned mod env store 18 [w.1, w.2.1, w.2.2.1, w.2.2.2]
      (Report.words (specFindings b (facts v.key (past.map Input.typed)))) ∧
    Returned mod env store 22 [w.1, w.2.1, w.2.2.1, w.2.2.2]
      (Details.words (specDetails b (facts v.key (past.map Input.typed))))

/-- The calls of the visit `v` for the inputs `rest`, from the state words `w` after the inputs
`past`.  Before every input and after the last, `Reads` holds of the current words.  Each
`observe` call takes the words that the previous call returned and returns the specified reply,
and the words after an input of another visit are the words before it. -/
def VisitCalls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (v : Visit)
    (b : Binding UInt64) : Words → List Input → List Input → Prop
  | w, past, [] => Reads mod env store v b w past
  | w, past, i :: rest =>
    Reads mod env store v b w past ∧
    Returned mod env store 13
      (observeArgs v.key v.airport v.strip v.previous w.1 w.2.1 w.2.2.1 w.2.2.2 i.subject
        i.event.tag i.event.runway.1 i.event.runway.2) (Five.words (call v w i)) ∧
    (call v w i).2.2.2.2 = reply v.key (facts v.key (past.map Input.typed)) i ∧
    (i.subject ≠ v.key → callWords v w i = w) ∧
    VisitCalls mod env store v b (callWords v w i) (past ++ [i]) rest

theorem visit_calls (env : HostEnv Unit) (store : Store Unit) (v : Visit) (hp : v.previous ≤ 1)
    (b : Binding UInt64) (m : Matches b v) (rest past : List Input) :
    VisitCalls compiled.module env store v b (wordTrace v past) past rest := by
  have found : ∀ past, Reads compiled.module env store v b (wordTrace v past) past :=
    fun past => by
      have e := findings_trace v hp b m past
      dsimp only at e
      refine ⟨?_, ?_⟩
      · rw [← e]
        exact findings_call env store _ _ _ _
      · rw [← details_trace v hp b m past]
        exact details_call env store _ _ _ _
  induction rest generalizing past with
  | nil => exact found past
  | cons i rest ih =>
    refine ⟨found past, observe_call env store _ _ _ _ _ _ _ _ _ _ _ _,
      reply_trace v hp b m past i, fun ne => ?_, ?_⟩
    · obtain ⟨w, c, eq, -⟩ := wordTrace_spec v hp b m past
      rw [eq]
      simp only [callWords]
      rw [call_event c v hp]
      simp [ne, State.words]
    · have next : callWords v (wordTrace v past) i = wordTrace v (past ++ [i]) := by
        simp [wordTrace, List.foldl_append]
      rw [next]
      exact ih (past ++ [i])

/-- The roster of the specification for the visits `ms` after the stream `h`, complete when the
complete word is 1. -/
def specRoster (complete : UInt64) (h : List Input) (ms : List (Binding UInt64 × Visit)) :
    Roster UInt64 :=
  ⟨ms.map fun m => (m.1, facts m.2.key (h.map Input.typed)), complete == 1⟩

/-- The listed words of the visits `ms` after the calls for the stream `h`. -/
def listed (h : List Input) (ms : List (Binding UInt64 × Visit)) : List Listed :=
  ms.map fun m => ⟨m.2, wordTrace m.2 h⟩

/-- Real calls over every stream, every finite list of visits, and every complete word, with no
bound on the length of either.  The calls of each visit follow `VisitCalls` from four zeros, and
the roster's calls over the state words that those calls reach return the codes of the
specification's verdicts of known occupancy and of the unresolved-member criterion. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (ra rs complete : UInt64) (h : List Input)
    (ms : List (Binding UInt64 × Visit)), (∀ m ∈ ms, Matches m.1 m.2 ∧ m.2.previous ≤ 1) →
    (∀ m ∈ ms, VisitCalls mod env store m.2 m.1 (0, 0, 0, 0) [] h) ∧
    RosterRun mod env store ra rs complete (listed h ms)
      (verdictCode (occupancy (runwayOf ra rs) (specRoster complete h ms)),
        grantCode (permits (runwayOf ra rs) (specRoster complete h ms)))

theorem series : Series compiled.module := by
  intro env store ra rs complete h ms hm
  refine ⟨fun m mem => ?_, ?_⟩
  · obtain ⟨mm, pm⟩ := hm m mem
    exact visit_calls env store m.2 pm m.1 mm h []
  · have run := roster_run env store ra rs complete (listed h ms)
    have spec : verdict (tallyWords ra rs complete (listed h ms)).1
        (tallyWords ra rs complete (listed h ms)).2.1
        (tallyWords ra rs complete (listed h ms)).2.2 =
        (verdictCode (occupancy (runwayOf ra rs) (specRoster complete h ms)),
          grantCode (permits (runwayOf ra rs) (specRoster complete h ms))) :=
      roster_spec ra rs complete h ms hm
    rw [spec] at run
    exact run

/-! ## Real calls on one stream

Runway words (1, 1) and (1, 2) stand for two runways of one airport.  The stream instructs the
visits with keys 1 and 2 as a group to cross (1, 1); key 1 reads back, both enter, a visit with
key 3 crosses (1, 2), key 1 clears and reports completion, key 2 receives a stop instruction, and
a second visit of key 1's member, with key 4 and a previous runway, receives an instruction to
cross (1, 1) with no prior crossing on record. -/

def bindAt (k : UInt64) (m : Nat) (a s : UInt64) (p : Bool) : Binding UInt64 :=
  ⟨⟨k, ⟨⟨runwayOf a s, ⟨1⟩⟩, ⟨m⟩, ⟨1⟩⟩⟩, p⟩

def lead : Binding UInt64 × Visit := (bindAt 1 11 1 1 false, ⟨1, 1, 1, 0⟩)
def follower : Binding UInt64 × Visit := (bindAt 2 12 1 1 false, ⟨2, 1, 1, 0⟩)
def other : Binding UInt64 × Visit := (bindAt 3 13 1 2 false, ⟨3, 1, 2, 0⟩)
def again : Binding UInt64 × Visit := (bindAt 4 11 1 1 true, ⟨4, 1, 1, 1⟩)

def stream : List Input :=
  [⟨1, .cross 1 1⟩, ⟨2, .cross 1 1⟩, ⟨1, .readback⟩, ⟨1, .entered⟩, ⟨2, .entered⟩,
    ⟨3, .cross 1 2⟩, ⟨3, .entered⟩, ⟨3, .clear⟩, ⟨3, .completionReport⟩, ⟨1, .clear⟩,
    ⟨1, .completionReport⟩, ⟨2, .stopCall⟩, ⟨4, .cross 1 1⟩]

def everyone : List (Binding UInt64 × Visit) := [lead, follower, other, again]

theorem everyone_fits : ∀ m ∈ everyone, Matches m.1 m.2 ∧ m.2.previous ≤ 1 := by
  unfold Matches
  decide +kernel

theorem fits_of_sub {ms : List (Binding UInt64 × Visit)} (sub : ∀ m ∈ ms, m ∈ everyone) :
    ∀ m ∈ ms, Matches m.1 m.2 ∧ m.2.previous ≤ 1 := fun m mem => everyone_fits m (sub m mem)

/-- The specification's verdicts on runway (1, 1) for four rosters after the stream: the
follower's entry and the stop instruction leave the runway occupied and blocked; the completed
leader and the visit of the other runway leave it free and allowed; an incomplete roster gives
unknown in both; and the premature instruction of the second visit blocks a runway with no known
occupancy. -/
theorem stream_codes :
    (verdictCode (occupancy (runwayOf 1 1) (specRoster 1 stream everyone)),
        grantCode (permits (runwayOf 1 1) (specRoster 1 stream everyone))) = (2, 2) ∧
      (verdictCode (occupancy (runwayOf 1 1) (specRoster 1 stream [lead, other])),
        grantCode (permits (runwayOf 1 1) (specRoster 1 stream [lead, other]))) = (1, 1) ∧
      (verdictCode (occupancy (runwayOf 1 1) (specRoster 0 stream [lead])),
        grantCode (permits (runwayOf 1 1) (specRoster 0 stream [lead]))) = (3, 3) ∧
      (verdictCode (occupancy (runwayOf 1 1) (specRoster 1 stream [lead, again])),
        grantCode (permits (runwayOf 1 1) (specRoster 1 stream [lead, again]))) = (1, 2) := by
  decide +kernel

/-- The real calls of the roster API over the state words that the calls of each visit reach
return the verdict words of `stream_codes`. -/
theorem stream_rosters (env : HostEnv Unit) (store : Store Unit) :
    RosterRun compiled.module env store 1 1 1 (listed stream everyone) (2, 2) ∧
      RosterRun compiled.module env store 1 1 1 (listed stream [lead, other]) (1, 1) ∧
      RosterRun compiled.module env store 1 1 0 (listed stream [lead]) (3, 3) ∧
      RosterRun compiled.module env store 1 1 1 (listed stream [lead, again]) (1, 2) := by
  obtain ⟨c1, c2, c3, c4⟩ := stream_codes
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← c1]
    exact (series env store 1 1 1 stream everyone everyone_fits).2
  · rw [← c2]
    exact (series env store 1 1 1 stream [lead, other]
      (fits_of_sub (by simp [everyone]))).2
  · rw [← c3]
    exact (series env store 1 1 0 stream [lead] (fits_of_sub (by simp [everyone]))).2
  · rw [← c4]
    exact (series env store 1 1 1 stream [lead, again] (fits_of_sub (by simp [everyone]))).2

/-- The specification's findings after the stream: the leader crossed; the follower occupies the
runway, keeps its duty open, and has no present authorization after the stop instruction; and the
second visit's instruction is premature and leaves its duty open. -/
theorem stream_findings :
    Report.words (specFindings lead.1 (facts 1 (stream.map Input.typed))) =
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] ∧
      Report.words (specFindings follower.1 (facts 2 (stream.map Input.typed))) =
        [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
      Report.words (specFindings again.1 (facts 4 (stream.map Input.typed))) =
        [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] := by
  decide +kernel

/-- A `findings` call on the state words that the calls of each visit reach returns the words of
`stream_findings`. -/
theorem stream_calls (env : HostEnv Unit) (store : Store Unit) :
    Returned compiled.module env store 18
        [(wordTrace lead.2 stream).1, (wordTrace lead.2 stream).2.1,
          (wordTrace lead.2 stream).2.2.1, (wordTrace lead.2 stream).2.2.2]
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] ∧
      Returned compiled.module env store 18
        [(wordTrace follower.2 stream).1, (wordTrace follower.2 stream).2.1,
          (wordTrace follower.2 stream).2.2.1, (wordTrace follower.2 stream).2.2.2]
        [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
      Returned compiled.module env store 18
        [(wordTrace again.2 stream).1, (wordTrace again.2 stream).2.1,
          (wordTrace again.2 stream).2.2.1, (wordTrace again.2 stream).2.2.2]
        [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] := by
  obtain ⟨f1, f2, f4⟩ := stream_findings
  have at_end : ∀ m ∈ everyone, Returned compiled.module env store 18
      [(wordTrace m.2 stream).1, (wordTrace m.2 stream).2.1, (wordTrace m.2 stream).2.2.1,
        (wordTrace m.2 stream).2.2.2]
      (Report.words (specFindings m.1 (facts m.2.key (stream.map Input.typed)))) := fun m mem => by
    obtain ⟨mm, pm⟩ := everyone_fits m mem
    have e := findings_trace m.2 pm m.1 mm stream
    dsimp only at e
    rw [← e]
    exact findings_call env store _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have r := at_end lead (by simp [everyone])
    rw [show lead.2.key = 1 from rfl, f1] at r
    exact r
  · have r := at_end follower (by simp [everyone])
    rw [show follower.2.key = 2 from rfl, f2] at r
    exact r
  · have r := at_end again (by simp [everyone])
    rw [show again.2.key = 4 from rfl, f4] at r
    exact r

#print axioms observe_call
#print axioms findings_call
#print axioms start_call
#print axioms tally_call
#print axioms verdict_call
#print axioms details_call
#print axioms interface
#print axioms observe_answer
#print axioms findings_answer
#print axioms details_answer
#print axioms behavior
#print axioms visit_calls
#print axioms series
#print axioms stream_rosters
#print axioms stream_calls

end Demos.ATC.Convoy.Words
