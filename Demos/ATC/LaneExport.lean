module

public import Demos.ATC.LaneVerified
public import Demos.ATC.LaneCases
public import Verified.Call

@[expose] public section

/-! The calls of `atcLane.wasm`.  `pickCall`, `blockerCall`, `grantCall`, and `eventCall` state each
export's run on every argument vector.  `Behavior` states the results on arbitrary words, `Series`
the agreement of the host's calls over any history with the independent specification after
every event, `Progress` the service of a waiting request through the calls of a run under the
premises of `Trace.served`, as the specification's grant after the run's events, and `Interface`
the module's exports, types, and initial store. -/

namespace Demos.ATC.Lane

open Wasm LeanExe.Pipeline

def Clock.list (c : Clock) : List UInt64 := [c.now, c.limit]

def ChoiceWords.list (ch : ChoiceWords) : List UInt64 := [ch.id, ch.side]

def RequestWords.list (x : RequestWords) : List UInt64 :=
  [x.id, x.side, x.clearance, x.located, x.vehicle, x.ranked, x.exit, x.asOf]

def StateWords.list (s : StateWords) : List UInt64 := [s.closed, s.holder, s.side, s.intruded]

def EventWords.list (e : EventWords) : List UInt64 := [e.tag, e.id, e.side]

/-- Every run of function 25, `pickStep`, on the clock, choice, and request words returns `out`, the
choice and the request's code, and keeps the store. -/
def Picked (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (c : Clock)
    (ch : ChoiceWords) (x : RequestWords) (out : ChoiceWords × UInt64) : Prop :=
  Runs false env mod 25 store ((c.list ++ ch.list ++ x.list).map Value.i64).reverse
    fun final vs => final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 26, `currentBlocker`, on the state words returns `code`. -/
def Blocked (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : StateWords)
    (code : UInt64) : Prop :=
  Runs false env mod 26 store (s.list.map Value.i64).reverse
    fun final vs => final = store ∧ vs = [.i64 code]

/-- Every run of function 27, `grant`, on the state and choice words returns `out`. -/
def Admitted (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : StateWords)
    (ch : ChoiceWords) (out : StateWords × UInt64) : Prop :=
  Runs false env mod 27 store ((s.list ++ ch.list).map Value.i64).reverse
    fun final vs => final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

/-- Every run of function 28, `event`, on the state and event words returns `out`. -/
def Applied (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : StateWords)
    (e : EventWords) (out : StateWords × UInt64) : Prop :=
  Runs false env mod 28 store ((s.list ++ e.list).map Value.i64).reverse
    fun final vs => final = store ∧ vs = ((out.1.list ++ [out.2]).map Value.i64).reverse

theorem pickCall (env : HostEnv Unit) (store : Store Unit) (c : Clock) (ch : ChoiceWords)
    (x : RequestWords) : Picked compiled.module env store c ch x (pickStep c ch x) := by
  have h := compiled.pickStep.pure env store (c, ch, x)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem blockerCall (env : HostEnv Unit) (store : Store Unit) (s : StateWords) :
    Blocked compiled.module env store s (currentBlocker s) := by
  have h := compiled.currentBlocker.pure env store s
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem grantCall (env : HostEnv Unit) (store : Store Unit) (s : StateWords) (ch : ChoiceWords) :
    Admitted compiled.module env store s ch (grant s ch) := by
  have h := compiled.grant.pure env store (s, ch)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

theorem eventCall (env : HostEnv Unit) (store : Store Unit) (s : StateWords) (e : EventWords) :
    Applied compiled.module env store s e (event s e) := by
  have h := compiled.event.pure env store (s, e)
  refine h.mono fun _ vs ⟨hs, hv⟩ => ⟨hs, ?_⟩
  have hw := congrArg List.reverse hv
  simp only [Scalar.values, List.reverse_reverse] at hw
  rw [hw]
  rfl

def inventory : List (UInt8 × String × Nat) :=
  [(0, "alloc", 0), (0, "release", 1), (0, "pickStep", 25), (0, "currentBlocker", 26),
    (0, "grant", 27), (0, "event", 28), (3, "allocCount", 2), (3, "freeCount", 3),
    (2, "memory", 0)]

def Interface (mod : Wasm.Module) : Prop :=
  Wasm.Encoding.Spec.Validity.Module mod ∧ Wasm.Encoding.Spec.exports mod = inventory ∧
    mod.findExport "pickStep" = some 25 ∧ mod.findExport "currentBlocker" = some 26 ∧
    mod.findExport "grant" = some 27 ∧ mod.findExport "event" = some 28 ∧ mod.imports = [] ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[25]? =
      some ⟨List.replicate 12 .i64, List.replicate 3 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[26]? =
      some ⟨List.replicate 4 .i64, [.i64]⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[27]? =
      some ⟨List.replicate 6 .i64, List.replicate 5 .i64⟩ ∧
    (Wasm.Encoding.Spec.Validity.functionTypes mod)[28]? =
      some ⟨List.replicate 7 .i64, List.replicate 5 .i64⟩ ∧
    Wasm.Encoding.Spec.dataSegments mod = [] ∧ mod.startFunc = none ∧
    Verified.Ready mod [] (Verified.initialHeap []) mod.initialStore ∧
    (∀ env store c ch x, Picked mod env store c ch x (pickStep c ch x)) ∧
    (∀ env store s, Blocked mod env store s (currentBlocker s)) ∧
    (∀ env store s ch, Admitted mod env store s ch (grant s ch)) ∧
    ∀ env store s e, Applied mod env store s e (event s e)

theorem interface : Interface compiled.module := by
  refine ⟨compiled.validity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    compiled.validity.shape.start, compiled.initial, pickCall, blockerCall, grantCall, eventCall⟩
  all_goals rw [compiled.module_eq_stated]; decide +kernel

/-! ## Arbitrary words -/

/-- Arbitrary words: every call returns results that the word-level statements `PickRaw`,
`Raw.blocker`, `Raw.grant`, and `Raw.event` give, and on the words of source values the calls
compute the source functions. -/
def Behavior (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit),
    (∀ c ch x, ∃ out, Picked mod env store c ch x out ∧ PickRaw c ch x out) ∧
    (∀ s, Blocked mod env store s (Raw.blocker s)) ∧
    (∀ s ch, Admitted mod env store s ch (Raw.grant s ch)) ∧
    (∀ s e, Applied mod env store s e (Raw.event s e)) ∧
    (∀ c (ch : Choice) (x : Request),
      Picked mod env store c (encodeChoice ch) x.words
        (encodeChoice (pick c ch x), (reason c x).code)) ∧
    (∀ t : State, Blocked mod env store (encodeState t) (blocker t).code) ∧
    (∀ (t : State) (ch : Choice), Admitted mod env store (encodeState t) (encodeChoice ch)
      (encodeState (admit t ch),
        if blocker t = .ok then (if ch.id = 0 then 11 else 0) else (blocker t).code)) ∧
    (∀ (t : State) (e : Event) (w : EventWords), e.words = some w →
      Applied mod env store (encodeState t) w
        (encodeState (step t e),
          if w.tag = 2 then (if t.holder = 0 then 16 else if (step t e).holder = 0 then 0 else 16)
          else 0))

theorem behavior : Behavior compiled.module := by
  intro env store
  refine ⟨fun c ch x => ⟨_, pickCall env store c ch x, pickStep_raw c ch x⟩,
    fun s => ?_, fun s ch => ?_, fun s e => ?_, fun c ch x => ?_, fun t => ?_,
    fun t ch => ?_, fun t e w h => ?_⟩
  · rw [← currentBlocker_raw]
    exact blockerCall env store s
  · rw [← grant_raw]
    exact grantCall env store s ch
  · rw [← event_raw]
    exact eventCall env store s e
  · rw [← pickStep_values]
    exact pickCall env store c _ _
  · rw [← currentBlocker_values]
    exact blockerCall env store _
  · rw [← grant_values]
    exact grantCall env store _ _
  · rw [← event_values t h]
    exact eventCall env store _ _

/-! ## The host's calls over a history

The module keeps no state between calls, and no call checks the host's duties.  (1) The host
keeps the four state words that the last `grant` or `event` call returned and passes them to the
next one, starting from `neutralState` when the segment enters service.  (2) For a proposal it
calls `pickStep` once for each request of its list, in the list's order and with the proposal's
clock, the first call with `neutralChoice` and each later call with the choice that the previous
call returned, and it calls `grant` with the last choice and no other.  (3) For every other event
it calls `event` with the event's words.  `Calls` states these sequences, with a `currentBlocker`
call, whose reply feeds no later call, before each proposal's pick calls, and `Tick` states them
without it; no choice and no state enters them from outside the calls.  `Series` and `Progress`
hold for every history, list, and run.  Duties (4) to (8) are what the host must add for the
specification's predicates that those theorems relate the calls to (`Eligible`, `First`,
`Opened`, `Intruded`, `Holds`, `Free`, `Grants`, and `Releases`) to describe the physical segment;
the external facts that `Demos/ATC/LaneSpec.lean` names, such as verified exits and the accuracy
of observations, remain outside the model.  (4) The list of a proposal holds every waiting request
once, in the priority order: the calls select the first eligible request of the list that the
host passes (`Answers`); for a list without repeated entries, omitting entries other than that
request leaves the final choice, and so the grant, unchanged (`omitted_words`); omitting it or
reordering the list can change the selection (`Cases.host_violations`, `Cases.omitted`).  (5) An
exit's words name the movement whose vehicle left the segment past that end, and no two grants
of the history share an identity (`Unique`).  The calls free a holder on any exit words that name
its identity and far end (`event_raw`, `Cases.host_violations`); under `Unique`, the far-end exit
words of an earlier movement leave the holder (`old_exit_words`), and near-end exit words never
free it (`event_raw`).  Since 0 identifies no movement, a history with more than `2 ^ 64 - 1`
grants cannot meet this duty; for such a history `Holds` and `Releases` need not describe the
segment, and `old_exit_words` does not apply.  (6) The history holds every closure, reopening,
proposal, exit, sighting, and clear of the segment since it entered service, in order, and every
vehicle without a grant on the segment is sighted before the next proposal.  (7) A request's
facts held at its time `asOf` and hold for `limit` time units after it, and the clock's `now` is
the time of the decision on a clock that does not run backward.
(8) The host lets a vehicle enter the segment only on grant reply 0, and only the movement that
the returned holder words name: a pick reply of 0 states that a request is eligible, and a blocker
reply of 0 that the segment is free, and neither permits entry.  `Cases.host_violations` gives
the words that the functions return to a host that breaks duties (1), (2), (4), or (5); the call
theorems give the module's results for the same words. -/

/-- The pick calls of one proposal from the choice `ch` over the request words `xs`: one call per
entry, each from the choice that the previous call returned.  `last` is the final choice and
`codes` the replies in order. -/
def Picks (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (c : Clock) :
    ChoiceWords → List RequestWords → ChoiceWords → List UInt64 → Prop
  | ch, [], last, codes => last = ch ∧ codes = []
  | ch, x :: xs, last, codes => ∃ out rest, codes = out.2 :: rest ∧
      Picked mod env store c ch x out ∧ Picks mod env store c out.1 xs last rest

/-- The calls for one event after the history `h` (newest first) from the state words `s`, ending
in the state words `s'`, with their agreement with the specification after `e :: h`.  A proposal
makes the blocker call, the pick calls over its whole list from the neutral choice, and the grant
call with their final choice.  The blocker reply is 0 exactly when the segment is free, 1 when it
is closed, 2 when it is open with an incursion, and 3 when it is open without one and held.  The
replies of the pick calls are the requests' codes, 0 exactly for the eligible ones; the final
choice carries the identity and end of the first eligible request of the list, or is neutral when
the list has none.  The grant reply is 0 exactly when the specification grants the segment, 11
exactly when the segment is free and no request is eligible, and otherwise the blocker reply.
Every other event makes one event call with its words, whose reply is 0, or for an exit 0 exactly
when the exit is the verified exit of the holder and 16 otherwise.  The returned state words are
the words of the source state after the history with the event, and they represent that
history. -/
def Answers (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (h : List Event)
    (s : StateWords) : Event → StateWords → Prop
  | .propose c q, s' => ∃ b last codes out,
      Blocked mod env store s b ∧
      (b = 0 ↔ Free h) ∧ (b = 1 ↔ ¬ Opened h) ∧ (b = 2 ↔ Opened h ∧ Intruded h) ∧
      (b = 3 ↔ Opened h ∧ ¬ Intruded h ∧ ∃ x, Holds h x) ∧
      Picks mod env store c neutralChoice (q.map Request.words) last codes ∧
      Admitted mod env store s last out ∧
      codes = q.map (fun x => (reason c x).code) ∧
      (∀ x ∈ q, (reason c x).code = 0 ↔ Eligible c x) ∧
      (∀ x, First c q x → last = encodeChoice x.choice) ∧
      ((∀ x, ¬ First c q x) → last = neutralChoice) ∧
      (out.2 = 0 ↔ ∃ x, Grants h c q x) ∧
      (out.2 = 11 ↔ Free h ∧ ∀ x, ¬ First c q x) ∧
      (out.2 = 1 ↔ ¬ Opened h) ∧
      (out.2 = 2 ↔ Opened h ∧ Intruded h) ∧
      (out.2 = 3 ↔ Opened h ∧ ¬ Intruded h ∧ ∃ x, Holds h x) ∧
      out.1 = encodeState (run (.propose c q :: h)) ∧
      Represents (stateOf out.1) (.propose c q :: h) ∧ s' = out.1
  | e, s' => ∃ w out, e.words = some w ∧ Applied mod env store s w out ∧
      (w.tag ≠ 2 → out.2 = 0) ∧
      (w.tag = 2 → (out.2 = 0 ∨ out.2 = 16) ∧ (out.2 = 0 ↔ ∃ x, Holds h x ∧ Releases x e)) ∧
      out.1 = encodeState (run (e :: h)) ∧ Represents (stateOf out.1) (e :: h) ∧ s' = out.1

/-- The calls for the events `es`, oldest first, after the history `h` from the state words `s`;
each event's calls start from the state that the previous event's calls returned. -/
def Calls (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) :
    List Event → StateWords → List Event → Prop
  | _, _, [] => True
  | h, s, e :: es => ∃ s', Answers mod env store h s e s' ∧ Calls mod env store (e :: h) s' es

/-- The results of the pick calls on words: the final choice and the replies. -/
def picks (c : Clock) : ChoiceWords → List RequestWords → ChoiceWords × List UInt64
  | ch, [] => (ch, [])
  | ch, x :: xs =>
    ((picks c (pickStep c ch x).1 xs).1, (pickStep c ch x).2 :: (picks c (pickStep c ch x).1 xs).2)

theorem picks_calls (env : HostEnv Unit) (store : Store Unit) (c : Clock) :
    ∀ (ch : ChoiceWords) (xs : List RequestWords),
      Picks compiled.module env store c ch xs (picks c ch xs).1 (picks c ch xs).2
  | _, [] => ⟨rfl, rfl⟩
  | ch, x :: xs =>
    ⟨pickStep c ch x, _, rfl, pickCall env store c ch x, picks_calls env store c _ xs⟩

theorem picks_values (c : Clock) :
    ∀ (ch : Choice) (q : List Request),
      picks c (encodeChoice ch) (q.map Request.words) =
        (encodeChoice (q.foldl (pick c) ch), q.map fun x => (reason c x).code)
  | _, [] => rfl
  | ch, x :: q => by
    simp only [List.map_cons, picks, pickStep_values, picks_values c _ q, List.foldl_cons]

/-- The pick calls of a proposal end in the words of the source selection. -/
theorem picks_select (c : Clock) (q : List Request) :
    picks c neutralChoice (q.map Request.words) =
      (encodeChoice (select c q), q.map fun x => (reason c x).code) :=
  picks_values c Choice.none q

theorem blocker_code_le (t : State) : (blocker t).code ≤ 3 := by
  unfold blocker
  repeat' split
  all_goals decide

theorem code_zero {k : Reason} : k.code = 0 ↔ k = .ok :=
  ⟨fun h => reason_code_inj (h.trans rfl), fun h => by rw [h]; rfl⟩

/-- A grant reply names a blocker exactly when the segment's blocker is that one. -/
theorem grant_blocked (t : State) (ch : Choice) {k : Reason} (hk : k ≠ .ok) :
    (grant (encodeState t) (encodeChoice ch)).2 = k.code ↔ blocker t = k := by
  rw [grant_values]
  show (if blocker t = .ok then (if ch.id = 0 then (11 : UInt64) else 0)
    else (blocker t).code) = k.code ↔ _
  by_cases ok : blocker t = .ok
  · rw [ite_eq_left ok]
    refine iff_of_false ?_ fun e => hk (e.symm.trans ok)
    by_cases z : ch.id = 0
    · rw [ite_eq_left z]
      intro e
      have le := reason_code_le k
      rw [← e] at le
      exact absurd le (by decide)
    · rw [ite_eq_right z]
      exact fun e => hk (code_zero.mp e.symm)
  · rw [ite_eq_right ok]
    exact ⟨reason_code_inj, fun e => by rw [e]⟩

/-- The event call of a closure, a reopening, a sighting, or a clear. -/
theorem plain (env : HostEnv Unit) (store : Store Unit) (h : List Event) {e : Event}
    {w : EventWords} (hw : e.words = some w) (ntag : w.tag ≠ 2) :
    ∃ w out, e.words = some w ∧ Applied compiled.module env store (encodeState (run h)) w out ∧
      (w.tag ≠ 2 → out.2 = 0) ∧
      (w.tag = 2 → (out.2 = 0 ∨ out.2 = 16) ∧ (out.2 = 0 ↔ ∃ x, Holds h x ∧ Releases x e)) ∧
      out.1 = encodeState (run (e :: h)) ∧ Represents (stateOf out.1) (e :: h) ∧
      encodeState (run (e :: h)) = out.1 := by
  refine ⟨w, _, hw, eventCall env store _ _, fun _ => ?_, fun t => absurd t ntag, ?_, ?_, ?_⟩
  · rw [event_values _ hw, ite_eq_right ntag]
  · rw [event_values _ hw]
    rfl
  · rw [event_values _ hw, stateOf_encode]
    exact run_represents (e :: h)
  · rw [event_values _ hw]
    rfl

theorem answers (env : HostEnv Unit) (store : Store Unit) (h : List Event) (e : Event) :
    Answers compiled.module env store h (encodeState (run h)) e (encodeState (run (e :: h))) := by
  have rep := run_represents h
  cases e with
  | propose c q =>
    have bcode : currentBlocker (encodeState (run h)) = (blocker (run h)).code :=
      currentBlocker_values _
    have bk : ∀ {k : Reason}, (blocker (run h)).code = k.code ↔ blocker (run h) = k :=
      ⟨reason_code_inj, fun e => by rw [e]⟩
    refine ⟨_, encodeChoice (select c q), q.map fun x => (reason c x).code,
      grant (encodeState (run h)) (encodeChoice (select c q)), blockerCall env store _,
      by rw [bcode]; exact (bk (k := .ok)).trans rep.free_iff,
      by rw [bcode]; exact (bk (k := .closed)).trans (blocker_closed rep),
      by rw [bcode]; exact (bk (k := .intruded)).trans (blocker_intruded rep),
      by rw [bcode]; exact (bk (k := .occupied)).trans (blocker_occupied rep),
      ?_, grantCall env store _ _, rfl,
      fun x _ => code_zero.trans (reason_ok c x), fun x f => by rw [select_first f], ?_, ?_, ?_,
      (grant_blocked (run h) (select c q) (k := .closed) (by decide)).trans (blocker_closed rep),
      (grant_blocked (run h) (select c q) (k := .intruded) (by decide)).trans
        (blocker_intruded rep),
      (grant_blocked (run h) (select c q) (k := .occupied) (by decide)).trans
        (blocker_occupied rep), ?_, ?_, ?_⟩
    · have := picks_calls env store c neutralChoice (q.map Request.words)
      rwa [picks_select] at this
    · intro absent
      rcases select_spec c q with ⟨x, fx, _⟩ | ⟨_, eq⟩
      · exact absurd fx (absent x)
      · rw [eq]
        rfl
    · rw [grant_values]
      show (if blocker (run h) = .ok then (if (select c q).id = 0 then (11 : UInt64) else 0)
        else (blocker (run h)).code) = 0 ↔ _
      by_cases ok : blocker (run h) = .ok
      · rw [ite_eq_left ok]
        by_cases z : (select c q).id = 0
        · rw [ite_eq_left z]
          refine iff_of_false (by decide) fun ⟨x, g⟩ => ?_
          rw [select_first g.2] at z
          exact (first_mem g.2).2.identified z
        · rw [ite_eq_right z]
          obtain ⟨x, fx, _⟩ := select_some z
          exact iff_of_true rfl ⟨x, rep.free_iff.mp ok, fx⟩
      · rw [ite_eq_right ok]
        exact iff_of_false (fun h0 => ok (code_zero.mp h0)) fun ⟨_, g⟩ => ok (rep.free_iff.mpr g.1)
    · rw [grant_values]
      show (if blocker (run h) = .ok then (if (select c q).id = 0 then (11 : UInt64) else 0)
        else (blocker (run h)).code) = 11 ↔ _
      by_cases ok : blocker (run h) = .ok
      · rw [ite_eq_left ok]
        by_cases z : (select c q).id = 0
        · rw [ite_eq_left z]
          refine iff_of_true rfl ⟨rep.free_iff.mp ok, fun x fx => ?_⟩
          rw [select_first fx] at z
          exact (first_mem fx).2.identified z
        · rw [ite_eq_right z]
          obtain ⟨x, fx, _⟩ := select_some z
          exact iff_of_false (by decide) fun ⟨_, absent⟩ => absent x fx
      · rw [ite_eq_right ok]
        refine iff_of_false (fun h11 => ?_) fun ⟨free, _⟩ => ok (rep.free_iff.mpr free)
        have := blocker_code_le (run h)
        rw [h11] at this
        exact absurd this (by decide)
    · rw [grant_values]
      rfl
    · rw [grant_values, stateOf_encode]
      exact run_represents (.propose c q :: h)
    · rw [grant_values]
      rfl
  | exit i side =>
    have w : (Event.exit i side).words = some ⟨2, i, endWord side⟩ := rfl
    refine ⟨_, _, w, eventCall env store _ _, fun t => absurd rfl t, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [event_values _ w]
      show ((if (run h).holder = 0 then (16 : UInt64) else
        if (step (run h) (.exit i side)).holder = 0 then 0 else 16) = 0) ∨ _
      by_cases z : (run h).holder = 0
      · rw [ite_eq_left z]
        exact .inr rfl
      · rw [ite_eq_right z]
        by_cases z' : (step (run h) (.exit i side)).holder = 0
        · rw [ite_eq_left z']
          exact .inl rfl
        · rw [ite_eq_right z']
          exact .inr rfl
    · rw [event_values _ w]
      show ((if (run h).holder = 0 then (16 : UInt64) else
        if (release (run h) i side).holder = 0 then 0 else 16) = 0) ↔ _
      unfold release
      by_cases z : (run h).holder = 0
      · rw [ite_eq_left z]
        refine iff_of_false (by decide) fun ⟨x, hx, _⟩ => ?_
        exact (holds_id hx) ((rep.holder x hx).1.symm.trans z)
      · rw [ite_eq_right z]
        by_cases m : i = (run h).holder ∧ side = (run h).side.other
        · rw [ite_eq_left m]
          obtain ⟨x, hx⟩ : ∃ x, Holds h x := Classical.byContradiction fun absent =>
            z (rep.free.mpr fun x hx => absent ⟨x, hx⟩)
          obtain ⟨hi, hs⟩ := rep.holder x hx
          refine iff_of_true rfl ⟨x, hx, ?_⟩
          show Event.exit i side = Event.exit x.id x.side.other
          rw [m.1, m.2, hi, hs]
        · rw [ite_eq_right m, ite_eq_right z]
          refine iff_of_false (by decide) fun ⟨x, hx, r⟩ => m ?_
          obtain ⟨hi, hs⟩ := rep.holder x hx
          obtain ⟨ri, rs⟩ := Event.exit.inj r
          exact ⟨ri.trans hi.symm, rs.trans (by rw [hs])⟩
    · rw [event_values _ w]
      rfl
    · rw [event_values _ w, stateOf_encode]
      exact run_represents (.exit i side :: h)
    · rw [event_values _ w]
      rfl
  | close => exact plain env store h rfl (by decide)
  | reopen => exact plain env store h rfl (by decide)
  | sight => exact plain env store h rfl (by decide)
  | clear => exact plain env store h rfl (by decide)

theorem calls_from (env : HostEnv Unit) (store : Store Unit) :
    ∀ (h es : List Event), Calls compiled.module env store h (encodeState (run h)) es
  | _, [] => trivial
  | h, e :: es => ⟨_, answers env store h e, calls_from env store (e :: h) es⟩

/-- For every history, oldest first, the host's calls from the neutral state agree with the
specification after every event. -/
def Series (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (es : List Event),
    Calls mod env store [] neutralState es

theorem series : Series compiled.module :=
  fun env store es => calls_from env store [] es

/-- Duty (4): omitting from a list without repeated entries some requests other than its first
eligible one leaves the final choice of the pick calls unchanged.  Omitting the first eligible
request, or reordering the list, can change it (`Cases.host_violations`, `Cases.omitted`). -/
theorem omitted_words (c : Clock) {q q' : List Request} {x : Request} (sub : q'.Sublist q)
    (nd : q.Nodup) (f : First c q x) (m : x ∈ q') :
    (picks c neutralChoice (q'.map Request.words)).1 =
      (picks c neutralChoice (q.map Request.words)).1 := by
  rw [picks_select, picks_select, select_sublist sub nd f m]

/-- Duty (5): with identities that no two grants of the history share, the exit words of an
earlier movement return the state words as received, with reply 16, and the holder keeps the
segment. -/
theorem old_exit_words (env : HostEnv Unit) (store : Store Unit) {h : List Event} {x y : Request}
    (u : Unique h) (hx : Holds h x) (hy : Granted h y) (other : y ≠ x) :
    Applied compiled.module env store (encodeState (run h)) ⟨2, y.id, endWord y.side.other⟩
      (encodeState (run h), 16) := by
  have w : (Event.exit y.id y.side.other).words = some ⟨2, y.id, endWord y.side.other⟩ := rfl
  have rep := run_represents h
  obtain ⟨hi, _⟩ := rep.holder x hx
  have ne : y.id ≠ (run h).holder := fun same =>
    other (granted_holder u hx hy (same.trans hi))
  have kept : step (run h) (.exit y.id y.side.other) = run h := by
    show release (run h) y.id y.side.other = run h
    unfold release
    rw [ite_eq_right fun m => ne m.1]
  have nz : (run h).holder ≠ 0 := hi ▸ holds_id hx
  have := eventCall env store (encodeState (run h)) ⟨2, y.id, endWord y.side.other⟩
  rw [event_values _ w, kept, ite_eq_left rfl, ite_eq_right nz, ite_eq_right nz] at this
  exact this

/-! ## Runs -/

/-- The calls of one time of a run from the state words `s`: none for a time without an event, the
pick calls over the proposal's whole list and the grant call with their final choice for a
proposal, and one event call otherwise.  `s'` is the state that the last call returned. -/
def Tick (mod : Wasm.Module) (env : HostEnv Unit) (store : Store Unit) (s : StateWords) :
    Option Event → StateWords → Prop
  | none, s' => s' = s
  | some (.propose c q), s' => ∃ last codes out,
      Picks mod env store c neutralChoice (q.map Request.words) last codes ∧
      Admitted mod env store s last out ∧ s' = out.1
  | some e, s' => ∃ w out, e.words = some w ∧ Applied mod env store s w out ∧ s' = out.1

theorem tick (env : HostEnv Unit) (store : Store Unit) (s : State) (e : Option Event) :
    Tick compiled.module env store (encodeState s) e (encodeState (advance s e)) := by
  rcases e with _ | e
  · rfl
  · cases e with
    | propose c q =>
      refine ⟨encodeChoice (select c q), q.map fun x => (reason c x).code, _, ?_,
        grantCall env store _ _, ?_⟩
      · have := picks_calls env store c neutralChoice (q.map Request.words)
        rwa [picks_select] at this
      · rw [grant_values]
        rfl
    | exit i side =>
      exact ⟨_, _, rfl, eventCall env store _ _,
        by rw [event_values (e := .exit i side) (w := ⟨2, i, endWord side⟩) _ rfl]; rfl⟩
    | close =>
      exact ⟨_, _, rfl, eventCall env store _ _,
        by rw [event_values (e := .close) (w := ⟨0, 0, 0⟩) _ rfl]; rfl⟩
    | reopen =>
      exact ⟨_, _, rfl, eventCall env store _ _,
        by rw [event_values (e := .reopen) (w := ⟨1, 0, 0⟩) _ rfl]; rfl⟩
    | sight =>
      exact ⟨_, _, rfl, eventCall env store _ _,
        by rw [event_values (e := .sight) (w := ⟨3, 0, 0⟩) _ rfl]; rfl⟩
    | clear =>
      exact ⟨_, _, rfl, eventCall env store _ _,
        by rw [event_values (e := .clear) (w := ⟨4, 0, 0⟩) _ rfl]; rfl⟩

/-- The events of a run before time `t`, newest first. -/
def Trace.history (τ : Trace) : Nat → List Event
  | 0 => []
  | t + 1 =>
    match τ.event t with
    | none => τ.history t
    | some e => e :: τ.history t

/-- A run that starts in the state after a history `h₀` is in the state after its own events and
`h₀`. -/
theorem state_history (τ : Trace) (h₀ : List Event) (start : τ.start = run h₀) :
    ∀ t, τ.state t = run (τ.history t ++ h₀)
  | 0 => start
  | t + 1 => by
    rw [Trace.state_succ, state_history τ h₀ start t]
    show advance (run (τ.history t ++ h₀)) (τ.event t) =
      run ((match τ.event t with | none => τ.history t | some e => e :: τ.history t) ++ h₀)
    cases τ.event t <;> rfl

/-- Every run: at each time the host's calls, made in time order, start from the words of the
run's state and return the words of the state at the next time, so that the calls of each time
start from the words that the calls of the time before returned, beginning with the words of the
run's start (`τ.state 0 = τ.start`).  Under the premises of `Trace.served`, the
request of identity `r` is served at some time `t` through those calls: the pick calls over the
whole list at `t` from the neutral choice end in the identity and end of its first listed entry,
and the grant call with that choice on the free state returns reply 0 and the state with that
holder.  When the run starts in the state after a history `h₀`, that grant is the specification's
grant of the entry after the run's events before `t` and `h₀`. -/
def Progress (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (τ : Trace) (r : UInt64),
    (∀ t, Tick mod env store (encodeState (τ.state t)) (τ.event t)
      (encodeState (τ.state (t + 1)))) ∧
    (Segment τ r → Queue τ r → Fair τ r → Waits τ r →
      ∃ t last codes x, Served τ r t ∧ entry r (τ.queue t) = some x ∧
        Picks mod env store (τ.clock t) neutralChoice ((τ.queue t).map Request.words) last codes ∧
        last = encodeChoice x.choice ∧
        Admitted mod env store (encodeState (τ.state t)) last
          (encodeState (τ.state (t + 1)), 0) ∧
        ∀ h₀, τ.start = run h₀ → Grants (τ.history t ++ h₀) (τ.clock t) (τ.queue t) x)

theorem progress : Progress compiled.module := by
  intro env store τ r
  refine ⟨fun t => tick env store (τ.state t) (τ.event t), fun seg que fair waits => ?_⟩
  obtain ⟨n, sn⟩ := Trace.eventually seg que fair waits
  obtain ⟨t, st, first⟩ := first_time (Served τ r) n sn
  have distinct := que.distinct t first
  obtain ⟨x, found, side⟩ := Trace.served_entry st distinct
  obtain ⟨nz, ev, free, taken⟩ := st
  have next : τ.state (t + 1) = admit (τ.state t) (select (τ.clock t) (τ.queue t)) := by
    rw [Trace.state_succ, ev]
    rfl
  rcases (admit_cases (τ.state t) (select (τ.clock t) (τ.queue t))).2.2 with
    ⟨same, _⟩ | ⟨new, newSide, ok⟩
  · rw [← next] at same
    exact absurd ((taken.symm.trans same).trans free) nz
  rw [← next] at new newSide
  have pick_eq : encodeChoice (select (τ.clock t) (τ.queue t)) = encodeChoice x.choice := by
    show (⟨(select _ _).id, endWord (select _ _).side⟩ : ChoiceWords) = ⟨x.id, endWord x.side⟩
    have xid : x.id = r := by
      have := List.find?_some found
      simpa using this
    rw [← new, taken, ← newSide, side, xid]
  refine ⟨t, encodeChoice (select (τ.clock t) (τ.queue t)),
    (τ.queue t).map fun y => (reason (τ.clock t) y).code, x, ⟨nz, ev, free, taken⟩, found, ?_,
    pick_eq, ?_, ?_⟩
  · have := picks_calls env store (τ.clock t) neutralChoice ((τ.queue t).map Request.words)
    rwa [picks_select] at this
  · have := grantCall env store (encodeState (τ.state t)) (encodeChoice x.choice)
    rw [← pick_eq, grant_values, ite_eq_left ok, ← next] at this
    have nz' : (select (τ.clock t) (τ.queue t)).id ≠ 0 := by rw [← new, taken]; exact nz
    rwa [ite_eq_right nz'] at this
  · intro h₀ start
    have hs := state_history τ h₀ start
    have hist : τ.history (t + 1) = .propose (τ.clock t) (τ.queue t) :: τ.history t := by
      show (match τ.event t with | none => _ | some e => e :: _) = _
      rw [ev]
    have before := run_represents (τ.history t ++ h₀)
    have after := run_represents (.propose (τ.clock t) (τ.queue t) :: (τ.history t ++ h₀))
    rw [← hs t] at before
    rw [show (Event.propose (τ.clock t) (τ.queue t) :: (τ.history t ++ h₀)) =
      τ.history (t + 1) ++ h₀ by rw [hist]; rfl, ← hs (t + 1)] at after
    obtain ⟨y, hy⟩ : ∃ y, Holds (τ.history (t + 1) ++ h₀) y :=
      Classical.byContradiction fun absent =>
        nz (taken.symm.trans (after.free.mpr fun y hy => absent ⟨y, hy⟩))
    rw [hist] at hy
    rcases (holds_cons _ _ y).mp hy with ⟨c, q, eq, g⟩ | ⟨old, _⟩
    · cases eq
      have yid : y.id = r := (after.holder y (by rw [hist]; exact hy)).1.symm.trans taken
      have same : entry r (τ.queue t) = some y := entry_of_mem r distinct (first_mem g.2).1 yid
      rw [found] at same
      cases same
      exact g
    · exact absurd ((before.holder y old).1.symm.trans free) (holds_id old)

/-! ## Through a passing point, word by word -/

namespace Cases

open Demos.ATC.Lane.Cases

/-- The events of the example, oldest first: the segment opens; both exits are blocked and a
proposal grants nothing; after the van moves into the passing place at end `b` the tug is
eligible and receives the segment; the tug leaves past end `b`; the van receives the segment; the
tug's exit is reported again while the van holds the segment; and the van leaves past end `a`. -/
def passingEvents : List Event :=
  [.reopen, .propose clock [tugBlocked, vanBlocked], .propose clock [vanBlocked, tug], .exit 7 .b,
    .propose clock [van], .exit 7 .b, .exit 9 .a]

/-- The exact words of every call of the example, in the order of `Calls`. -/
theorem passing_words (env : HostEnv Unit) (store : Store Unit) :
    Applied compiled.module env store ⟨1, 0, 0, 0⟩ ⟨1, 0, 0⟩ (⟨0, 0, 0, 0⟩, 0) ∧
    Blocked compiled.module env store ⟨0, 0, 0, 0⟩ 0 ∧
    Picked compiled.module env store ⟨100, 30⟩ ⟨0, 0⟩ ⟨7, 0, 2, 1, 1, 1, 1, 95⟩ (⟨0, 0⟩, 9) ∧
    Picked compiled.module env store ⟨100, 30⟩ ⟨0, 0⟩ ⟨9, 1, 2, 1, 1, 1, 1, 95⟩ (⟨0, 0⟩, 9) ∧
    Admitted compiled.module env store ⟨0, 0, 0, 0⟩ ⟨0, 0⟩ (⟨0, 0, 0, 0⟩, 11) ∧
    Blocked compiled.module env store ⟨0, 0, 0, 0⟩ 0 ∧
    Picked compiled.module env store ⟨100, 30⟩ ⟨0, 0⟩ ⟨9, 1, 2, 1, 1, 1, 1, 95⟩ (⟨0, 0⟩, 9) ∧
    Picked compiled.module env store ⟨100, 30⟩ ⟨0, 0⟩ ⟨7, 0, 2, 1, 1, 1, 2, 95⟩ (⟨7, 0⟩, 0) ∧
    Admitted compiled.module env store ⟨0, 0, 0, 0⟩ ⟨7, 0⟩ (⟨0, 7, 0, 0⟩, 0) ∧
    Applied compiled.module env store ⟨0, 7, 0, 0⟩ ⟨2, 7, 1⟩ (⟨0, 0, 0, 0⟩, 0) ∧
    Blocked compiled.module env store ⟨0, 0, 0, 0⟩ 0 ∧
    Picked compiled.module env store ⟨100, 30⟩ ⟨0, 0⟩ ⟨9, 1, 2, 1, 1, 1, 2, 95⟩ (⟨9, 1⟩, 0) ∧
    Admitted compiled.module env store ⟨0, 0, 0, 0⟩ ⟨9, 1⟩ (⟨0, 9, 1, 0⟩, 0) ∧
    Applied compiled.module env store ⟨0, 9, 1, 0⟩ ⟨2, 7, 1⟩ (⟨0, 9, 1, 0⟩, 16) ∧
    Applied compiled.module env store ⟨0, 9, 1, 0⟩ ⟨2, 9, 0⟩ (⟨0, 0, 1, 0⟩, 0) := by
  have picked {c ch x out} (h : pickStep c ch x = out) :
      Picked compiled.module env store c ch x out :=
    h ▸ pickCall env store c ch x
  have admitted {s ch out} (h : grant s ch = out) : Admitted compiled.module env store s ch out :=
    h ▸ grantCall env store s ch
  have applied {s e out} (h : event s e = out) : Applied compiled.module env store s e out :=
    h ▸ eventCall env store s e
  have blocked {s code} (h : currentBlocker s = code) : Blocked compiled.module env store s code :=
    h ▸ blockerCall env store s
  exact ⟨applied (by decide), blocked (by decide), picked (by decide), picked (by decide),
    admitted (by decide), blocked (by decide), picked (by decide), picked (by decide),
    admitted (by decide), applied (by decide), blocked (by decide), picked (by decide),
    admitted (by decide), applied (by decide), applied (by decide)⟩

/-- The words of the example are those of `Series`: the host's calls over `passingEvents` from the
neutral state agree with the specification after every event, and the call words of
`passing_words` are the requests and states of those events. -/
theorem passing_series (env : HostEnv Unit) (store : Store Unit) :
    Calls compiled.module env store [] neutralState passingEvents ∧
    neutralState = ⟨1, 0, 0, 0⟩ ∧ tugBlocked.words = ⟨7, 0, 2, 1, 1, 1, 1, 95⟩ ∧
    vanBlocked.words = ⟨9, 1, 2, 1, 1, 1, 1, 95⟩ ∧ tug.words = ⟨7, 0, 2, 1, 1, 1, 2, 95⟩ ∧
    van.words = ⟨9, 1, 2, 1, 1, 1, 2, 95⟩ ∧
    encodeState (run passingEvents.reverse) = ⟨0, 0, 1, 0⟩ :=
  ⟨series env store passingEvents, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The premises of `Progress` hold for the van in the fair run of `Demos.ATC.Lane.Cases.fair`,
which has two tugs behind it, one of which joins the list after it, and `Progress` then gives a
time at which the pick calls over the whole list end in the van's identity and end, the grant
call returns reply 0, and the specification grants the van the segment after the run's events and
the opening that precedes the run; the van is served at time 3. -/
theorem fair_van_words (env : HostEnv Unit) (store : Store Unit) :
    Segment fair 9 ∧ Queue fair 9 ∧ Fair fair 9 ∧ Waits fair 9 ∧ Served fair 9 3 ∧
    ∃ t last codes x, Served fair 9 t ∧ entry 9 (fair.queue t) = some x ∧
      Picks compiled.module env store (fair.clock t) neutralChoice
        ((fair.queue t).map Request.words) last codes ∧
      last = encodeChoice x.choice ∧
      Admitted compiled.module env store (encodeState (fair.state t)) last
        (encodeState (fair.state (t + 1)), 0) ∧
      Grants (fair.history t ++ [.reopen]) (fair.clock t) (fair.queue t) x := by
  have served : Served fair 9 3 := by
    unfold Served
    decide +kernel
  have que := fair_queue 9 3 served (by decide)
  have waits := fair_waits 9 3 van served (by decide) (by decide)
  obtain ⟨t, last, codes, x, st, found, picks, eq, admitted, spec⟩ :=
    (progress env store fair 9).2 (fair_segment 9) que (fair_fair 9) waits
  exact ⟨fair_segment 9, que, fair_fair 9, waits, served, t, last, codes, x, st, found, picks, eq,
    admitted, spec [.reopen] rfl⟩

/-- What the functions return to a host that breaks its duties.  (1) Stale state words: after the
tug's grant the state words are `⟨0, 7, 0, 0⟩` and a grant of the van is refused with reply 3,
but the words of the free segment before that grant let the van in, so that two vehicles hold
the segment.  (2) A choice of the host's own on a free segment installs identity 5, which no pick
call selected.  (4) Omitting the van, first eligible in `[van, tug]`, or reordering the list
changes the final choice.  (5) Exit words cannot tell a verified exit from a repeated exit of an
earlier movement with the same identity: when a new movement from end `a` reuses identity 7 and
holds the segment as `⟨0, 7, 0, 0⟩`, the earlier tug's exit words `⟨2, 7, 1⟩` free it with reply
0, the same words as the tug's verified exit in `passing_words`; `Cases.reused_identity` gives the
history. -/
theorem host_violations :
    grant ⟨0, 7, 0, 0⟩ ⟨9, 1⟩ = (⟨0, 7, 0, 0⟩, 3) ∧
    grant ⟨0, 0, 0, 0⟩ ⟨9, 1⟩ = (⟨0, 9, 1, 0⟩, 0) ∧
    grant ⟨0, 0, 0, 0⟩ ⟨5, 1⟩ = (⟨0, 5, 1, 0⟩, 0) ∧
    (picks clock neutralChoice [van.words, tug.words]).1 = ⟨9, 1⟩ ∧
    (picks clock neutralChoice [tug.words]).1 = ⟨7, 0⟩ ∧
    (picks clock neutralChoice [tug.words, van.words]).1 = ⟨7, 0⟩ ∧
    event ⟨0, 7, 0, 0⟩ ⟨2, 7, 1⟩ = (⟨0, 0, 0, 0⟩, 0) := by
  decide

end Cases

#print axioms pickCall
#print axioms blockerCall
#print axioms grantCall
#print axioms eventCall
#print axioms behavior
#print axioms series
#print axioms progress
#print axioms omitted_words
#print axioms old_exit_words
#print axioms interface
#print axioms Cases.passing_words
#print axioms Cases.passing_series
#print axioms Cases.fair_van_words
#print axioms Cases.host_violations

end Demos.ATC.Lane
