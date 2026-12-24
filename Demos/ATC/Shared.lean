module

public import Demos.ATC.Stream
public import Demos.ATC.AuthorityProof

@[expose] public section

/-! One serialized request to the shared runway authority, on words.  The
host holds one state word per episode and four slot words per physical
runway.  It passes the state of the calling episode and the slot of the
runway that the request's change names, and it stores both results. -/

namespace Demos.ATC.Shared

open Demos.ATC.Stream (Fields pack unpack transition)

/-- The owner of one physical runway in four words: tag, episode, departing
aircraft, and departure operation. -/
structure Slot where
  tag : UInt64
  episode : UInt64
  aircraft : UInt64
  operation : UInt64
  deriving DecidableEq, Repr

def Slot.free : Slot := ⟨0, 0, 0, 0⟩

/-- The owner that canonical words denote.  Any other words read as `none`. -/
def Slot.read (x : Slot) : Option (Option (Authority.Owner UInt64)) :=
  if x.tag = 0 ∧ x.episode = 0 ∧ x.aircraft = 0 ∧ x.operation = 0 then some none
  else if x.tag = 1 ∧ x.aircraft = 0 ∧ x.operation = 0 then some (some (.crossing x.episode))
  else if x.tag = 2 then
    some (some (.departure x.episode ⟨x.aircraft.toNat⟩ ⟨x.operation.toNat⟩))
  else none

/-- Malformed storage: a state word above the eight flags or noncanonical slot words. -/
def Malformed (state : UInt64) (x : Slot) : Prop :=
  255 < state ∨ x.read = none

/-- Tag 11 releases the departure of the message fields for the calling
episode.  Every other tag means what it means to the transition. -/
def decode (op condition : UInt64) (w : Fields) : Authority.Message :=
  if op = 11 then .releaseDeparture w.departure
  else .ofInput (Stream.decode op condition w)

/-- The runway whose slot the host passes: the runway of the change, or the
plan's runway for an observation. -/
def select {ι : Type} (c : Authority.Setup ι) (q : Authority.Request ι) : Runway :=
  match q.change c with
  | .keep => (c.plan q.episode).crossing.point.runway
  | .grant r _ => r
  | .release r _ => r

/-- 0 for an accepted observation, 1 for an accepted proposal or release,
the transition's code for a local refusal, and 15 for a conflict. -/
def answerCode : Authority.Message → Authority.Reply → UInt64
  | .observe _, .ok => 0
  | _, .ok => 1
  | _, .refused d => Stream.code d
  | _, .conflict => 15

/-- The host's words represent the episode's plan, the airport facts, the
episode's state, and the owner of the selected runway. -/
structure Represented (c : Authority.Setup UInt64) (s : Authority.Book UInt64)
    (q : Authority.Request UInt64) (site active : UInt64) (p : Fields) (state : UInt64)
    (x : Slot) : Prop where
  plan : c.plan q.episode = p.plan
  table : p.Table c.field site active
  state : state = pack (s.states q.episode)
  slot : x.read = some (s.slots (select c q))

/-- The results represent the authority's reply and its next book at the
episode and the selected runway, and every other episode and runway keeps
its value. -/
structure Agrees (c : Authority.Setup UInt64) (s : Authority.Book UInt64)
    (q : Authority.Request UInt64) (out : UInt64 × UInt64 × Slot) : Prop where
  state : out.1 = pack ((Authority.advance c s q).states q.episode)
  reply : out.2.1 = answerCode q.message (Authority.answer c s q)
  slot : out.2.2.read = some ((Authority.advance c s q).slots (select c q))
  episodes : ∀ e, e ≠ q.episode → (Authority.advance c s q).states e = s.states e
  runways : ∀ r, r ≠ select c q → (Authority.advance c s q).slots r = s.slots r

/-! The program. -/

def Slot.canonical (x : Slot) : Bool :=
  x.tag == 2 || (x.tag == 1 || x.tag == 0 && x.episode == 0) && x.aircraft == 0 &&
    x.operation == 0

def releaseSlot (state episode : UInt64) (w : Fields) (x : Slot) : UInt64 × UInt64 × Slot :=
  if x.tag = 2 ∧ x.episode = episode ∧ x.aircraft = w.departureAircraft ∧
      x.operation = w.operation then (state, 1, Slot.free)
  else (state, 15, x)

/-- The slot change of a proposal that the transition accepted, with `next`
the transition's state. -/
def commitSlot (op state episode next : UInt64) (w : Fields) (x : Slot) :
    UInt64 × UInt64 × Slot :=
  if op = 9 then
    if x.tag = 1 ∧ x.episode = episode then (next, 1, Slot.free) else (state, 15, x)
  else if x.tag = 0 then
    if op = 8 then (next, 1, ⟨1, episode, 0, 0⟩)
    else (next, 1, ⟨2, episode, w.departureAircraft, w.operation⟩)
  else (state, 15, x)

def shared (site active : UInt64) (p : Fields) (state op condition : UInt64) (w : Fields)
    (episode : UInt64) (x : Slot) : UInt64 × UInt64 × Slot :=
  if x.canonical && state ≤ 255 then
    if op = 11 then releaseSlot state episode w x
    else
      let out := transition site active p state op condition w
      if out.2 = 1 then commitSlot op state episode out.1 w x else (out.1, out.2, x)
  else (state, 16, x)

/-! Canonical slot words. -/

namespace Slot

theorem read_free : Slot.free.read = some none := by
  simp [read, free]

theorem read_crossing (e : UInt64) : (⟨1, e, 0, 0⟩ : Slot).read = some (some (.crossing e)) := by
  simp [read]

theorem read_departure (e a k : UInt64) :
    (⟨2, e, a, k⟩ : Slot).read = some (some (.departure e ⟨a.toNat⟩ ⟨k.toNat⟩)) := by
  simp [read]

theorem canonical_iff (x : Slot) : x.canonical = true ↔ x.read ≠ none := by
  rcases x with ⟨t, e, a, k⟩
  simp only [canonical, read]
  repeat' split
  all_goals grind

theorem free_iff {x : Slot} {o : Option (Authority.Owner UInt64)} (h : x.read = some o) :
    x.tag = 0 ↔ o = none := by
  rcases x with ⟨t, e, a, k⟩
  simp only [read] at h
  repeat' split at h
  all_goals grind

theorem crossing_iff {x : Slot} {o : Option (Authority.Owner UInt64)} (e : UInt64)
    (h : x.read = some o) : x.tag = 1 ∧ x.episode = e ↔ o = some (.crossing e) := by
  rcases x with ⟨t, f, a, k⟩
  simp only [read] at h
  repeat' split at h
  all_goals grind

theorem departure_iff {x : Slot} {o : Option (Authority.Owner UInt64)} (e a k : UInt64)
    (h : x.read = some o) :
    x.tag = 2 ∧ x.episode = e ∧ x.aircraft = a ∧ x.operation = k ↔
      o = some (.departure e ⟨a.toNat⟩ ⟨k.toNat⟩) := by
  rcases x with ⟨t, f, b, l⟩
  simp only [read] at h
  repeat' split at h
  all_goals cases h <;> simp_all [UInt64.toNat_inj]

/-- Canonical words are unique: two slots that read as one owner are equal. -/
theorem read_injective {x y : Slot} {o : Option (Authority.Owner UInt64)}
    (hx : x.read = some o) (hy : y.read = some o) : x = y := by
  rcases x with ⟨t, e, a, k⟩
  rcases y with ⟨t', e', a', k'⟩
  simp only [read] at hx hy
  repeat' split at hx
  all_goals repeat' split at hy
  all_goals cases hx <;> simp_all [UInt64.toNat_inj]

end Slot

/-! The decoded request and the selected runway. -/

theorem decode_propose {op condition : UInt64} {w : Fields} {cmd : Action}
    (h : Stream.decode op condition w = .propose cmd) :
    (op = 8 ∧ condition ≤ 1 ∧ cmd = .cross w.crossing (condition == 1)) ∨
      (op = 9 ∧ cmd = .reportComplete) ∨ (op = 10 ∧ cmd = .reserveDeparture w.departure) := by
  unfold Stream.decode at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals grind

theorem decode_observe {op condition : UInt64} {w : Fields} {f : Observation}
    (h : Stream.decode op condition w = .observe f) :
    ¬(op = 8 ∧ condition ≤ 1) ∧ op ≠ 9 ∧ op ≠ 10 := by
  unfold Stream.decode at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals grind

/-- The host's rule for the slot to pass. -/
theorem select_eq {c : Authority.Setup UInt64} {e op condition : UInt64} {p w : Fields}
    (plan : c.plan e = p.plan) :
    select c ⟨e, decode op condition w⟩ =
      if op = 8 ∧ condition ≤ 1 then w.runway
      else if op = 10 ∨ op = 11 then w.departure.runway
      else p.runway := by
  by_cases h11 : op = 11
  · simp [select, decode, h11, Authority.Request.change]
  · simp only [select, decode, h11, ite_false]
    cases hi : Stream.decode op condition w with
    | observe f =>
      obtain ⟨h8, h9, h10⟩ := decode_observe hi
      simp [Authority.Message.ofInput, Authority.Request.change, h8, h10, plan,
        Fields.plan, Fields.crossing, Fields.location]
    | propose cmd =>
      rcases decode_propose hi with ⟨h8, hc, rfl⟩ | ⟨h9, rfl⟩ | ⟨h10, rfl⟩
      · simp [Authority.Message.ofInput, Authority.Request.change, h8, hc,
          Fields.crossing, Fields.location]
      · simp [Authority.Message.ofInput, Authority.Request.change, h9, plan,
          Fields.plan, Fields.crossing, Fields.location]
      · simp [Authority.Message.ofInput, Authority.Request.change, h10]

/-- A request changes the state of its own episode and the slot of the selected runway only. -/
theorem advance_frame {ι : Type} [DecidableEq ι] (c : Authority.Setup ι) (s : Authority.Book ι)
    (q : Authority.Request ι) :
    (∀ e, e ≠ q.episode → (Authority.advance c s q).states e = s.states e) ∧
    (∀ r, r ≠ select c q → (Authority.advance c s q).slots r = s.slots r) := by
  unfold Authority.advance
  split
  · refine ⟨fun e he => ?_, fun r hr => ?_⟩
    · simp [Authority.commit, Authority.Request.forEpisode, Ne.symm he]
    · simp only [Authority.commit]
      unfold select at hr
      cases h : q.change c with
      | keep => rfl
      | grant t u =>
        rw [h] at hr
        simp [Authority.Change.write, Ne.symm hr]
      | release t u =>
        rw [h] at hr
        simp [Authority.Change.write, Ne.symm hr]
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem answer_refused {ι : Type} [DecidableEq ι] {c : Authority.Setup ι} {s : Authority.Book ι}
    {q : Authority.Request ι} {d : Decision} (h : Authority.answer c s q = .refused d) :
    d ≠ .accept := by
  unfold Authority.answer at h
  dsimp only at h
  split at h
  · cases h
    assumption
  · split at h <;> cases h

theorem code_refused (d : Decision) (h : d ≠ .accept) : 2 ≤ Stream.code d ∧ Stream.code d ≤ 14 := by
  cases d <;> first | exact absurd rfl h | decide

theorem code_le (d : Decision) : Stream.code d ≤ 14 := by
  cases d <;> decide

/-! Agreement with the shared authority. -/

theorem transition_eq {c : Authority.Setup UInt64} {s : Authority.Book UInt64}
    {e site active state op condition : UInt64} {p w : Fields}
    (table : p.Table c.field site active) (packed : state = pack (s.states e)) :
    transition site active p state op condition w =
      let out := step c.field p.plan (s.states e) (Stream.decode op condition w)
      (pack out.1, Stream.reply out.2) := by
  rw [packed]
  exact Stream.process_eq table (s.states e) ⟨op, condition, w⟩

/-- The selected slot test controls both writes.  On a conflict neither
the tentative episode state nor the proposed owner becomes visible. -/
theorem resolve {c : Authority.Setup UInt64} {s : Authority.Book UInt64}
    {q : Authority.Request UInt64} {state next : UInt64} {x y : Slot}
    {ok : Prop} [Decidable ok]
    (packed : state = pack (s.states q.episode))
    (held : x.read = some (s.slots (select c q)))
    (accept : Authority.localDecision c s q = .accept)
    (gate : ok ↔ (q.change c).enabled s.slots = true)
    (updated : next = pack ((Authority.commit c s q).states q.episode))
    (written : y.read = some ((Authority.commit c s q).slots (select c q))) :
    Agrees c s q (if ok then (next, answerCode q.message .ok, y) else (state, 15, x)) := by
  have frame := advance_frame c s q
  by_cases allowed : ok
  · have yes : Authority.answer c s q = .ok := by
      simp [Authority.answer, accept, gate.mp allowed]
    rw [ite_eq_left allowed]
    refine ⟨?_, ?_, ?_, frame.1, frame.2⟩
    · simpa [Authority.advance, yes] using updated
    · rw [yes]
    · simpa [Authority.advance, yes] using written
  · have no : Authority.answer c s q = .conflict := by
      simp [Authority.answer, accept, ← gate, allowed]
    rw [ite_eq_right allowed]
    refine ⟨?_, ?_, ?_, frame.1, frame.2⟩
    · simpa [Authority.advance, no] using packed
    · rw [no]
      cases q.message <;> rfl
    · simpa [Authority.advance, no] using held

/-- For storage that represents a book, the call computes the authority's
reply and next book at the calling episode and the selected runway. -/
theorem shared_agrees (c : Authority.Setup UInt64) (s : Authority.Book UInt64)
    (e site active state op condition : UInt64) (p w : Fields) (x : Slot)
    (rep : Represented c s ⟨e, decode op condition w⟩ site active p state x) :
    Agrees c s ⟨e, decode op condition w⟩ (shared site active p state op condition w e x) := by
  obtain ⟨plan, table, packed, held⟩ := rep
  dsimp only at plan packed
  have frame := advance_frame c s ⟨e, decode op condition w⟩
  have bound : state ≤ 255 := packed ▸ (Stream.pack_spec _).2
  have canon : x.canonical = true := (Slot.canonical_iff x).mpr (by simp [held])
  have entry : shared site active p state op condition w e x =
      if op = 11 then releaseSlot state e w x
      else if (transition site active p state op condition w).2 = 1 then
        commitSlot op state e (transition site active p state op condition w).1 w x
      else ((transition site active p state op condition w).1,
        (transition site active p state op condition w).2, x) := by
    simp [shared, canon, bound]
  rw [entry]
  revert frame held
  by_cases h11 : op = 11
  · have hq : decode op condition w = .releaseDeparture w.departure := by simp [decode, h11]
    rw [hq]
    simp only [h11, ite_true]
    intro held frame
    unfold releaseSlot
    refine resolve packed held rfl ?_ ?_ ?_
    · simpa only [select, Fields.departure, Authority.Request.change, Authority.Change.enabled,
        decide_eq_true_eq] using
        Slot.departure_iff e w.departureAircraft w.operation held
    · simpa [Authority.commit, Authority.Request.forEpisode, Authority.Message.event] using packed
    · simp [select, Authority.commit, Authority.Request.change, Authority.Change.write, Slot.read_free]
  · have hq : decode op condition w = .ofInput (Stream.decode op condition w) := by
      simp [decode, h11]
    rw [hq]
    simp only [h11, ite_false, transition_eq table packed]
    cases hi : Stream.decode op condition w with
    | observe f =>
      intro held frame
      have ha : Authority.answer c s ⟨e, .ofInput (.observe f)⟩ = .ok := rfl
      have hadv : Authority.advance c s ⟨e, .ofInput (.observe f)⟩ =
          Authority.commit c s ⟨e, .ofInput (.observe f)⟩ := by
        rw [Authority.advance, ha, ite_eq_left rfl]
      have zero : Stream.reply (step c.field p.plan (s.states e) (.observe f)).2 = 0 := rfl
      simp only [zero, show ((0 : UInt64) = 1) = False by decide, ite_false]
      refine ⟨?_, ?_, ?_, frame.1, frame.2⟩
      · rw [hadv]
        simp [step, Authority.commit, Authority.Request.forEpisode, Authority.Message.event,
          Authority.Message.ofInput, plan]
      · rw [ha]
        rfl
      · rw [hadv]
        simpa [step, Stream.reply, Authority.commit, Authority.Request.change,
          Authority.Change.write, Authority.Message.ofInput] using held
    | propose cmd =>
      intro held frame
      have local_ : Authority.localDecision c s ⟨e, .ofInput (.propose cmd)⟩ =
          check c.field p.plan (s.states e) cmd := by
        simp [Authority.localDecision, Authority.Message.ofInput, plan]
      by_cases hd : check c.field p.plan (s.states e) cmd = .accept
      · have one : Stream.reply (step c.field p.plan (s.states e) (.propose cmd)).2 = 1 := by
          simp [step, hd, Stream.reply, Stream.code]
        have next : (step c.field p.plan (s.states e) (.propose cmd)).1 =
            update p.plan (s.states e) (.committed cmd) := by
          simp [step, hd]
        simp only [one, ite_true, next]
        have state_ok : pack (update p.plan (s.states e) (.committed cmd)) =
            pack ((Authority.commit c s ⟨e, .propose cmd⟩).states e) := by
          simp [Authority.commit, Authority.Request.forEpisode, Authority.Message.event, plan]
        have local_ok := local_.trans hd
        rcases decode_propose hi with ⟨h8, _, rfl⟩ | ⟨h9, rfl⟩ | ⟨h10, rfl⟩
        · simp only [commitSlot, ite_eq_right (show op ≠ 9 by rw [h8]; decide), ite_eq_left h8]
          refine resolve packed held local_ok ?_ state_ok ?_
          · simpa only [select, Authority.Change.enabled, Authority.Request.change,
              Authority.Message.ofInput, decide_eq_true_eq] using Slot.free_iff held
          · simp [select, Authority.commit, Authority.Request.change, Authority.Message.ofInput,
              Authority.Change.write, Slot.read_crossing]
        · rw [commitSlot, ite_eq_left h9]
          refine resolve packed held local_ok ?_ state_ok ?_
          · simpa only [select, Authority.Change.enabled, Authority.Request.change,
              Authority.Message.ofInput, decide_eq_true_eq] using Slot.crossing_iff e held
          · simp [select, Authority.commit, Authority.Request.change, Authority.Message.ofInput,
              Authority.Change.write, Slot.read_free]
        · simp only [commitSlot, ite_eq_right (show op ≠ 9 by rw [h10]; decide),
            ite_eq_right (show op ≠ 8 by rw [h10]; decide)]
          refine resolve packed held local_ok ?_ state_ok ?_
          · simpa only [select, Authority.Change.enabled, Authority.Request.change,
              Authority.Message.ofInput, decide_eq_true_eq] using Slot.free_iff held
          · simp [select, Authority.commit, Authority.Request.change, Authority.Message.ofInput,
              Authority.Change.write, Slot.read_departure, Fields.departure]
      · have reply_ : Stream.reply (step c.field p.plan (s.states e) (.propose cmd)).2 =
            Stream.code (check c.field p.plan (s.states e) cmd) := rfl
        have same : (step c.field p.plan (s.states e) (.propose cmd)).1 = s.states e := by
          simp [step, hd]
        have ne : Stream.code (check c.field p.plan (s.states e) cmd) ≠ 1 := by
          have := code_refused _ hd
          intro h
          rw [h] at this
          exact absurd this.1 (by decide)
        have answer_eq : Authority.answer c s ⟨e, .ofInput (.propose cmd)⟩ =
            .refused (check c.field p.plan (s.states e) cmd) := by
          simp [Authority.answer, local_, hd]
        have kept : Authority.advance c s ⟨e, .ofInput (.propose cmd)⟩ = s := by
          rw [Authority.advance, answer_eq]
          simp
        simp only [reply_, same, ne, ite_false]
        refine ⟨?_, ?_, ?_, frame.1, frame.2⟩
        · rw [kept]
        · rw [answer_eq]
          rfl
        · rw [kept]
          exact held

/-! Malformed storage. -/

theorem transition_reply_le (site active : UInt64) (p : Fields) (state op condition : UInt64)
    (w : Fields) : (transition site active p state op condition w).2 ≤ 14 := by
  unfold transition Stream.advance
  repeat' split
  all_goals first | exact code_le _ | exact (by decide : (0 : UInt64) ≤ 14)

theorem shared_rejects (site active : UInt64) (p : Fields) (state op condition : UInt64)
    (w : Fields) (e : UInt64) (x : Slot) (bad : Malformed state x) :
    shared site active p state op condition w e x = (state, 16, x) := by
  have stop : (x.canonical && decide (state ≤ 255)) = false := by
    rcases bad with h | h
    · simp [UInt64.not_le.mpr h]
    · simp [show x.canonical = false by simpa using mt (Slot.canonical_iff x).mp (by simpa using h)]
  simp [shared, stop]

theorem shared_reply_le (site active : UInt64) (p : Fields) (state op condition : UInt64)
    (w : Fields) (e : UInt64) (x : Slot) (good : ¬ Malformed state x) :
    (shared site active p state op condition w e x).2.1 ≤ 15 := by
  have bound : state ≤ 255 := UInt64.not_lt.mp fun h => good (.inl h)
  have canon : x.canonical = true := (Slot.canonical_iff x).mpr fun h => good (.inr h)
  have low := transition_reply_le site active p state op condition w
  simp only [shared, canon, bound, decide_true, Bool.and_self, ite_true]
  split
  · unfold releaseSlot
    split
    all_goals first | exact (by decide : (1 : UInt64) ≤ 15) | exact UInt64.le_refl 15
  · split
    · unfold commitSlot
      repeat' split
      all_goals first | exact (by decide : (1 : UInt64) ≤ 15) | exact UInt64.le_refl 15
    · exact UInt64.le_trans low (by decide)

/-- Code 16 occurs exactly for malformed storage, and then the call returns
the state and slot words as it received them. -/
theorem shared_storage (site active : UInt64) (p : Fields) (state op condition : UInt64)
    (w : Fields) (e : UInt64) (x : Slot) :
    ((shared site active p state op condition w e x).2.1 = 16 ↔ Malformed state x) ∧
      (Malformed state x → shared site active p state op condition w e x = (state, 16, x)) := by
  refine ⟨⟨fun h => Classical.byContradiction fun good => ?_, fun bad => ?_⟩,
    shared_rejects site active p state op condition w e x⟩
  · have := shared_reply_le site active p state op condition w e x good
    rw [h] at this
    exact absurd this (by decide)
  · rw [shared_rejects site active p state op condition w e x bad]

/-! Acceptance at every reachable book. -/

theorem answerCode_ok {ι : Type} [DecidableEq ι] (c : Authority.Setup ι) (s : Authority.Book ι)
    (q : Authority.Request ι) :
    answerCode q.message (Authority.answer c s q) = answerCode q.message .ok ↔
      Authority.answer c s q = .ok := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  cases ha : Authority.answer c s q with
  | ok => rfl
  | refused d =>
    have range := code_refused d (answer_refused ha)
    rw [ha] at h
    cases hm : q.message <;> simp only [answerCode, hm] at h <;> rw [h] at range <;>
      exact absurd range.1 (by decide)
  | conflict =>
    rw [ha] at h
    cases hm : q.message <;> simp [answerCode, hm] at h

/-- After any finite list of requests, the call's reply is the ok code exactly
when the authority's history allows the request. -/
theorem shared_allows (c : Authority.Setup UInt64) (qs : List (Authority.Request UInt64))
    (e site active state op condition : UInt64) (p w : Fields) (x : Slot)
    (rep : Represented c (Authority.execute c qs) ⟨e, decode op condition w⟩ site active p state x) :
    (shared site active p state op condition w e x).2.1 = answerCode (decode op condition w) .ok ↔
      Authority.Allows c (Authority.ledger c qs) ⟨e, decode op condition w⟩ := by
  rw [(shared_agrees c _ e site active state op condition p w x rep).reply]
  exact (answerCode_ok c _ _).trans (Authority.next_iff c qs _)

/-- The representation holds of the empty book for every request. -/
theorem represented_empty (p w : Fields) (e op condition : UInt64) :
    Represented ⟨⟨⟨p.airport.toNat⟩, [p.plan.assignment]⟩, fun _ => p.plan⟩ Authority.empty
      ⟨e, decode op condition w⟩ p.airport 1 p 0 Slot.free :=
  ⟨rfl, ⟨rfl, by simp⟩, rfl, Slot.read_free⟩

/-! Every well-formed word vector represents some book. -/

theorem pack_unpack {x : UInt64} (h : x ≤ 255) : pack (unpack x) = x := by
  have all : ∀ n : Fin 256, pack (unpack (UInt64.ofNat n)) = UInt64.ofNat n := by
    decide +kernel
  have small : x.toNat < 256 := by
    rw [UInt64.le_iff_toNat_le] at h
    exact Nat.lt_succ_of_le h
  simpa using all ⟨x.toNat, small⟩

theorem represented_exists (site active : UInt64) (p : Fields) (state op condition : UInt64)
    (w : Fields) (e : UInt64) (x : Slot) (good : ¬ Malformed state x) :
    ∃ (c : Authority.Setup UInt64) (s : Authority.Book UInt64),
      Represented c s ⟨e, decode op condition w⟩ site active p state x := by
  have bound : state ≤ 255 := UInt64.not_lt.mp fun h => good (.inl h)
  obtain ⟨o, ho⟩ : ∃ o, x.read = some o := Option.ne_none_iff_exists'.mp fun h => good (.inr h)
  refine ⟨⟨⟨⟨site.toNat⟩, if active = 1 then [p.plan.assignment] else []⟩, fun _ => p.plan⟩,
    ⟨fun _ => unpack state, fun _ => o⟩, rfl, ⟨rfl, ?_⟩, (pack_unpack bound).symm, ho⟩
  by_cases h : active = 1 <;> simp [h]

end Demos.ATC.Shared
