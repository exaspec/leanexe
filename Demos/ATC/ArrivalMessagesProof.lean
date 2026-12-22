module

public import Demos.ATC.ArrivalMessages
public import Demos.ATC.ArrivalDutyExport

@[expose] public section

/-! The host's gathering of a split advisory against the policy, and its calls.

`supplied_iff` shows that the `Fact.or` fold of an item over the addressed transmissions is the
fact that `Supplied` states, and `mem_addressed_split` states which transmissions are addressed
without the cut's `takeWhile`.  `host_spec` gives each of the four results of `host` as the code of
`ItemJudged` with the policy's supplied fact, under the trigger's judgment, for valid trigger,
knowledge, and coverage words.  `item_meaning` states what met, failed, pending, and not
applicable rest on in terms of the events, and `judged_item_undetermined` what unknown and
inconsistent rest on.
`after_closure` shows that events after the first matching closure marker change nothing,
`required_delivered` that the required items are met exactly when the trigger applies and each
required item was supplied by an addressed transmission, and `message_calls` that the real calls
of the compiled `trigger` and `advisory` return those results. -/

namespace Demos.ATC.ArrivalMessages

open Demos.ATC.ArrivalDuty

/-! ## The fold and the policy -/

/-- The fact of a list: established when some fact is, conflicting when none is established and
some conflicts, unknown when none conflicts and some is unknown, and excluded otherwise. -/
def summary (xs : List Fact) : Fact :=
  if Fact.yes ∈ xs then .yes else if Fact.conflict ∈ xs then .conflict
  else if Fact.unknown ∈ xs then .unknown else .no

theorem foldl_or (ms : List Fact) (a : Fact) : ms.foldl Fact.or a = summary (a :: ms) := by
  induction ms generalizing a with
  | nil => cases a <;> decide
  | cons m ms ih =>
    rw [List.foldl_cons, ih]
    by_cases y : Fact.yes ∈ ms <;> by_cases c : Fact.conflict ∈ ms <;>
      by_cases u : Fact.unknown ∈ ms <;> cases a <;> cases m <;> simp [summary, Fact.or, y, c, u]

theorem summary_supplied (ms : List Fact) (f : Fact) : summary (.no :: ms) = f ↔ Supplied ms f := by
  have hall : (∀ m ∈ ms, m = .no) ↔ (Fact.yes ∉ ms ∧ Fact.conflict ∉ ms ∧ Fact.unknown ∉ ms) := by
    constructor
    · intro h
      refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩ <;> cases h _ m
    · rintro ⟨y, c, u⟩ m hm
      cases m
      · exact absurd hm y
      · rfl
      · exact absurd hm u
      · exact absurd hm c
  by_cases y : Fact.yes ∈ ms <;> by_cases c : Fact.conflict ∈ ms <;>
    by_cases u : Fact.unknown ∈ ms <;> cases f <;> simp [summary, Supplied, y, c, u, hall]

/-- The fold of an item from `.no` is the fact that the policy states. -/
theorem supplied_iff (ms : List Fact) (f : Fact) : ms.foldl Fact.or .no = f ↔ Supplied ms f := by
  rw [foldl_or]
  exact summary_supplied ms f

theorem foldl_contents (cs : List Contents) (a : Contents) :
    (cs.foldl Contents.or a).caution = (cs.map (·.caution)).foldl Fact.or a.caution ∧
      (cs.foldl Contents.or a).position = (cs.map (·.position)).foldl Fact.or a.position ∧
      (cs.foldl Contents.or a).altitude = (cs.map (·.altitude)).foldl Fact.or a.altitude ∧
      (cs.foldl Contents.or a).direction = (cs.map (·.direction)).foldl Fact.or a.direction := by
  induction cs generalizing a with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons]
    exact ih (a.or c)

/-- Each aggregated item is the fold of that item over the addressed transmissions. -/
theorem aggregate_items (k : Keys) (es : List Event) :
    (aggregate k es).caution = ((addressed k es).map (·.caution)).foldl Fact.or .no ∧
      (aggregate k es).position = ((addressed k es).map (·.position)).foldl Fact.or .no ∧
      (aggregate k es).altitude = ((addressed k es).map (·.altitude)).foldl Fact.or .no ∧
      (aggregate k es).direction = ((addressed k es).map (·.direction)).foldl Fact.or .no :=
  foldl_contents (addressed k es) .none

theorem item_iff (app complete closed : Fact) (ms : List Fact) (j : Judgment) :
    Judged communication [app, ms.foldl Fact.or .no, complete, closed] j ↔
      ItemJudged app ms complete closed j := by
  constructor
  · intro h
    exact ⟨_, (supplied_iff ms _).mp rfl, h⟩
  · rintro ⟨s, hs, h⟩
    rw [(supplied_iff ms s).mpr hs]
    exact h

/-! ## The advisory on the aggregate -/

theorem yes_and (x : Fact) : Fact.yes.and x = x := by cases x <;> rfl

theorem word_le (f : Fact) : f.word ≤ 3 := by cases f <;> decide

/-- The record that `advisory` decodes from the host's words: its items are judged as the policy
states, with the caller's coverage and the closure. -/
theorem record_items (k : Keys) (es : List Event) (known complete : UInt64) (app : Fact)
    (j : Judgment) :
    let g := aggregate k es
    let m := advisoryOf 1 1 g.caution.word g.position.word g.altitude.word g.direction.word known
      complete (closedFact k es).word
    let ms := addressed k es
    (m.Caution app j ↔
        ItemJudged app (ms.map (·.caution)) (Fact.ofWord complete) (closedFact k es) j) ∧
      (m.Position app j ↔
        ItemJudged app (ms.map (·.position)) (Fact.ofWord complete) (closedFact k es) j) ∧
      (m.Altitude app j ↔ ItemJudged (app.and (Fact.ofWord known)) (ms.map (·.altitude))
        (Fact.ofWord complete) (closedFact k es) j) ∧
      (m.Direction app j ↔
        ItemJudged app (ms.map (·.direction)) (Fact.ofWord complete) (closedFact k es) j) := by
  obtain ⟨h1, h2, h3, h4⟩ := aggregate_items k es
  simp only [advisoryOf, Advisory.Caution, Advisory.Position, Advisory.Altitude,
    Advisory.Direction, Advisory.given, ofWord_word, show Fact.ofWord 1 = .yes from rfl, yes_and,
    h1, h2, h3, h4, item_iff]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- The host's four results: for valid trigger, knowledge, and coverage words, the trigger's
judgment `jt` is `Triggered` of the encounter, and each result is the code of `ItemJudged` of its
item over the addressed transmissions, the altitude under the controller's knowledge. -/
theorem host_spec (k : Keys) (es : List Event) {t f l a b c known complete : UInt64}
    (tok : Words.triggerOk t f l a b c = true) (hk : known ≤ 3) (hc : complete ≤ 3) :
    ∃ jt : Judgment, Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) jt ∧ ∀ j : Judgment,
      let r := host k es t f l a b c known complete
      let ms := addressed k es
      (r.1 = j.code ↔
          ItemJudged jt.fact (ms.map (·.caution)) (Fact.ofWord complete) (closedFact k es) j) ∧
        (r.2.1 = j.code ↔
          ItemJudged jt.fact (ms.map (·.position)) (Fact.ofWord complete) (closedFact k es) j) ∧
        (r.2.2.1 = j.code ↔ ItemJudged (jt.fact.and (Fact.ofWord known)) (ms.map (·.altitude))
          (Fact.ofWord complete) (closedFact k es) j) ∧
        (r.2.2.2 = j.code ↔ ItemJudged jt.fact (ms.map (·.direction)) (Fact.ofWord complete)
          (closedFact k es) j) := by
  let g := aggregate k es
  obtain ⟨jt, ht, h⟩ := advisory_after_trigger t f l a b c 1 1 g.caution.word g.position.word
    g.altitude.word g.direction.word known complete (closedFact k es).word tok
    ⟨by decide, by decide, word_le _, word_le _, word_le _, word_le _, hk, hc, word_le _⟩
  refine ⟨jt, ht, fun j => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := record_items k es known complete jt.fact j
  obtain ⟨e1, e2, e3, e4⟩ := h j
  exact ⟨e1.trans r1, e2.trans r2, e3.trans r3, e4.trans r4⟩

/-! ## What each judgment rests on -/

theorem judged_item_meaning (app complete closed : Fact) (ms : List Fact) :
    (ItemJudged app ms complete closed .met ↔ app = .yes ∧ Fact.yes ∈ ms) ∧
      (ItemJudged app ms complete closed .failed ↔
        app = .yes ∧ (∀ m ∈ ms, m = .no) ∧ complete = .yes ∧ closed = .yes) ∧
      (ItemJudged app ms complete closed .pending ↔
        app = .yes ∧ (∀ m ∈ ms, m = .no) ∧ closed = .no) ∧
      (ItemJudged app ms complete closed .notApplicable ↔ app = .no) := by
  obtain ⟨m1, m2, m3, m4⟩ := communication_meaning app (mem_facts4 app) (ms.foldl Fact.or .no)
    (mem_facts4 _) complete (mem_facts4 complete) closed (mem_facts4 closed)
  have sy : ms.foldl Fact.or .no = .yes ↔ Fact.yes ∈ ms := supplied_iff ms .yes
  have sn : ms.foldl Fact.or .no = .no ↔ ∀ m ∈ ms, m = .no := supplied_iff ms .no
  rw [← item_iff, ← item_iff, ← item_iff, ← item_iff, m1, m2, m3, m4, sy, sn]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The readings of a communication duty disagree: none of not applicable, met, pending, failed,
or the unknown of an incomplete closed record holds in every reading. -/
def Undetermined (r d c l : Fact) : Prop :=
  ¬(r = .no) ∧ ¬(r = .yes ∧ d = .yes) ∧ ¬(r = .yes ∧ d = .no ∧ l = .no) ∧
    ¬(r = .yes ∧ d = .no ∧ l = .yes ∧ c = .yes) ∧ ¬(r = .yes ∧ d = .no ∧ l = .yes ∧ c = .no)

instance (r d c l : Fact) : Decidable (Undetermined r d c l) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem communication_undetermined : ∀ r ∈ facts4, ∀ d ∈ facts4, ∀ c ∈ facts4, ∀ l ∈ facts4,
    (Judged communication [r, d, c, l] .unknown ↔
      (r = .yes ∧ d = .no ∧ l = .yes ∧ c = .no) ∨
        (Undetermined r d c l ∧ ¬(r = .conflict ∨ d = .conflict ∨ c = .conflict ∨ l = .conflict))) ∧
    (Judged communication [r, d, c, l] .inconsistent ↔
      Undetermined r d c l ∧ (r = .conflict ∨ d = .conflict ∨ c = .conflict ∨ l = .conflict)) := by
  decide +kernel

/-- An item is unknown when the trigger applies, the item is absent, and the closed record is
incomplete, or when the readings of the applicability, the supplied fact, the coverage, and the
closure disagree and none of them conflicts; inconsistent when they disagree and one conflicts. -/
theorem judged_item_undetermined (app complete closed : Fact) (ms : List Fact) :
    (ItemJudged app ms complete closed .unknown ↔ ∃ s, Supplied ms s ∧
      ((app = .yes ∧ s = .no ∧ closed = .yes ∧ complete = .no) ∨
        (Undetermined app s complete closed ∧
          ¬(app = .conflict ∨ s = .conflict ∨ complete = .conflict ∨ closed = .conflict)))) ∧
      (ItemJudged app ms complete closed .inconsistent ↔ ∃ s, Supplied ms s ∧
        Undetermined app s complete closed ∧
          (app = .conflict ∨ s = .conflict ∨ complete = .conflict ∨ closed = .conflict)) := by
  constructor <;> constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, ((communication_undetermined app (mem_facts4 _) s (mem_facts4 _) complete
      (mem_facts4 _) closed (mem_facts4 _)).1.mp h)⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, ((communication_undetermined app (mem_facts4 _) s (mem_facts4 _) complete
      (mem_facts4 _) closed (mem_facts4 _)).1.mpr h)⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, ((communication_undetermined app (mem_facts4 _) s (mem_facts4 _) complete
      (mem_facts4 _) closed (mem_facts4 _)).2.mp h)⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, ((communication_undetermined app (mem_facts4 _) s (mem_facts4 _) complete
      (mem_facts4 _) closed (mem_facts4 _)).2.mpr h)⟩

theorem closedFact_yes (k : Keys) (es : List Event) : closedFact k es = .yes ↔ Closed k es := by
  unfold closedFact Fact.ofBool
  by_cases h : Closed k es <;> simp [h]

theorem closedFact_no (k : Keys) (es : List Event) : closedFact k es = .no ↔ ¬Closed k es := by
  unfold closedFact Fact.ofBool
  by_cases h : Closed k es <;> simp [h]

theorem mem_addressed {k : Keys} {es : List Event} {c : Contents} :
    c ∈ addressed k es ↔ Event.transmission k c ∈ beforeClosure k es := by
  simp only [addressed, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hf⟩
    cases e with
    | transmission k' c' =>
      by_cases hk : k' = k
      · subst hk
        simp only [↓reduceIte, Option.some.injEq] at hf
        rw [← hf]
        exact he
      · simp [hk] at hf
    | closure _ => simp at hf
  · intro h
    exact ⟨_, h, by simp⟩

/-- The events before the first closure marker of `k`, stated without `takeWhile`: an event is
before it exactly when it is no such marker and no such marker precedes it. -/
theorem mem_beforeClosure {k : Keys} {x : Event} :
    ∀ {es : List Event}, x ∈ beforeClosure k es ↔
      x ≠ .closure k ∧ ∃ pre post, es = pre ++ x :: post ∧ Event.closure k ∉ pre
  | [] => by simp [beforeClosure]
  | e :: es => by
    by_cases he : e = .closure k
    · subst he
      simp only [beforeClosure, List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, List.not_mem_nil, false_iff, not_and, not_exists]
      intro hx pre post eq npre
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        exact hx eq.1.symm
      | cons p pre =>
        simp only [List.cons_append, List.cons.injEq] at eq
        exact npre (by rw [← eq.1]; exact List.mem_cons_self)
    · have ne : (e != Event.closure k) = true := by simpa using he
      have ih := @mem_beforeClosure k x es
      simp only [beforeClosure] at ih
      simp only [beforeClosure, List.takeWhile_cons, ne, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hx, pre, post, rfl, npre⟩)
        · exact ⟨he, [], es, rfl, by simp⟩
        · exact ⟨hx, e :: pre, post, rfl, by simp [npre, Ne.symm he]⟩
      · rintro ⟨hx, pre, post, eq, npre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at eq
          exact .inl eq.1.symm
        | cons p pre =>
          simp only [List.cons_append, List.cons.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          exact .inr ⟨hx, pre, post, rfl, fun h => npre (List.mem_cons_of_mem _ h)⟩

/-- The addressed transmissions, stated without the cut: a transmission with exactly the keys
`k` that no closure marker of `k` precedes. -/
theorem mem_addressed_split {k : Keys} {es : List Event} {c : Contents} :
    c ∈ addressed k es ↔ ∃ pre post, es = pre ++ .transmission k c :: post ∧
      Event.closure k ∉ pre := by
  rw [mem_addressed, mem_beforeClosure]
  exact ⟨fun h => h.2, fun h => ⟨by simp, h⟩⟩

/-- An item's judgment over the history: met when the trigger applies and a transmission with
the keys before the first matching closure marker supplied it; failed when the trigger applies,
every such transmission excluded it (or there is none), the record is complete, and a matching
marker is in the history; pending under the same evidence without a matching marker; and not
applicable when the trigger does not apply. -/
theorem item_meaning (k : Keys) (es : List Event) (app complete : Fact) (item : Contents → Fact) :
    let ms := (addressed k es).map item
    (ItemJudged app ms complete (closedFact k es) .met ↔
        app = .yes ∧ ∃ c, Event.transmission k c ∈ beforeClosure k es ∧ item c = .yes) ∧
      (ItemJudged app ms complete (closedFact k es) .failed ↔
        app = .yes ∧ (∀ c, Event.transmission k c ∈ beforeClosure k es → item c = .no) ∧
          complete = .yes ∧ Closed k es) ∧
      (ItemJudged app ms complete (closedFact k es) .pending ↔
        app = .yes ∧ (∀ c, Event.transmission k c ∈ beforeClosure k es → item c = .no) ∧
          ¬Closed k es) ∧
      (ItemJudged app ms complete (closedFact k es) .notApplicable ↔ app = .no) := by
  obtain ⟨m1, m2, m3, m4⟩ := judged_item_meaning app complete (closedFact k es)
    ((addressed k es).map item)
  have hy : Fact.yes ∈ (addressed k es).map item ↔
      ∃ c, Event.transmission k c ∈ beforeClosure k es ∧ item c = .yes := by
    simp only [List.mem_map, mem_addressed]
  have hn : (∀ m ∈ (addressed k es).map item, m = .no) ↔
      ∀ c, Event.transmission k c ∈ beforeClosure k es → item c = .no := by
    simp only [List.mem_map, mem_addressed, forall_exists_index, and_imp]
    exact ⟨fun h c hc => h _ c hc rfl, fun h m c hc e => e ▸ h c hc⟩
  dsimp only
  rw [m1, m2, m3, m4, hy, hn, closedFact_yes, closedFact_no]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ## Events after the closure marker -/

theorem beforeClosure_append {k : Keys} {es : List Event} (h : Closed k es) (rest : List Event) :
    beforeClosure k (es ++ rest) = beforeClosure k es := by
  induction es with
  | nil => exact absurd h (by simp [Closed])
  | cons e es ih =>
    by_cases he : e = .closure k
    · subst he
      simp [beforeClosure]
    · have h' : Closed k es := by
        simp only [Closed, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm he
        · exact h
      have ne : (e != Event.closure k) = true := by simpa using he
      simp only [beforeClosure, List.cons_append, List.takeWhile_cons, ne, ↓reduceIte] at ih ⊢
      rw [ih h']

/-- After the first matching closure marker, no event changes the aggregate, the closure, or the
host's results. -/
theorem after_closure {k : Keys} {es : List Event} (h : Closed k es) (rest : List Event) :
    aggregate k (es ++ rest) = aggregate k es ∧ closedFact k (es ++ rest) = closedFact k es ∧
      ∀ t f l a b c known complete,
        host k (es ++ rest) t f l a b c known complete = host k es t f l a b c known complete := by
  have ha : aggregate k (es ++ rest) = aggregate k es := by
    simp only [aggregate, addressed, beforeClosure_append h rest]
  have hc : closedFact k (es ++ rest) = closedFact k es := by
    have h2 : Closed k (es ++ rest) := List.mem_append_left rest h
    simp only [closedFact, h, h2, decide_true]
  exact ⟨ha, hc, fun _ _ _ _ _ _ _ _ => by simp only [host, ha, hc]⟩

/-! ## The required items delivered -/

/-- An item is supplied in the aggregate exactly when a transmission with the keys before the
first matching closure marker supplied it. -/
theorem supplied_yes (k : Keys) (es : List Event) (item : Contents → Fact) :
    ((addressed k es).map item).foldl Fact.or .no = .yes ↔
      ∃ c, Event.transmission k c ∈ beforeClosure k es ∧ item c = .yes := by
  rw [supplied_iff]
  simp only [Supplied, List.mem_map, mem_addressed]

/-- The required items are met exactly when the trigger applies and each required item, the
altitude only when the controller knew it, was supplied by a transmission with the keys before
the first matching closure marker. -/
theorem required_delivered (k : Keys) (es : List Event) {t f l a b c known complete : UInt64}
    (tok : Words.triggerOk t f l a b c = true) (hk : known ≤ 3) (hc : complete ≤ 3) :
    ∃ jt : Judgment, Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) jt ∧
      let r := host k es t f l a b c known complete
      let delivered := fun (item : Contents → Fact) =>
        ∃ x, Event.transmission k x ∈ beforeClosure k es ∧ item x = .yes
      ((r.1 = 1 ∧ r.2.1 = 1 ∧ r.2.2.2 = 1 ∧ (Fact.ofWord known = .yes → r.2.2.1 = 1)) ↔
        jt = .met ∧ delivered (·.caution) ∧ delivered (·.position) ∧ delivered (·.direction) ∧
          (Fact.ofWord known = .yes → delivered (·.altitude))) := by
  obtain ⟨jt, ht, h⟩ := host_spec k es tok hk hc
  refine ⟨jt, ht, ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h .met
  have mc := (item_meaning k es jt.fact (Fact.ofWord complete) (·.caution)).1
  have mp := (item_meaning k es jt.fact (Fact.ofWord complete) (·.position)).1
  have md := (item_meaning k es jt.fact (Fact.ofWord complete) (·.direction)).1
  have ma := (item_meaning k es (jt.fact.and (Fact.ofWord known)) (Fact.ofWord complete)
    (·.altitude)).1
  have one : (1 : UInt64) = Judgment.met.code := rfl
  have fact_met : jt.fact = .yes ↔ jt = .met := by cases jt <;> simp [Judgment.fact]
  have and_yes : ∀ x : Fact, jt.fact.and x = .yes ↔ jt.fact = .yes ∧ x = .yes := by
    intro x
    cases jt <;> cases x <;> decide
  dsimp only at e1 e2 e3 e4 ⊢
  rw [one, e1, e2, e3, e4, mc, mp, md, ma, and_yes, fact_met]
  constructor
  · rintro ⟨⟨hm, dc⟩, ⟨-, dp⟩, ⟨-, dd⟩, alt⟩
    exact ⟨hm, dc, dp, dd, fun hy => (alt hy).2⟩
  · rintro ⟨hm, dc, dp, dd, alt⟩
    exact ⟨⟨hm, dc⟩, ⟨hm, dp⟩, ⟨hm, dd⟩, fun hy => ⟨⟨hm, hy⟩, alt hy⟩⟩

/-! ## The real calls -/

open Wasm LeanExe.Pipeline Demos.ATC.ArrivalDuty.Words in
/-- The host's call sequence on the compiled module: for valid trigger, knowledge, and coverage
words, the call of `trigger` (entry 14) replies the code of the trigger's judgment `jt`, and the
call of `advisory` (entry 17) on that reply, the identity words 1, the aggregated items, the
knowledge and coverage words, and the closure word answers the four items as `ItemJudged` over
the addressed transmissions. -/
def MessageCalls (mod : Wasm.Module) : Prop :=
  ∀ (env : HostEnv Unit) (store : Store Unit) (k : Keys) (es : List Event)
    (t f l a b c known complete : UInt64),
    triggerOk t f l a b c = true → known ≤ 3 → complete ≤ 3 →
    ∃ jt : Judgment, Triggered (wakeOf f) (wakeOf l) (triggerOf t a b c) jt ∧
      Returned mod env store 14 [t, f, l, a, b, c] (One.words jt.code) ∧
      Answers mod env store 17
        [jt.code, 1, 1, (aggregate k es).caution.word, (aggregate k es).position.word,
          (aggregate k es).altitude.word, (aggregate k es).direction.word, known, complete,
          (closedFact k es).word]
        Four.words fun out => ∀ j : Judgment,
          let ms := addressed k es
          (out.1 = j.code ↔
              ItemJudged jt.fact (ms.map (·.caution)) (Fact.ofWord complete) (closedFact k es) j) ∧
            (out.2.1 = j.code ↔
              ItemJudged jt.fact (ms.map (·.position)) (Fact.ofWord complete) (closedFact k es) j) ∧
            (out.2.2.1 = j.code ↔ ItemJudged (jt.fact.and (Fact.ofWord known))
              (ms.map (·.altitude)) (Fact.ofWord complete) (closedFact k es) j) ∧
            (out.2.2.2 = j.code ↔
              ItemJudged jt.fact (ms.map (·.direction)) (Fact.ofWord complete) (closedFact k es) j)

open Demos.ATC.ArrivalDuty.Words in
theorem message_calls : MessageCalls compiled.module := by
  intro env store k es t f l a b c known complete tok hk hc
  obtain ⟨jt, ht, ret, ans⟩ := trigger_advisory env store t f l a b c 1 1
    (aggregate k es).caution.word (aggregate k es).position.word (aggregate k es).altitude.word
    (aggregate k es).direction.word known complete (closedFact k es).word tok
    ⟨by decide, by decide, word_le _, word_le _, word_le _, word_le _, hk, hc, word_le _⟩
  refine ⟨jt, ht, ret, ans.mono fun _ _ ⟨hs, out, hv, hp⟩ => ⟨hs, out, hv, fun j => ?_⟩⟩
  obtain ⟨r1, r2, r3, r4⟩ := record_items k es known complete jt.fact j
  obtain ⟨e1, e2, e3, e4⟩ := hp j
  exact ⟨e1.trans r1, e2.trans r2, e3.trans r3, e4.trans r4⟩

/-- `host` is `advisory` on the reply of `trigger`, the Lean functions whose values the compiled
module returns by `Demos.ATC.ArrivalDuty.Words.trigger_call` and
`Demos.ATC.ArrivalDuty.Words.advisory_call`; `message_calls` states the two calls. -/
theorem host_words (k : Keys) (es : List Event) (t f l a b c known complete : UInt64) :
    host k es t f l a b c known complete =
      Words.advisory (Words.trigger t f l a b c) 1 1 (aggregate k es).caution.word
        (aggregate k es).position.word (aggregate k es).altitude.word
        (aggregate k es).direction.word known complete (closedFact k es).word := rfl

#print axioms supplied_iff
#print axioms host_spec
#print axioms judged_item_meaning
#print axioms item_meaning
#print axioms judged_item_undetermined
#print axioms mem_addressed_split
#print axioms after_closure
#print axioms supplied_yes
#print axioms required_delivered
#print axioms message_calls

end Demos.ATC.ArrivalMessages
