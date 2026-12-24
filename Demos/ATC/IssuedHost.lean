module

public import Demos.ATC.IssuedWords
public import Demos.ATC.IssuedUncertain
public import Demos.ATC.SharedHost

@[expose] public section

/-! The host of the issued-movement words.  It keeps one slot per visit: the six binding words
and the state word.  It addresses a slot by all six binding words, passes the slot's state
word to `observe`, and saves the returned word only for code 0.  A visit without a slot has
state word 0.  The strip test folds `strip` over every slot from the accumulator 0.

The host follows these rules.

* Storage: the slot table starts empty and the shared export's storage starts as
  `Demos.ATC.Shared.Storage.empty`.  Only this host's saves change either.  The host also
  keeps, for each visit, the log of the observations that it passed.  Every shared
  invocation is bound to one fixed setup (`Demos.ATC.Shared.Invocation.Bound`).  The host
  serializes its calls, and the calls of one request, its strip test, its call of the shared
  export, and its save, run with no other call between them, as do the call, save, and log
  entry of one observation.
* Binding: a new movement gets a fresh key, bound once to the airport, strip, point, aircraft,
  and issuer words of its movement.  Every later observation of that movement carries the same
  six words.  A key never names another movement.  Airport and strip words number the physical
  strips as the shared export's fields do.
* Order: the host passes the observations of each visit in the order in which they occurred.
  An observation counts as passed when its call returns code 0.  Before it runs the strip test
  for a decision, it passes every observation that occurred before the decision, and none that
  occurred after it.  An issue transmitted after a decision follows that decision, also after
  a refusal.  An issue transmitted before a decision precedes it and holds the strip for that
  decision.
* Requests: a request is a new grant when its tag is 8 with a condition of at most 1, a
  proposed crossing, or 10, a reserved departure.  For every request the host calls the
  shared export with its stored words.  For a new grant it also runs the strip test over
  every slot, with the airport and strip words of the physical strip that the grant names:
  those of the crossing for tag 8 and those of the departure for tag 10
  (`Demos.ATC.Shared.Invocation.strip`).  For any other request it runs no strip test and
  uses the verdict 0, so the test never blocks a release or a completion report.  The shared
  export's code 0 or 1 reads as `ok`, a code from 2 to 14 as `refused` with the decision whose
  `Demos.ATC.Stream.code` it is, and 15 as `conflict` (`Demos.ATC.Shared.answerCode`).  The
  reply is `guarded` of that answer and a verdict of 0 or 1.  The host saves the shared
  export's results unless the request is a new grant with verdict 1, which leaves the shared
  words as they were (`shared_saves`).
* Deduplication: each observation has an identity at its source, and the host passes it once.
  An immediate repeat of the last observation of a visit changes nothing (`observe_twice`),
  so a retry before any other observation of that visit is harmless.  A later repeat is a new
  event: a repeated issue opens a resolved duty again, and a repeated report can complete a
  sequence that a later issue began, so the host drops repeats by identity.
* Errors: code 1 means a tag outside the order of `Fact`.  The host saves nothing, passes no
  later observation of that visit, and decides no new grant on that visit's strip until it
  passes the same observation with its tag of at most 10.  Code 2 from `observe` or
  `unresolved`, or a strip test of 2, means an invalid stored state word.  The host then
  decides no new grant on any strip.  It rebuilds the whole slot table from the logs, passing
  each visit's logged observations to `observe` from word 0, without adding to the logs.
  Then it passes the observation that met the invalid word, if any, and every later one, in
  order.  A strip test of 2 ends its request with no reply and no save, and the host runs that
  request again, from the strip test, after the rebuild.  Shared code 16 means invalid shared
  storage and holds every request until the host restores the shared words.  Other requests
  proceed during a hold on grants, since they do not read the slot table.  A hold lasts until
  the corrected observation or the rebuild arrives. -/

namespace Demos.ATC.Issued

/-- The identity words of a visit. -/
structure Binding where
  key : UInt64
  airport : UInt64
  strip : UInt64
  point : UInt64
  aircraft : UInt64
  issuer : UInt64
  deriving DecidableEq, Repr

def runwayOf (airport strip : UInt64) : Runway := ⟨⟨airport.toNat⟩, ⟨strip.toNat⟩⟩

def Binding.visit (b : Binding) : Visit UInt64 :=
  ⟨b.key, ⟨⟨runwayOf b.airport b.strip, ⟨b.point.toNat⟩⟩, ⟨b.aircraft.toNat⟩, ⟨b.issuer.toNat⟩⟩⟩

theorem runwayOf_inj {a r a' r' : UInt64} : runwayOf a r = runwayOf a' r' ↔ a = a' ∧ r = r' := by
  simp [runwayOf, UInt64.toNat_inj]

theorem Binding.visit_inj {b c : Binding} : b.visit = c.visit ↔ b = c := by
  constructor
  · intro h
    obtain ⟨k, a, r, p, x, i⟩ := b
    obtain ⟨k', a', r', p', x', i'⟩ := c
    simp only [visit, runwayOf, Visit.mk.injEq, Crossing.mk.injEq, Point.mk.injEq,
      Runway.mk.injEq, Id.mk.injEq, UInt64.toNat_inj] at h
    obtain ⟨rfl, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := h
    rfl
  · rintro rfl
    rfl

theorem Binding.runway_visit (b : Binding) : b.visit.runway = runwayOf b.airport b.strip := rfl

structure Slot where
  binding : Binding
  state : UInt64
  deriving DecidableEq, Repr

abbrev Slots := List Slot

/-- The state word of the visit, 0 without a slot. -/
def Slots.state (t : Slots) (b : Binding) : UInt64 :=
  match t.find? fun s => decide (s.binding = b) with
  | some s => s.state
  | none => 0

def Slots.save (t : Slots) (b : Binding) (x : UInt64) : Slots :=
  if t.any fun s => decide (s.binding = b) then
    t.map fun s => if s.binding = b then ⟨b, x⟩ else s
  else ⟨b, x⟩ :: t

/-- The host saves the result of `observe` only for code 0. -/
def Slots.apply (t : Slots) (b : Binding) (out : UInt64 × UInt64) : Slots :=
  if out.2 = 0 then t.save b out.1 else t

/-- The strip test: `strip` over every slot, from the accumulator 0. -/
def Slots.fold (t : Slots) (airport runway : UInt64) : UInt64 :=
  t.foldl (fun acc s => strip acc airport runway s.binding.airport s.binding.strip s.state) 0

def Slot.source (s : Slot) : Visit UInt64 × Flags := (s.binding.visit, unpack s.state)

/-- The host's words are the slot table of the history `h`, with valid state words. -/
structure Slots.Represents (t : Slots) (h : List (Event UInt64)) : Prop where
  table : t.map Slot.source = run h
  words : ∀ s ∈ t, valid s.state = true

/-- The event of an addressed observation with a tag of at most 10. -/
def eventOf (b : Binding) (tag : UInt64) : List (Event UInt64) :=
  if tag ≤ 10 then [⟨b.visit, factOf tag⟩] else []

theorem represents_nil : Slots.Represents [] [] := ⟨rfl, by simp⟩

theorem code_cases {x : UInt64} (h : x ≤ 2) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have n := UInt64.le_iff_toNat_le.mp h
  simp only [UInt64.reduceToNat] at n
  have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 := by omega
  rcases this with e | e | e
  · exact .inl (UInt64.toNat_inj.mp e)
  · exact .inr (.inl (UInt64.toNat_inj.mp e))
  · exact .inr (.inr (UInt64.toNat_inj.mp e))

theorem find_source (t : Slots) (b : Binding) :
    (t.map Slot.source).find? (fun p => decide (p.1 = b.visit)) =
      (t.find? fun s => decide (s.binding = b)).map Slot.source := by
  have same : ((fun p : Visit UInt64 × Flags => decide (p.1 = b.visit)) ∘ Slot.source) =
      fun s => decide (s.binding = b) := by
    funext s
    simp [Slot.source, Binding.visit_inj]
  rw [List.find?_map, same]

theorem Slots.Represents.get {t : Slots} {h : List (Event UInt64)} (rep : Slots.Represents t h)
    (b : Binding) : Slots.state t b = pack ((run h).get b.visit) := by
  have find := find_source t b
  rw [rep.table] at find
  unfold Slots.state Table.get
  rw [find]
  cases found : t.find? fun s => decide (s.binding = b) with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Slot.source]
    exact (pack_unpack (valid_le (rep.words s (List.mem_of_find?_eq_some found)))).symm

theorem Slots.Represents.state_eq {t : Slots} {h : List (Event UInt64)}
    (rep : Slots.Represents t h) (b : Binding) : Slots.state t b = pack (replay b.visit h) := by
  rw [rep.get, run_get]

theorem save_source (t : Slots) (b : Binding) (x : UInt64) (f : Fact)
    (cons : ∀ p ∈ t.map Slot.source, Table.get (t.map Slot.source) p.1 = p.2)
    (word : unpack x = next (Table.get (t.map Slot.source) b.visit) f) :
    (Slots.save t b x).map Slot.source = Table.record (t.map Slot.source) ⟨b.visit, f⟩ := by
  unfold Slots.save Table.record
  have any : ((t.map Slot.source).any fun p => decide (p.1 = b.visit)) =
      t.any fun s => decide (s.binding = b) := by
    simp [List.any_map, Function.comp_def, Slot.source, Binding.visit_inj]
  rw [any]
  split
  · rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro s mem
    by_cases same : s.binding = b
    · have stored := cons (Slot.source s) (List.mem_map_of_mem mem)
      simp only [Slot.source] at stored
      rw [same] at stored
      simp [Slot.source, same, word, stored]
    · have other : s.binding.visit ≠ b.visit := fun eq => same (Binding.visit_inj.mp eq)
      simp [Slot.source, same, other]
  · next unseen =>
    simp only [List.map_cons, Slot.source, word]
    have none : Table.get (t.map Slot.source) b.visit = {} := by
      have absent : (t.map Slot.source).find? (fun p => decide (p.1 = b.visit)) = none := by
        rw [find_source]
        simp only [Option.map_eq_none_iff, List.find?_eq_none]
        intro s mem eq
        exact unseen (List.any_eq_true.mpr ⟨s, mem, eq⟩)
      simp [Table.get, absent]
    rw [none]

/-- An observation with a tag of at most 10 adds its event; any other leaves the words. -/
theorem Slots.Represents.step {t : Slots} {h : List (Event UInt64)} (rep : Slots.Represents t h)
    (b : Binding) (tag : UInt64) :
    observe (Slots.state t b) tag =
        (pack (replay b.visit (h ++ eventOf b tag)), if tag ≤ 10 then 0 else 1) ∧
      Slots.Represents (Slots.apply t b (observe (Slots.state t b) tag)) (h ++ eventOf b tag) := by
  have word := rep.state_eq b
  by_cases low : tag ≤ 10
  · have out := observe_replay b.visit h low
    rw [← word] at out
    simp only [eventOf, low, ↓reduceIte]
    refine ⟨out, ?_, ?_⟩
    · rw [Slots.apply, out]
      simp only [↓reduceIte]
      rw [save_source t b _ (factOf tag) ?_ ?_, rep.table]
      · simp [run, List.foldl_append]
      · rw [rep.table]
        exact run_consistent h
      · rw [(unpack_pack _).1, replay_concat, rep.table, run_get]
        simp
    · intro s mem
      rw [Slots.apply, out] at mem
      simp only [↓reduceIte, Slots.save] at mem
      split at mem
      · obtain ⟨s', mem', rfl⟩ := List.mem_map.mp mem
        split
        · rw [valid_pack]
          exact replay_reachable _ _
        · exact rep.words s' mem'
      · rcases List.mem_cons.mp mem with rfl | mem
        · rw [valid_pack]
          exact replay_reachable _ _
        · exact rep.words s mem
  · have ok : valid (Slots.state t b) = true := by
      rw [word, valid_pack]
      exact replay_reachable _ _
    have out : observe (Slots.state t b) tag = (Slots.state t b, 1) := by
      simp [observe, ok, low]
    simp only [eventOf, low, ↓reduceIte, List.append_nil]
    refine ⟨by rw [out, word], ?_⟩
    rw [out]
    simpa [Slots.apply] using rep

theorem fold_le (airport runway k acc : UInt64) (t : Slots) :
    t.foldl (fun acc s => strip acc airport runway s.binding.airport s.binding.strip s.state)
        acc ≤ k ↔
      acc ≤ k ∧ ∀ s ∈ t, slotCode airport runway s.binding.airport s.binding.strip s.state ≤ k := by
  induction t generalizing acc with
  | nil => simp
  | cons s rest ih =>
    rw [List.foldl_cons, ih, strip_le_iff]
    simp [and_assoc]

theorem le_zero_iff {x : UInt64} : x ≤ 0 ↔ x = 0 := by
  simp [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]

/-- The strip test of arbitrary words: 2 when some slot has an invalid state word, else 1
when some slot on the runway holds an unresolved visit, else 0.  The order of the slots does
not matter. -/
theorem fold_eq (t : Slots) (airport runway : UInt64) :
    Slots.fold t airport runway =
      if ∃ s ∈ t, valid s.state = false then 2
      else if ∃ s ∈ t, s.binding.airport = airport ∧ s.binding.strip = runway ∧
        (unpack s.state).unresolved = true then 1
      else 0 := by
  have le2 : Slots.fold t airport runway ≤ 2 :=
    (fold_le airport runway 2 0 t).mpr ⟨by decide, fun s _ => slotCode_le _ _ _ _ _⟩
  have le1 : Slots.fold t airport runway ≤ 1 ↔ ∀ s ∈ t, valid s.state = true := by
    rw [Slots.fold, fold_le]
    simp only [show (0 : UInt64) ≤ 1 by decide, true_and]
    apply forall₂_congr
    intro s _
    have spec := slotCode_spec airport runway s.binding.airport s.binding.strip s.state
    rcases code_cases (slotCode_le airport runway s.binding.airport s.binding.strip s.state)
      with e | e | e
    · rw [e]
      simp only [show (0 : UInt64) ≤ 1 by decide, true_iff]
      exact (spec.2.2.mp e).1
    · rw [e]
      simp only [UInt64.le_refl, true_iff]
      exact (spec.2.1.mp e).1
    · rw [e]
      simp only [show ¬ (2 : UInt64) ≤ 1 by decide, false_iff, Bool.not_eq_true]
      exact spec.1.mp e
  have le0 : Slots.fold t airport runway ≤ 0 ↔ ∀ s ∈ t, valid s.state = true ∧
      ¬ (s.binding.airport = airport ∧ s.binding.strip = runway ∧
        (unpack s.state).unresolved = true) := by
    rw [Slots.fold, fold_le]
    simp only [UInt64.le_refl, true_and, le_zero_iff]
    apply forall₂_congr
    intro s _
    exact (slotCode_spec airport runway s.binding.airport s.binding.strip s.state).2.2
  by_cases bad : ∃ s ∈ t, valid s.state = false
  · simp only [bad, ↓reduceIte]
    have not1 : ¬ Slots.fold t airport runway ≤ 1 := by
      rw [le1]
      obtain ⟨s, mem, f⟩ := bad
      exact fun all => absurd (all s mem) (by simp [f])
    rcases code_cases le2 with e | e | e
    · rw [e] at not1
      exact absurd (by decide) not1
    · rw [e] at not1
      exact absurd (by decide) not1
    · exact e
  · simp only [bad, ↓reduceIte]
    have good : ∀ s ∈ t, valid s.state = true := by
      intro s mem
      cases f : valid s.state
      · exact absurd ⟨s, mem, f⟩ bad
      · rfl
    by_cases held : ∃ s ∈ t, s.binding.airport = airport ∧ s.binding.strip = runway ∧
        (unpack s.state).unresolved = true
    · simp only [held, ↓reduceIte]
      have one := le1.mpr good
      have not0 : ¬ Slots.fold t airport runway ≤ 0 := by
        rw [le0]
        obtain ⟨s, mem, f⟩ := held
        exact fun all => (all s mem).2 f
      rcases code_cases le2 with e | e | e
      · rw [e] at not0
        exact absurd (by decide) not0
      · exact e
      · rw [e] at one
        exact absurd one (by decide)
    · simp only [held, ↓reduceIte]
      apply le_zero_iff.mp
      rw [le0]
      intro s mem
      exact ⟨good s mem, fun f => held ⟨s, mem, f⟩⟩

/-- The strip test of the represented words is 1 exactly when some visit on the runway has an
open duty, and 0 otherwise. -/
theorem Slots.Represents.verdict {t : Slots} {h : List (Event UInt64)}
    (rep : Slots.Represents t h) (airport runway : UInt64) :
    Slots.fold t airport runway = if Occupied h (runwayOf airport runway) then 1 else 0 := by
  have one : Slots.fold t airport runway ≤ 1 := by
    apply (fold_le airport runway 1 0 t).mpr
    refine ⟨by decide, fun s mem => ?_⟩
    have two := (slotCode_spec airport runway s.binding.airport s.binding.strip s.state).1
    rcases code_cases (slotCode_le airport runway s.binding.airport s.binding.strip s.state)
      with e | e | e
    · rw [e]
      decide
    · rw [e]
      decide
    · exact absurd (rep.words s mem) (by simp [two.mp e])
  have zero : Slots.fold t airport runway = 0 ↔ ¬ Occupied h (runwayOf airport runway) := by
    rw [← free_run_iff, ← rep.table, Table.free, List.all_map, List.all_eq_true]
    have z : Slots.fold t airport runway = 0 ↔ Slots.fold t airport runway ≤ 0 := by
      simp [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
    rw [z, Slots.fold, fold_le]
    simp only [UInt64.le_refl, true_and]
    apply forall₂_congr
    intro s mem
    have spec := (slotCode_spec airport runway s.binding.airport s.binding.strip s.state).2.2
    have lez : slotCode airport runway s.binding.airport s.binding.strip s.state ≤ 0 ↔
        slotCode airport runway s.binding.airport s.binding.strip s.state = 0 := by
      simp [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
    rw [lez, spec]
    simp only [rep.words s mem, true_and, Function.comp_apply, Slot.source, Binding.runway_visit,
      runwayOf_inj, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases ha : s.binding.airport = airport <;> by_cases hr : s.binding.strip = runway <;>
      simp [ha, hr]
  by_cases o : Occupied h (runwayOf airport runway)
  · simp only [o, ↓reduceIte]
    have ne : Slots.fold t airport runway ≠ 0 := fun eq => zero.mp eq o
    rcases code_cases (UInt64.le_trans one (by decide)) with e | e | e
    · exact absurd e ne
    · exact e
    · rw [e] at one
      exact absurd one (by decide)
  · simp only [o, ↓reduceIte]
    exact zero.mpr o

/-! The host's tables of observation lists. -/

/-- The words after a list of addressed observations from the empty table. -/
def Slots.ofWords (obs : List (Binding × UInt64)) : Slots :=
  obs.foldl (fun t o => t.apply o.1 (observe (t.state o.1) o.2)) []

/-- The event history of a list of addressed observations. -/
def historyOf (obs : List (Binding × UInt64)) : List (Event UInt64) :=
  obs.flatMap fun o => eventOf o.1 o.2

theorem ofWords_represents (obs : List (Binding × UInt64)) :
    Slots.Represents (Slots.ofWords obs) (historyOf obs) := by
  induction obs using concat_induction with
  | nil => exact represents_nil
  | concat obs o ih =>
    rw [Slots.ofWords, List.foldl_append, ← Slots.ofWords, historyOf, List.flatMap_append,
      ← historyOf]
    simpa using (ih.step o.1 o.2).2

/-! Agreement with the guard of the joint stream. -/

/-- The strip test of words that represent the joint stream's evidence answers the guard of
`Demos.ATC.Issued.answer` for a grant on the runway of those words. -/
theorem fold_blocked {ι : Type} [DecidableEq ι] (c : Authority.Setup ι)
    (xs : List (Input ι UInt64)) {t : Slots} (rep : Slots.Represents t (events xs))
    {q : Authority.Request ι} {airport runway : UInt64} {u : Authority.Owner ι}
    (grant : q.change c = .grant (runwayOf airport runway) u) :
    Slots.fold t airport runway = 0 ↔ blocked c (execute c xs).table q = false := by
  rw [rep.verdict, execute_table, ← Bool.not_eq_true, blocked_iff, grant]
  by_cases o : Occupied (events xs) (runwayOf airport runway)
  · simp [o, Blocks]
  · simp [o, Blocks]

theorem answer_fold {ι : Type} [DecidableEq ι] (c : Authority.Setup ι)
    (xs : List (Input ι UInt64)) {t : Slots} (rep : Slots.Represents t (events xs))
    {q : Authority.Request ι} {airport runway : UInt64} {u : Authority.Owner ι}
    (grant : q.change c = .grant (runwayOf airport runway) u) :
    answer c (execute c xs) q = .ok ↔
      Authority.answer c (execute c xs).book q = .ok ∧ Slots.fold t airport runway = 0 := by
  rw [answer_ok_iff, fold_blocked c xs rep grant]

/-- The host's reply: the authority's refusal or conflict first, then `outstanding` for a
verdict other than 0. -/
def guarded (authority : Authority.Reply) (verdict : UInt64) : Reply :=
  match authority with
  | .refused d => .refused d
  | .conflict => .conflict
  | .ok => if verdict = 0 then .ok else .outstanding

/-- For a grant, the reply from the authority's answer and the strip test of represented words
is the joint answer. -/
theorem guarded_grant {ι : Type} [DecidableEq ι] (c : Authority.Setup ι)
    (xs : List (Input ι UInt64)) {t : Slots} (rep : Slots.Represents t (events xs))
    {q : Authority.Request ι} {airport runway : UInt64} {u : Authority.Owner ι}
    (grant : q.change c = .grant (runwayOf airport runway) u) :
    guarded (Authority.answer c (execute c xs).book q) (Slots.fold t airport runway) =
      answer c (execute c xs) q := by
  have same := fold_blocked c xs rep grant
  unfold guarded answer
  cases Authority.answer c (execute c xs).book q with
  | refused d => rfl
  | conflict => rfl
  | ok =>
    by_cases zero : Slots.fold t airport runway = 0
    · simp [zero, same.mp zero]
    · have held : blocked c (execute c xs).table q = true := by
        simpa using mt same.mpr zero
      simp [zero, held]

/-- For any other request, the reply with verdict 0 is the joint answer. -/
theorem guarded_nongrant {ι : Type} [DecidableEq ι] (c : Authority.Setup ι)
    (xs : List (Input ι UInt64)) {q : Authority.Request ι}
    (none : ∀ r u, q.change c ≠ .grant r u) :
    guarded (Authority.answer c (execute c xs).book q) 0 = answer c (execute c xs) q := by
  have free : blocked c (execute c xs).table q = false := by
    unfold blocked
    cases eq : q.change c with
    | grant r u => exact absurd eq (none r u)
    | _ => rfl
  unfold guarded answer
  cases Authority.answer c (execute c xs).book q <;> simp [free]

/-- A grant reaches the authority's history exactly when its strip test is 0. -/
theorem forwarded_fold {ι : Type} [DecidableEq ι] (c : Authority.Setup ι)
    (xs : List (Input ι UInt64)) {t : Slots} (rep : Slots.Represents t (events xs))
    {q : Authority.Request ι} {airport runway : UInt64} {u : Authority.Owner ι}
    (grant : q.change c = .grant (runwayOf airport runway) u) :
    forwarded c (xs ++ [.request q]) =
      if Slots.fold t airport runway = 0 then forwarded c xs ++ [q] else forwarded c xs := by
  rw [forwarded_concat]
  simp only [grant, rep.verdict]
  by_cases o : Occupied (events xs) (runwayOf airport runway)
  · simp [o, Blocks]
  · simp [o, Blocks]

/-- Every other request reaches the authority's history. -/
theorem forwarded_nongrant {ι : Type} [DecidableEq ι] (c : Authority.Setup ι)
    (xs : List (Input ι UInt64)) {q : Authority.Request ι}
    (none : ∀ r u, q.change c ≠ .grant r u) :
    forwarded c (xs ++ [.request q]) = forwarded c xs ++ [q] := by
  rw [forwarded_concat]
  simp only
  cases eq : q.change c with
  | grant r u => exact absurd eq (none r u)
  | keep => simp [Blocks]
  | release r u => simp [Blocks]

/-- With the reply word of the shared export, whose theorem states `Demos.ATC.Shared.Agrees`
for the represented book, the host commits a grant exactly when the joint answer is ok, and
the joint answer is `outstanding` exactly when the shared export accepts and the strip test
is not 0. -/
theorem shared_fold (c : Authority.Setup UInt64) (xs : List (Input UInt64 UInt64))
    {t : Slots} (rep : Slots.Represents t (events xs)) {q : Authority.Request UInt64}
    {airport runway : UInt64} {u : Authority.Owner UInt64}
    (grant : q.change c = .grant (runwayOf airport runway) u)
    {out : UInt64 × UInt64 × Shared.Slot} (agrees : Shared.Agrees c (execute c xs).book q out) :
    ((Slots.fold t airport runway = 0 ∧ out.2.1 = Shared.answerCode q.message .ok) ↔
      answer c (execute c xs) q = .ok) ∧
    ((Slots.fold t airport runway ≠ 0 ∧ out.2.1 = Shared.answerCode q.message .ok) ↔
      answer c (execute c xs) q = .outstanding) := by
  rw [agrees.reply, Shared.answerCode_ok, ← guarded_grant c xs rep grant]
  unfold guarded
  cases Authority.answer c (execute c xs).book q with
  | refused d => simp
  | conflict => simp
  | ok =>
    by_cases zero : Slots.fold t airport runway = 0 <;> simp [zero]

/-- One request on shared storage that represents the joint book: the shared export's words
agree with the authority, and the host's save rule keeps the storage equal to the joint book
after the request. -/
theorem shared_saves (c : Authority.Setup UInt64) (xs : List (Input UInt64 UInt64))
    {t : Slots} (rep : Slots.Represents t (events xs)) {m : Shared.Storage}
    (saved : m.Represents (execute c xs).book) {i : Shared.Invocation} (bound : i.Bound c) :
    let out := Shared.shared i.site i.active i.plan (m.state i.episode) i.message.op
      i.message.condition i.message.fields i.episode (m.slot i.strip)
    Shared.Agrees c (execute c xs).book i.request out ∧
      (∀ airport runway u, i.request.change c = .grant (runwayOf airport runway) u →
        (if Slots.fold t airport runway = 0 then m.save i out else m).Represents
          (execute c (xs ++ [.request i.request])).book) ∧
      ((∀ r u, i.request.change c ≠ .grant r u) →
        (m.save i out).Represents (execute c (xs ++ [.request i.request])).book) := by
  intro out
  have agrees : Shared.Agrees c (execute c xs).book i.request out :=
    Shared.shared_agrees c _ i.episode i.site i.active (m.state i.episode) i.message.op
      i.message.condition i.plan i.message.fields (m.slot i.strip) (saved.load bound)
  have step : (m.save i out).Represents
      (Authority.execute c (forwarded c xs ++ [i.request])) := by
    rw [Authority.execute, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← Authority.execute, ← execute_book]
    exact saved.preserve bound agrees
  refine ⟨agrees, fun airport runway u grant => ?_, fun none => ?_⟩
  · rw [execute_book, forwarded_fold c xs rep grant]
    split
    · exact step
    · rw [← execute_book]
      exact saved
  · rw [execute_book, forwarded_nongrant c xs none]
    exact step

/-- Shared storage that represents the authority's run over the forwarded requests represents
the joint book and accounts for the authority's ledger. -/
theorem shared_book (c : Authority.Setup UInt64) (xs : List (Input UInt64 UInt64))
    {m : Shared.Storage} (saved : m.Represents (Authority.execute c (forwarded c xs))) :
    m.Represents (execute c xs).book ∧ m.AccountsFor c (forwarded c xs) :=
  ⟨by rw [execute_book]; exact saved, saved.accountsFor⟩

/-- The order of the slots does not change the strip test. -/
theorem fold_perm {t₁ t₂ : Slots} (p : t₁.Perm t₂) (airport runway : UInt64) :
    Slots.fold t₁ airport runway = Slots.fold t₂ airport runway := by
  rw [fold_eq, fold_eq]
  simp only [p.mem_iff]

/-! Possible histories. -/

/-- The strip test on each possible table, combined with the authority's answer at the same
book, decides `Demos.ATC.Issued.judge` for a grant on the runway of the words.  A branch's
history drops its observations with tags above 10, so the adapter lists only branches whose
tags are at most 10. -/
theorem judge_fold {ι : Type} [DecidableEq ι] (c : Authority.Setup ι) (book : Authority.Book ι)
    (fits : List (Event UInt64) → Bool) (branches : List (List (Binding × UInt64)))
    {q : Authority.Request ι} {airport runway : UInt64} {u : Authority.Owner ι}
    (grant : q.change c = .grant (runwayOf airport runway) u) :
    judge c book fits (branches.map historyOf) q = .endorse ↔
      (∃ o ∈ branches, fits (historyOf o) = true) ∧ Authority.answer c book q = .ok ∧
        ∀ o ∈ branches, fits (historyOf o) = true → Slots.fold (Slots.ofWords o) airport runway = 0 := by
  rw [judge_grant_iff c book fits _ grant, List.forall_mem_map]
  have some : (∃ h ∈ branches.map historyOf, fits h = true) ↔
      ∃ o ∈ branches, fits (historyOf o) = true := by
    constructor
    · rintro ⟨h, mem, fit⟩
      obtain ⟨o, mem', rfl⟩ := List.mem_map.mp mem
      exact ⟨o, mem', fit⟩
    · rintro ⟨o, mem, fit⟩
      exact ⟨historyOf o, List.mem_map_of_mem mem, fit⟩
  rw [some]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro o _
  apply imp_congr_right
  intro _
  rw [(ofWords_represents o).verdict]
  by_cases occ : Occupied (historyOf o) (runwayOf airport runway) <;> simp [occ]

end Demos.ATC.Issued
