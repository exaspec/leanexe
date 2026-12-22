module

public import Demos.ATC.TerminalExport

@[expose] public section

/-! A host of `exchange` over the interleaved radio events of encounters.  The caller supplies
the inputs in chronological order and binds each radio event to an encounter and to the pilot who
maintains visual separation against the other aircraft of the encounter's pair, tag 1 for the
first aircraft and tag 2 for the second.  The caller also allocates encounters, which one host
serves one at a time: encounter 0 is open at the start, and the caller opens each later
encounter with a number larger than the open one's.  The host keeps, for each pilot of the open
encounter, the state word and the paths word of that pilot's last call of `exchange`, both 0 when
the encounter opens.  A radio input carries its encounter, its pilot tag, and its event word and
nothing else, so each state word and paths word of the host is either 0 from an encounter's
opening or a word of a call's results.

The host opens an encounter exactly when its number is larger than the open one's
(`step_start`).  It rejects a radio input of another encounter, a pilot tag other than 1 or 2,
and a call whose mask is not 0, which on the host's state words is exactly an event word that is
no event's code (`rejects`, `radio_accepted`).  The procedure is `Host.run`: a rejection changes
no word of the host, and the host processes no later input (`run_reject`, `run_split`), so a
driver of `Host.step` must stop at its first `none`.  For every sequence of inputs that the host
accepts, each pilot's words are the state and the paths of the reducer's run over the events of
the pilot's chronological projection to the open encounter (`accepted`), and each call whose
results the host keeps is the export's call on the words of the projection before its event
(`accepted_call`).  The other pilot's events, wherever they occur, change no word of a pilot
(`no_credit`), and the pilot call that receives a pilot's paths word reads the paths of that
projection (`accepted_pair`).

When the caller states that a pilot's record may be incomplete, the record is a sublist of the
true chronological history: every event of the record occurred, in the record's order, and any
events may be missing.  A path that the record shows is a path of the true history
(`observed_paths`), and a path that it lacks is a path of some histories that contain the record
and of others not (`unobserved_paths`), so the exchange finding of such a record is met in every
history or open between met and failed (`exchange_finding`).  The findings of a pilot row depend
on its paths only through whether either path holds (`findings_path`), so the findings and the
verdict of the true histories that contain a record, and the joint verdict of a pair, are exactly
those of paths word 1 and, for a record that shows no path, of paths word 0 (`completions`,
`verdicts`, `joint_verdicts`, `determined`, `tests_returned`).  The tests are pilot calls on
paths words 0 and 1, and for the joint verdict the joint calls on their findings words, not runs
of the reducer over invented events.  For a record that shows no path, word 0 is the record's own
paths word, and word 1 gives the findings of every history with either path.

`reportedOf` gives the verdict of test 1, except that for a record that shows no path it maps a
disagreement of the two tests to incomplete.  It is the verdict of every true history whenever the
verdicts of the true histories agree, and a reported verdict other than incomplete is the verdict of
every true history (`reportedOf_verdict`, `reported_verdict`, `joint_reported`, and
`accepted_record`, whose record also gives `joint_reported` for the host's paths word).
`reportedWord` computes it from the verdict words that the calls return (`reported_words`): the
export's `pilot` calls on the tests return them by `tests_returned`, and its `joint` calls by
`pilot_pair` with the histories `[]` and `controllerPath`, whose paths are the two tests'.  The
specification's assumption in `Demos/ATC/TerminalSpec.lean` that a history the caller knows to be
incomplete gives no path and fails the finding governs a caller that passes one paths word to the
export's `pilot` call.  Under it the pilot verdict of every such history is failed, since a failed
exchange finding outranks every other finding.  A host that reports `reportedOf` for a record that
may be incomplete replaces that convention, and `observed_paths` and `exchange_finding` show the
convention conservative: the exchange finding of such a record with a path is met in every history,
and that of a record without a path is open. -/

namespace Demos.ATC.Terminal.Trace

/-- An input of the host: the caller opens encounter `n`, or a radio event of an encounter for a
pilot, with its event word. -/
inductive Input where
  | start (n : UInt64)
  | radio (encounter pilot event : UInt64)
  deriving DecidableEq, Repr

/-- The encounter that an input references. -/
def Input.encounter : Input → UInt64
  | .start n => n
  | .radio n _ _ => n

/-- The event word of an input in the history of encounter `n` and pilot `p`. -/
def Input.eventFor (n p : UInt64) : Input → Option UInt64
  | .start _ => none
  | .radio n' p' w => if n' == n && p' == p then some w else none

/-- Whether an input is a radio event of pilot `q`. -/
def Input.isPilot (q : UInt64) : Input → Bool
  | .start _ => false
  | .radio _ p _ => p == q

/-- The chronological projection of inputs to encounter `n` and pilot `p`: the event words of
their radio events, oldest first. -/
def project (n p : UInt64) (ms : List Input) : List UInt64 := ms.filterMap (Input.eventFor n p)

/-- The state word and the paths word of one pilot's last call of `exchange`. -/
structure Slot where
  state : UInt64
  paths : UInt64
  deriving DecidableEq, Repr

/-- The open encounter and the words of its two pilots. -/
structure Host where
  encounter : UInt64
  first : Slot
  second : Slot
  deriving DecidableEq, Repr

/-- The host of a newly opened encounter. -/
def Host.empty (n : UInt64) : Host := ⟨n, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The words of pilot `p`: tag 1 selects the first pilot's words and any other tag the second's.
The theorems restrict the tag to 1 or 2. -/
def Host.slot (h : Host) (p : UInt64) : Slot := if p == 1 then h.first else h.second

/-- The host with the words of pilot `p` replaced, with the tags of `Host.slot`. -/
def Host.set (h : Host) (p : UInt64) (s : Slot) : Host :=
  if p == 1 then { h with first := s } else { h with second := s }

/-- One input: an encounter numbered above the open one, or a radio event of the open encounter
and a known pilot whose call of `exchange` on that pilot's state word returns a mask of 0.  The
host rejects any other input. -/
def Host.step (h : Host) : Input → Option Host
  | .start n => if h.encounter < n then some (Host.empty n) else none
  | .radio n p w =>
    if n == h.encounter && (p == 1 || p == 2) then
      let out := exchange (h.slot p).state w
      if out.2.2 == 0 then some (h.set p ⟨out.1, out.2.1⟩) else none
    else none

/-- The host over a sequence of inputs up to the first that it rejects: the host after the
accepted inputs, and the rejected input with every later one. -/
def Host.run (h : Host) : List Input → Host × List Input
  | [] => (h, [])
  | i :: is =>
    match h.step i with
    | some g => g.run is
    | none => (h, i :: is)

/-! Words and calls. -/

theorem eventOf_code (e : Event) : eventOf e.code = e := by
  cases e with
  | traffic p d t i => cases p <;> cases d <;> cases t <;> cases i <;> decide
  | ack a c => cases a <;> cases c <;> decide
  | statement s u => cases s <;> cases u <;> decide
  | _ => decide

theorem map_code {hs gs : List Event} (h : hs.map Event.code = gs.map Event.code) : hs = gs := by
  simpa [List.map_map, Function.comp_def, eventOf_code] using congrArg (List.map eventOf) h

theorem pathsOf_paths (q : Paths) : pathsOf q.code = q := by
  rcases q with ⟨_ | _, _ | _⟩ <;> decide

theorem paths_none {q : Paths} (h : (q.controller || q.pilot) = false) : q = ⟨false, false⟩ := by
  revert h
  rcases q with ⟨_ | _, _ | _⟩ <;> decide

/-- On any state word, an event word that is no event's code gives a mask other than 0. -/
theorem mask_ne (s : UInt64) {w : UInt64} (hw : ¬ ∃ e : Event, e.code = w) :
    (exchange s w).2.2 ≠ 0 := by
  have he : eventOk w = false := by
    cases h : eventOk w
    · rfl
    · exact absurd ((event_iff w).mp h) hw
  rw [exchange_malformed fun ⟨_, e, _, _, h⟩ => hw ⟨e, h⟩, he]
  cases (s < 24 && s % 8 ≤ 4) <;> decide

/-- The call on the state word of the reducer's run over a history and on an event's code. -/
theorem call_run (hs : List Event) (e : Event) :
    exchange (Exchange.initial.run hs).code e.code =
      ((Exchange.initial.run (hs ++ [e])).code, (Paths.of (hs ++ [e])).code, 0) := by
  rw [show exchange (Exchange.initial.run hs).code e.code = (Exchange.initial.run hs).call e
      from rfl, exchange_row _ (run_canonical hs) e, Exchange.results, step_run, run_paths]

/-! The host's slots. -/

theorem slot_set (h : Host) (s : Slot) {p q : UInt64} (hp : p = 1 ∨ p = 2) (hq : q = 1 ∨ q = 2) :
    (h.set q s).slot p = if q = p then s else h.slot p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [Host.set, Host.slot]

theorem set_encounter (h : Host) (q : UInt64) (s : Slot) : (h.set q s).encounter = h.encounter := by
  unfold Host.set
  split <;> rfl

theorem empty_slot (n p : UInt64) :
    (Host.empty n).slot p = ⟨(Exchange.initial.run []).code, (Paths.of []).code⟩ := by
  rw [show (⟨(Exchange.initial.run []).code, (Paths.of []).code⟩ : Slot) = ⟨0, 0⟩ by decide]
  unfold Host.slot
  split <;> rfl

theorem step_radio {h g : Host} {n p w : UInt64} :
    h.step (.radio n p w) = some g ↔ n = h.encounter ∧ (p = 1 ∨ p = 2) ∧
      (exchange (h.slot p).state w).2.2 = 0 ∧
      g = h.set p ⟨(exchange (h.slot p).state w).1, (exchange (h.slot p).state w).2.1⟩ := by
  simp only [Host.step]
  by_cases c : n = h.encounter ∧ (p = 1 ∨ p = 2)
  · rw [ite_eq_left (by simpa using c)]
    by_cases m : (exchange (h.slot p).state w).2.2 = 0
    · simp [m, c, eq_comm]
    · simp [m]
  · rw [ite_eq_right (by simpa using c)]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨a, b, _⟩ => c ⟨a, b⟩

/-- The host opens encounter `n` exactly when `n` is larger than the open encounter's number,
and then both pilots' words are 0. -/
theorem step_start {h g : Host} {n : UInt64} :
    h.step (.start n) = some g ↔ h.encounter < n ∧ g = Host.empty n := by
  simp only [Host.step]
  by_cases lt : h.encounter < n
  · rw [ite_eq_left lt]
    exact ⟨fun e => ⟨lt, (Option.some.inj e).symm⟩, fun ⟨_, e⟩ => by rw [e]⟩
  · rw [ite_eq_right lt]
    exact ⟨(fun e => nomatch e), fun ⟨l, _⟩ => absurd l lt⟩

/-! Rejection. -/

/-- The host rejects, whatever its words, a start of an encounter no later than the open one, a
radio event of another encounter, of a pilot tag other than 1 and 2, or with a word that is no
event's code. -/
theorem rejects (h : Host) (n p w : UInt64) :
    (n ≤ h.encounter → h.step (.start n) = none) ∧
    (n ≠ h.encounter → h.step (.radio n p w) = none) ∧
    (p ≠ 1 → p ≠ 2 → h.step (.radio n p w) = none) ∧
    ((¬ ∃ e : Event, e.code = w) → h.step (.radio n p w) = none) := by
  refine ⟨fun hn => ?_, fun hn => ?_, fun h1 h2 => ?_, fun hw => ?_⟩
  · simp only [Host.step]
    rw [ite_eq_right (by simp only [UInt64.not_lt]; exact hn)]
  all_goals
    cases hs : h.step (.radio n p w)
    · rfl
    obtain ⟨a, b, c, -⟩ := step_radio.mp hs
    exfalso
  · exact hn a
  · rcases b with b | b
    · exact h1 b
    · exact h2 b
  · exact mask_ne _ hw c

/-- After a rejected input, the run returns the host of the accepted prefix, unchanged, with the
rejected input and every later one unprocessed. -/
theorem run_reject {h g : Host} {acc : List Input} (run : h.run acc = (g, [])) {i : Input}
    (rej : g.step i = none) (rest : List Input) : h.run (acc ++ i :: rest) = (g, i :: rest) := by
  induction acc generalizing h with
  | nil =>
    simp only [Host.run, Prod.mk.injEq] at run
    simp [Host.run, run.1, rej]
  | cons j js ih =>
    simp only [Host.run] at run ⊢
    split at run
    · rename_i g' hg
      simp only [List.cons_append, Host.run, hg]
      exact ih run
    · simp at run

/-- Every run of the host: the sequence is an accepted prefix, whose host the run returns,
followed by the inputs that the run returns, the first of which the host rejects. -/
theorem run_split (h : Host) (ms : List Input) :
    ∃ acc : List Input, ms = acc ++ (h.run ms).2 ∧ h.run acc = ((h.run ms).1, []) ∧
      ∀ i is, (h.run ms).2 = i :: is → (h.run ms).1.step i = none := by
  induction ms generalizing h with
  | nil => exact ⟨[], rfl, rfl, fun _ _ e => nomatch e⟩
  | cons i is ih =>
    cases hs : h.step i with
    | none =>
      simp only [Host.run, hs]
      exact ⟨[], rfl, rfl, fun j js e => by cases e; exact hs⟩
    | some g =>
      obtain ⟨acc, e, r, s⟩ := ih g
      simp only [Host.run, hs]
      refine ⟨i :: acc, by rw [List.cons_append, ← e], ?_, s⟩
      simp only [Host.run, hs]
      exact r

/-! Accepted sequences. -/

theorem eventFor_ne {i : Input} {n : UInt64} (p : UInt64) (h : i.encounter ≠ n) :
    i.eventFor n p = none := by
  cases i with
  | start => rfl
  | radio n' p' w =>
    simp only [Input.encounter] at h
    simp [Input.eventFor, h]

theorem project_snoc (n p : UInt64) (ms : List Input) (i : Input) :
    project n p (ms ++ [i]) = project n p ms ++ (i.eventFor n p).toList := by
  rw [project, project, List.filterMap_append]
  cases h : i.eventFor n p <;> simp [List.filterMap, h]

/-- The host `h` after the inputs `ms`: every input references an encounter no later than the
open one, and each pilot's words are the state and the paths of the reducer's run over the
events of the pilot's projection to the open encounter. -/
def Represents (ms : List Input) (h : Host) : Prop :=
  (∀ i ∈ ms, i.encounter ≤ h.encounter) ∧
    ∀ p : UInt64, (p = 1 ∨ p = 2) → ∃ hs : List Event,
      hs.map Event.code = project h.encounter p ms ∧
      h.slot p = ⟨(Exchange.initial.run hs).code, (Paths.of hs).code⟩

theorem represents_empty : Represents [] (Host.empty 0) :=
  ⟨(fun _ h => by cases h), fun p _ => ⟨[], rfl, empty_slot 0 p⟩⟩

theorem represents_step {ms : List Input} {h g : Host} {i : Input} (rep : Represents ms h)
    (step : h.step i = some g) : Represents (ms ++ [i]) g := by
  cases i with
  | start n =>
    simp only [Host.step] at step
    split at step
    · rename_i lt
      cases step
      have below : ∀ j ∈ ms, j.encounter < n := fun j hj => by
        have := UInt64.le_iff_toNat_le.mp (rep.1 j hj)
        have := UInt64.lt_iff_toNat_lt.mp lt
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
      refine ⟨fun j hj => ?_, fun p _ => ⟨[], ?_, empty_slot n p⟩⟩
      · rcases List.mem_append.mp hj with hj | hj
        · exact UInt64.le_of_lt (below j hj)
        · rw [List.mem_singleton.mp hj]
          exact UInt64.le_refl n
      · have none : project n p ms = [] := List.filterMap_eq_nil_iff.mpr
          fun j hj => eventFor_ne p (UInt64.ne_of_lt (below j hj))
        show [] = project n p (ms ++ [.start n])
        rw [project_snoc, none]
        rfl
    · cases step
  | radio n p' w =>
    obtain ⟨hn, hp', hm, rfl⟩ := step_radio.mp step
    obtain ⟨hs', hmap', hslot'⟩ := rep.2 p' hp'
    rw [hslot'] at hm ⊢
    dsimp only at hm ⊢
    by_cases he : ∃ e : Event, e.code = w
    · obtain ⟨e, rfl⟩ := he
      rw [call_run]
      refine ⟨fun j hj => ?_, fun p hp => ?_⟩
      · rw [set_encounter]
        rcases List.mem_append.mp hj with hj | hj
        · exact rep.1 j hj
        · rw [List.mem_singleton.mp hj, hn]
          exact UInt64.le_refl _
      · rw [set_encounter, slot_set _ _ hp hp', project_snoc]
        by_cases hq : p' = p
        · subst hq
          refine ⟨hs' ++ [e], ?_, by simp⟩
          rw [List.map_append, hmap']
          simp [Input.eventFor, hn]
        · obtain ⟨hs, hmap, hslot⟩ := rep.2 p hp
          refine ⟨hs, ?_, by rw [ite_eq_right hq, hslot]⟩
          rw [hmap]
          simp [Input.eventFor, hq]
    · exact absurd hm (mask_ne _ he)

theorem run_represents {acc ms : List Input} {h g : Host} (rep : Represents acc h)
    (run : h.run ms = (g, [])) : Represents (acc ++ ms) g := by
  induction ms generalizing acc h with
  | nil =>
    simp only [Host.run, Prod.mk.injEq] at run
    rw [← run.1, List.append_nil]
    exact rep
  | cons i is ih =>
    simp only [Host.run] at run
    split at run
    · rename_i g' hg
      rw [← List.singleton_append, ← List.append_assoc]
      exact ih (represents_step rep hg) run
    · simp at run

/-- Every sequence of inputs that the host accepts from the empty host of encounter 0: every
input references an encounter no later than the open one, and for pilots 1 and 2 the host's
state word and paths word are those of the reducer's run over the events of the pilot's
chronological projection to the open encounter, whose event words are the codes of those
events. -/
theorem accepted {ms : List Input} {h : Host} (run : (Host.empty 0).run ms = (h, [])) :
    (∀ i ∈ ms, i.encounter ≤ h.encounter) ∧
      ∀ p : UInt64, (p = 1 ∨ p = 2) → ∃ hs : List Event,
        hs.map Event.code = project h.encounter p ms ∧
        h.slot p = ⟨(Exchange.initial.run hs).code, (Paths.of hs).code⟩ := by
  have := run_represents represents_empty run
  rw [List.nil_append] at this
  exact this

/-- Each radio event that the host accepts after an accepted sequence `ms`: it references the
open encounter and pilot 1 or 2, its word is an event's code, the pilot's state word is the code
of the reducer's run over the pilot's projection of `ms`, and the export's call on that word and
the event word returns the state word and the paths word of the projection extended by the
event, which the host keeps for the pilot. -/
theorem accepted_call {ms : List Input} {h g : Host} (run : (Host.empty 0).run ms = (h, []))
    {n p w : UInt64} (step : h.step (.radio n p w) = some g) :
    n = h.encounter ∧ (p = 1 ∨ p = 2) ∧ ∃ (hs : List Event) (e : Event),
      hs.map Event.code = project n p ms ∧ e.code = w ∧
      (h.slot p).state = (Exchange.initial.run hs).code ∧
      g = h.set p ⟨(Exchange.initial.run (hs ++ [e])).code, (Paths.of (hs ++ [e])).code⟩ ∧
      ∀ (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit),
        Returned compiled.module 30 env store [(h.slot p).state, w]
          ((Exchange.initial.run (hs ++ [e])).code, (Paths.of (hs ++ [e])).code, 0) := by
  obtain ⟨hn, hp, hm, rfl⟩ := step_radio.mp step
  obtain ⟨hs, hmap, hslot⟩ := (accepted run).2 p hp
  rw [hslot] at hm ⊢
  dsimp only at hm ⊢
  by_cases he : ∃ e : Event, e.code = w
  · obtain ⟨e, rfl⟩ := he
    refine ⟨hn, hp, hs, e, by rw [hn]; exact hmap, rfl, rfl, by rw [call_run], fun env store => ?_⟩
    rw [← call_run]
    exact exchange_call env store _ _
  · exact absurd hm (mask_ne _ he)

/-- After an accepted sequence, the host accepts a radio event exactly when it references the
open encounter and pilot 1 or 2 and its word is an event's code. -/
theorem radio_accepted {ms : List Input} {h : Host} (run : (Host.empty 0).run ms = (h, []))
    (n p w : UInt64) :
    (∃ g, h.step (.radio n p w) = some g) ↔
      n = h.encounter ∧ (p = 1 ∨ p = 2) ∧ ∃ e : Event, e.code = w := by
  constructor
  · rintro ⟨g, step⟩
    obtain ⟨hn, hp, hs, e, -, he, -⟩ := accepted_call run step
    exact ⟨hn, hp, e, he⟩
  · rintro ⟨hn, hp, e, rfl⟩
    obtain ⟨hs, -, hslot⟩ := (accepted run).2 p hp
    refine ⟨_, step_radio.mpr ⟨hn, hp, ?_, rfl⟩⟩
    rw [hslot]
    dsimp only
    rw [call_run]

theorem drop_pilot {p q : UInt64} (hpq : p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1) {ms : List Input} :
    ∀ {h₀ h g₀ : Host}, h₀.run ms = (h, []) → g₀.encounter = h₀.encounter →
      g₀.slot p = h₀.slot p → ∃ g : Host, g₀.run (ms.filter fun i => !i.isPilot q) = (g, []) ∧
        g.encounter = h.encounter ∧ g.slot p = h.slot p := by
  have hp : p = 1 ∨ p = 2 := by rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hq : q = 1 ∨ q = 2 := by rcases hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  have hne : q ≠ p := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  induction ms with
  | nil =>
    intro h₀ h g₀ run he hs
    simp only [Host.run, Prod.mk.injEq] at run
    exact ⟨g₀, rfl, run.1 ▸ he, run.1 ▸ hs⟩
  | cons i is ih =>
    intro h₀ h g₀ run he hs
    simp only [Host.run] at run
    split at run
    · rename_i h₁ step
      cases i with
      | start n =>
        simp only [Host.step] at step
        split at step
        · rename_i lt
          cases step
          obtain ⟨g, r, e, s⟩ := ih run rfl rfl
          refine ⟨g, ?_, e, s⟩
          simp only [List.filter_cons, Input.isPilot, Bool.not_false, ite_true, Host.run,
            Host.step, he, ite_eq_left lt]
          exact r
        · cases step
      | radio n p' w =>
        obtain ⟨hn, hp', hm, rfl⟩ := step_radio.mp step
        by_cases hq' : p' = q
        · subst hq'
          rw [List.filter_cons_of_neg (by simp [Input.isPilot])]
          exact ih run (by rw [set_encounter]; exact he)
            (by rw [slot_set _ _ hp hp', ite_eq_right hne]; exact hs)
        · have hpp : p' = p := by
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with rfl | rfl <;> simp_all
          subst hpp
          have step' : g₀.step (.radio n p' w) = some (g₀.set p'
              ⟨(exchange (h₀.slot p').state w).1, (exchange (h₀.slot p').state w).2.1⟩) :=
            step_radio.mpr ⟨by rw [he]; exact hn, hp', by rw [hs]; exact hm, by rw [hs]⟩
          obtain ⟨g, r, e, s⟩ := ih (g₀ := g₀.set p'
              ⟨(exchange (h₀.slot p').state w).1, (exchange (h₀.slot p').state w).2.1⟩) run
            (by simp only [set_encounter, he]) (by simp only [slot_set _ _ hp hp, ite_true])
          refine ⟨g, ?_, e, s⟩
          rw [List.filter_cons_of_pos (by simp [Input.isPilot, hq'])]
          simp only [Host.run, step']
          exact r
    · simp at run

/-- The other pilot's radio events, wherever they occur in an accepted sequence, give a pilot no
credit: the sequence without them is accepted, with the same open encounter and the same words
for the pilot. -/
theorem no_credit {ms : List Input} {h : Host} (run : (Host.empty 0).run ms = (h, []))
    {p q : UInt64} (hpq : p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1) :
    ∃ g : Host, (Host.empty 0).run (ms.filter fun i => !i.isPilot q) = (g, []) ∧
      g.encounter = h.encounter ∧ g.slot p = h.slot p :=
  drop_pilot hpq run rfl rfl

/-- The pilot call that receives a pilot's paths word after an accepted sequence: the row's paths
are those of the pilot's projection, the export's calls of `exchange` along the projection return
the reducer's words (the host's own calls are those of `accepted_call`), and the export's pilot
and joint calls return the row's results, whose joint verdict word means what `pilot_pair`
states. -/
theorem accepted_pair {ms : List Input} {h : Host} (run : (Host.empty 0).run ms = (h, []))
    {p : UInt64} (hp : p = 1 ∨ p = 2) (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit)
    (v : Visual) (r : Pilot) (hr : r.exchange.code = (h.slot p).paths) :
    ∃ hs : List Event, hs.map Event.code = project h.encounter p ms ∧ r.exchange = Paths.of hs ∧
      ExchangeCalls compiled.module env store Exchange.initial hs ∧
      Returned compiled.module 21 env store r.words (results r.findings) ∧
      Returned compiled.module 40 env store
        [(results v.findings).2.1, (results r.findings).2.1, 2] (Joint.ofPilot v r).results ∧
      ((Joint.ofPilot v r).results.1 = 1 ↔ v.Holds ∧ r.Holds) ∧
      ((Joint.ofPilot v r).results.1 = 2 ↔ v.Fails ∨ r.Fails) ∧
      ((Joint.ofPilot v r).results.1 = 3 ↔ ¬ (v.Holds ∧ r.Holds) ∧ ¬ (v.Fails ∨ r.Fails)) := by
  obtain ⟨hs, hmap, hslot⟩ := (accepted run).2 p hp
  have hx : r.exchange = Paths.of hs := by
    have := congrArg pathsOf hr
    rw [hslot, pathsOf_paths, pathsOf_paths] at this
    exact this
  obtain ⟨c, -, -, p21, j, m, f, i⟩ := pilot_pair env store v r hs hx
  exact ⟨hs, hmap, hx, c, p21, j, m, f, i⟩

/-! Incomplete records. -/

/-- Each path of a record that is a sublist of the true history is a path of that history. -/
theorem observed_paths {obs hs : List Event} (h : obs.Sublist hs) :
    ((Paths.of obs).controller = true → (Paths.of hs).controller = true) ∧
    ((Paths.of obs).pilot = true → (Paths.of hs).pilot = true) := by
  simp only [Paths.of, decide_eq_true_eq]
  exact ⟨fun c => c.trans h, fun c => c.trans h⟩

/-- A path that a record lacks is a path of some history that contains the record and not of
another. -/
theorem unobserved_paths (obs : List Event) :
    ((Paths.of obs).controller = false →
      (∃ hs, obs.Sublist hs ∧ (Paths.of hs).controller = true) ∧
      ∃ hs, obs.Sublist hs ∧ (Paths.of hs).controller = false) ∧
    ((Paths.of obs).pilot = false →
      (∃ hs, obs.Sublist hs ∧ (Paths.of hs).pilot = true) ∧
      ∃ hs, obs.Sublist hs ∧ (Paths.of hs).pilot = false) := by
  refine ⟨fun c => ⟨⟨obs ++ controllerPath, List.sublist_append_left _ _, ?_⟩, obs,
      List.Sublist.refl _, c⟩,
    fun c => ⟨⟨obs ++ pilotPath, List.sublist_append_left _ _, ?_⟩, obs, List.Sublist.refl _, c⟩⟩
  · simp [Paths.of]
  · simp [Paths.of]

/-- The exchange finding, finding 2 of a pilot row, over the true histories that contain a
record: met for every such history when the record shows a path, and otherwise met for some and
failed for others. -/
theorem exchange_finding (r : Pilot) (obs : List Event) :
    (((Paths.of obs).controller || (Paths.of obs).pilot) = true →
      ∀ hs, obs.Sublist hs → { r with exchange := Paths.of hs }.findings[2]? = some .met) ∧
    (((Paths.of obs).controller || (Paths.of obs).pilot) = false →
      (∃ hs, obs.Sublist hs ∧ { r with exchange := Paths.of hs }.findings[2]? = some .met) ∧
      ∃ hs, obs.Sublist hs ∧ { r with exchange := Paths.of hs }.findings[2]? = some .failed) := by
  refine ⟨fun hq hs h => ?_, fun hq => ⟨⟨obs ++ controllerPath, List.sublist_append_left _ _, ?_⟩,
    obs, List.Sublist.refl _, ?_⟩⟩
  · obtain ⟨c, d⟩ := observed_paths h
    rw [(pilot_contact _).2.2.2.2.1]
    simp only [Bool.or_eq_true] at hq
    exact hq.elim (fun x => .inl (c x)) (fun x => .inr (d x))
  · rw [(pilot_contact _).2.2.2.2.1]
    exact .inl (by simp [Paths.of])
  · rw [(pilot_contact _).2.2.2.2.2]
    simpa only [Bool.or_eq_false_iff] using hq

/-- Paths word 1 stands for every paths value with a path: the findings of a pilot row depend on
its paths only through whether either path holds. -/
theorem findings_path (r : Pilot) (q : Paths) (hq : (q.controller || q.pilot) = true) :
    { r with exchange := q }.findings = { r with exchange := ⟨true, false⟩ }.findings := by
  simp [Pilot.findings, hq]

/-- The findings of a pilot row over the true histories that contain a record: those of paths
word 1, and, for a record that shows no path, those of paths word 0.  Each is the findings of
some such history. -/
theorem completions (r : Pilot) (obs : List Event) (fs : List Finding) :
    (∃ hs, obs.Sublist hs ∧ { r with exchange := Paths.of hs }.findings = fs) ↔
      fs = { r with exchange := ⟨true, false⟩ }.findings ∨
        ((Paths.of obs).controller = false ∧ (Paths.of obs).pilot = false ∧
          fs = { r with exchange := ⟨false, false⟩ }.findings) := by
  constructor
  · rintro ⟨hs, h, rfl⟩
    cases hq : ((Paths.of hs).controller || (Paths.of hs).pilot)
    · have h0 := paths_none hq
      obtain ⟨c, d⟩ := observed_paths h
      rw [h0] at c d
      exact .inr ⟨Bool.eq_false_iff.mpr fun x => absurd (c x) (by decide),
        Bool.eq_false_iff.mpr fun x => absurd (d x) (by decide), by rw [h0]⟩
    · exact .inl (findings_path r _ hq)
  · rintro (rfl | ⟨c, d, rfl⟩)
    · refine ⟨obs ++ controllerPath, List.sublist_append_left _ _, findings_path r _ ?_⟩
      simp [Paths.of]
    · refine ⟨obs, List.Sublist.refl _, ?_⟩
      rw [paths_none (q := Paths.of obs) (by rw [c, d]; rfl)]

theorem completions_map {α : Type} (g : List Finding → α) (r : Pilot) (obs : List Event) (a : α) :
    (∃ hs, obs.Sublist hs ∧ g { r with exchange := Paths.of hs }.findings = a) ↔
      a = g { r with exchange := ⟨true, false⟩ }.findings ∨
        ((Paths.of obs).controller = false ∧ (Paths.of obs).pilot = false ∧
          a = g { r with exchange := ⟨false, false⟩ }.findings) := by
  constructor
  · rintro ⟨hs, h, e⟩
    rcases (completions r obs { r with exchange := Paths.of hs }.findings).mp ⟨hs, h, rfl⟩ with
      x | ⟨c, d, x⟩
    · exact .inl (by rw [← e, x])
    · exact .inr ⟨c, d, by rw [← e, x]⟩
  · rintro (e | ⟨c, d, e⟩)
    · obtain ⟨hs, h, x⟩ :=
        (completions r obs { r with exchange := ⟨true, false⟩ }.findings).mpr (.inl rfl)
      exact ⟨hs, h, by rw [x, e]⟩
    · obtain ⟨hs, h, x⟩ :=
        (completions r obs { r with exchange := ⟨false, false⟩ }.findings).mpr (.inr ⟨c, d, rfl⟩)
      exact ⟨hs, h, by rw [x, e]⟩

theorem ofPilot_verdict (v : Visual) (p : Pilot) :
    (Joint.ofPilot v p).verdict = verdictOf (v.findings ++ p.findings) := rfl

/-- The verdicts of a pilot row over the true histories that contain a record: that of paths
word 1, and, for a record that shows no path, that of paths word 0. -/
theorem verdicts (r : Pilot) (obs : List Event) (f : Finding) :
    (∃ hs, obs.Sublist hs ∧ verdictOf { r with exchange := Paths.of hs }.findings = f) ↔
      f = verdictOf { r with exchange := ⟨true, false⟩ }.findings ∨
        ((Paths.of obs).controller = false ∧ (Paths.of obs).pilot = false ∧
          f = verdictOf { r with exchange := ⟨false, false⟩ }.findings) :=
  completions_map verdictOf r obs f

/-- A record determines the verdict of every true history that contains it exactly when the test
with paths word 1 gives that verdict and, for a record that shows no path, the test with paths
word 0 gives it too. -/
theorem determined (r : Pilot) (obs : List Event) (f : Finding) :
    (∀ hs, obs.Sublist hs → verdictOf { r with exchange := Paths.of hs }.findings = f) ↔
      verdictOf { r with exchange := ⟨true, false⟩ }.findings = f ∧
        ((Paths.of obs).controller = false → (Paths.of obs).pilot = false →
          verdictOf { r with exchange := ⟨false, false⟩ }.findings = f) := by
  constructor
  · intro h
    refine ⟨?_, fun c d => ?_⟩
    · obtain ⟨hs, s, e⟩ := (verdicts r obs _).mpr (.inl rfl)
      rw [← e]
      exact h hs s
    · obtain ⟨hs, s, e⟩ := (verdicts r obs _).mpr (.inr ⟨c, d, rfl⟩)
      rw [← e]
      exact h hs s
  · rintro ⟨h1, h0⟩ hs s
    rcases (verdicts r obs _).mp ⟨hs, s, rfl⟩ with e | ⟨c, d, e⟩
    · rw [e, h1]
    · rw [e, h0 c d]

/-- The tests are the export's pilot calls on the row's words with paths words 0 and 1, and the
call on the row of a true history that contains the record returns the results of the test with
word 1 or, for a record that shows no path, of the test with word 0. -/
theorem tests_returned (env : Wasm.HostEnv Unit) (store : Wasm.Store Unit) (r : Pilot)
    {obs hs : List Event} (h : obs.Sublist hs) :
    Returned compiled.module 21 env store { r with exchange := ⟨false, false⟩ }.words
      (results { r with exchange := ⟨false, false⟩ }.findings) ∧
    Returned compiled.module 21 env store { r with exchange := ⟨true, false⟩ }.words
      (results { r with exchange := ⟨true, false⟩ }.findings) ∧
    (results { r with exchange := Paths.of hs }.findings =
        results { r with exchange := ⟨true, false⟩ }.findings ∨
      ((Paths.of obs).controller = false ∧ (Paths.of obs).pilot = false ∧
        results { r with exchange := Paths.of hs }.findings =
          results { r with exchange := ⟨false, false⟩ }.findings)) := by
  refine ⟨pilot_returns env store _, pilot_returns env store _, ?_⟩
  rcases (completions r obs _).mp ⟨hs, h, rfl⟩ with e | ⟨c, d, e⟩
  · exact .inl (congrArg results e)
  · exact .inr ⟨c, d, congrArg results e⟩

theorem code_zero (q : Paths) : q.code = 0 ↔ q.controller = false ∧ q.pilot = false := by
  rcases q with ⟨_ | _, _ | _⟩ <;> decide

/-- The verdict that a host reports from the paths word of a record that may be incomplete, 0 to
3, and the verdicts of the tests with paths words 0 and 1: the verdict of test 1, except that
paths word 0 with disagreeing tests gives incomplete. -/
def reportedOf (paths : UInt64) (v0 v1 : Finding) : Finding :=
  if paths == 0 && v0 != v1 then .incomplete else v1

/-- `reportedOf` over the verdict words that the test calls return. -/
def reportedWord (paths v0 v1 : UInt64) : UInt64 :=
  if paths == 0 && v0 != v1 then 3 else v1

/-- The verdict that a host reports for a pilot row from a paths word. -/
def reported (r : Pilot) (paths : UInt64) : Finding :=
  reportedOf paths (verdictOf { r with exchange := ⟨false, false⟩ }.findings)
    (verdictOf { r with exchange := ⟨true, false⟩ }.findings)

/-- For a verdict `V` over the true histories that contain a record, whose values are exactly the
test verdict `v1` and, for a record that shows no path, `v0`: the reported verdict is the
verdict of every such history whenever their verdicts agree, and a reported verdict other than
incomplete is the verdict of every such history. -/
theorem reportedOf_verdict {obs : List Event} {v0 v1 : Finding} {V : List Event → Finding}
    (hset : ∀ f, (∃ hs, obs.Sublist hs ∧ V hs = f) ↔ f = v1 ∨
      ((Paths.of obs).controller = false ∧ (Paths.of obs).pilot = false ∧ f = v0))
    (f : Finding) :
    ((∀ hs, obs.Sublist hs → V hs = f) → reportedOf (Paths.of obs).code v0 v1 = f) ∧
    (reportedOf (Paths.of obs).code v0 v1 = f → f ≠ .incomplete →
      ∀ hs, obs.Sublist hs → V hs = f) := by
  unfold reportedOf
  constructor
  · intro h
    obtain ⟨hs, s, e⟩ := (hset v1).mpr (.inl rfl)
    have h1 : v1 = f := e ▸ h hs s
    split
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at c
      obtain ⟨c0, d0⟩ := (code_zero _).mp c.1
      obtain ⟨hs', s', e'⟩ := (hset v0).mpr (.inr ⟨c0, d0, rfl⟩)
      exact absurd ((e' ▸ h hs' s').trans h1.symm) c.2
    · exact h1
  · intro e hf hs s
    split at e
    · exact absurd e.symm hf
    · rename_i c
      rcases (hset (V hs)).mp ⟨hs, s, rfl⟩ with v | ⟨c0, d0, v⟩
      · rw [v, e]
      · have z : (Paths.of obs).code = 0 := (code_zero _).mpr ⟨c0, d0⟩
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, z, true_and,
          Decidable.not_not] at c
        rw [v, c, e]

/-- The reported verdict of a pilot row from a record that may be incomplete is the verdict of
every true history that contains the record whenever their verdicts agree, and a reported verdict
other than incomplete is the verdict of every such history. -/
theorem reported_verdict (r : Pilot) (obs : List Event) (f : Finding) :
    ((∀ hs, obs.Sublist hs → verdictOf { r with exchange := Paths.of hs }.findings = f) →
      reported r (Paths.of obs).code = f) ∧
    (reported r (Paths.of obs).code = f → f ≠ .incomplete →
      ∀ hs, obs.Sublist hs → verdictOf { r with exchange := Paths.of hs }.findings = f) :=
  reportedOf_verdict (verdicts r obs) f

/-- The joint verdicts of a pair under the pilot method over the true histories that contain the
pilot's record: that of paths word 1, and, for a record that shows no path, that of paths word
0. -/
theorem joint_verdicts (v : Visual) (r : Pilot) (obs : List Event) (f : Finding) :
    (∃ hs, obs.Sublist hs ∧ (Joint.ofPilot v { r with exchange := Paths.of hs }).verdict = f) ↔
      f = (Joint.ofPilot v { r with exchange := ⟨true, false⟩ }).verdict ∨
        ((Paths.of obs).controller = false ∧ (Paths.of obs).pilot = false ∧
          f = (Joint.ofPilot v { r with exchange := ⟨false, false⟩ }).verdict) := by
  simp only [ofPilot_verdict]
  exact completions_map (fun fs => verdictOf (v.findings ++ fs)) r obs f

/-- The reported joint verdict of a pair from the pilot's record that may be incomplete, with the
joint verdicts of the two tests: the joint verdict of every true history whenever those agree,
and a reported verdict other than incomplete is the joint verdict of every such history. -/
theorem joint_reported (v : Visual) (r : Pilot) (obs : List Event) (f : Finding) :
    ((∀ hs, obs.Sublist hs → (Joint.ofPilot v { r with exchange := Paths.of hs }).verdict = f) →
      reportedOf (Paths.of obs).code (Joint.ofPilot v { r with exchange := ⟨false, false⟩ }).verdict
        (Joint.ofPilot v { r with exchange := ⟨true, false⟩ }).verdict = f) ∧
    (reportedOf (Paths.of obs).code (Joint.ofPilot v { r with exchange := ⟨false, false⟩ }).verdict
        (Joint.ofPilot v { r with exchange := ⟨true, false⟩ }).verdict = f → f ≠ .incomplete →
      ∀ hs, obs.Sublist hs → (Joint.ofPilot v { r with exchange := Paths.of hs }).verdict = f) :=
  reportedOf_verdict (joint_verdicts v r obs) f

/-- `reportedWord` on the verdict words that the export's `pilot` calls and `joint` calls on the
two tests return is the code of `reportedOf` on their verdicts. -/
theorem reported_words (v : Visual) (r : Pilot) (w : UInt64) :
    reportedWord w (results { r with exchange := ⟨false, false⟩ }.findings).1
      (results { r with exchange := ⟨true, false⟩ }.findings).1 = (reported r w).code ∧
    reportedWord w (Joint.ofPilot v { r with exchange := ⟨false, false⟩ }).results.1
      (Joint.ofPilot v { r with exchange := ⟨true, false⟩ }).results.1 =
      (reportedOf w (Joint.ofPilot v { r with exchange := ⟨false, false⟩ }).verdict
        (Joint.ofPilot v { r with exchange := ⟨true, false⟩ }).verdict).code := by
  have word : ∀ f0 f1 : Finding, reportedWord w f0.code f1.code = (reportedOf w f0 f1).code := by
    intro f0 f1
    have : (f0.code != f1.code) = (f0 != f1) := by cases f0 <;> cases f1 <;> decide
    unfold reportedWord reportedOf
    rw [this]
    cases (w == 0 && (f0 != f1)) <;> rfl
  have first : ∀ fs : List Finding, (results fs).1 = (verdictOf fs).code := fun _ => rfl
  rw [first, first, joint_first, joint_first, word, word]
  exact ⟨rfl, rfl⟩

/-- A pilot's record after an accepted sequence, the events of its projection, when the caller
states that it may be incomplete: the pilot's paths word is the record's, and the verdict that
`reported` gives from it is that of every true history containing the record whenever they all
agree, and otherwise incomplete. -/
theorem accepted_record {ms : List Input} {h : Host} (run : (Host.empty 0).run ms = (h, []))
    {p : UInt64} (hp : p = 1 ∨ p = 2) (r : Pilot) :
    ∃ obs : List Event, obs.map Event.code = project h.encounter p ms ∧
      (h.slot p).paths = (Paths.of obs).code ∧ ∀ f : Finding,
        ((∀ hs, obs.Sublist hs → verdictOf { r with exchange := Paths.of hs }.findings = f) →
          reported r (h.slot p).paths = f) ∧
        (reported r (h.slot p).paths = f → f ≠ .incomplete →
          ∀ hs, obs.Sublist hs → verdictOf { r with exchange := Paths.of hs }.findings = f) := by
  obtain ⟨obs, hmap, hslot⟩ := (accepted run).2 p hp
  have hw : (h.slot p).paths = (Paths.of obs).code := by rw [hslot]
  refine ⟨obs, hmap, hw, fun f => ?_⟩
  rw [hw]
  exact reported_verdict r obs f

end Demos.ATC.Terminal.Trace
