module

public import Demos.ATC.TransferLane

@[expose] public section

/-! The word fold of the transfer agrees with the specification after every history: its apron
words are the apron host's words of the history's area observations (`board_run`), and its lane
words are the words of the lane model's state after the history's lane events, with each
proposal's clearances derived from the area observations before it (`lane_run`).  The remaining
theorems give the exact criterion of a selection (`granted_iff`, `selects_choice`,
`selects_iff`), the witness of every holder at its grant and the converse (`holder_witness`,
`holder_iff`), the persistence of a holder through every event other than its own verified exit at
its far end (`holds_kept`, `kept_words`), the exclusion of a conflicting grant (`exclusive`,
`no_selection_while_held`, `intervening_exit`), and the block of a sighting until a verified clear
(`sighting_blocks`). -/

namespace Demos.ATC.TransferLane

/-! ## Area evidence on words -/

theorem ready_iff (a : Apron.Airport) (h : List Apron.Fact) (p : Apron.Party) :
    Ready a h p ↔ Apron.Present h p .ramp ∧ ¬ Apron.Unresolved a h p .ramp ∧
      Apron.Authorized a h p .ramp ∧ ¬ Apron.Present h p .movement ∧
      Apron.Authorized a h p .movement :=
  ⟨fun r => ⟨r.onRamp, r.resolved, r.rampEvidence, r.offMovement, r.movementEntry⟩,
    fun ⟨a1, a2, a3, a4, a5⟩ => ⟨a1, a2, a3, a4, a5⟩⟩

/-- The apron host's words show a party ready exactly when it is `Ready`. -/
theorem readyWord_iff (a : Apron.Airport) (h : List Apron.Fact) (p : Apron.Party) :
    readyWord ((Apron.runWords a h).status p) ((Apron.runWords a h).cell p .ramp)
        ((Apron.runWords a h).findings (Apron.encodeAirport a) p .ramp)
        ((Apron.runWords a h).findings (Apron.encodeAirport a) p .movement) = true ↔
      Ready a h p := by
  have r1 : ((Apron.runWords a h).status p).present.ramp = 1 ↔ Apron.Present h p .ramp :=
    Apron.words_present a h p .ramp
  have r2 : ((Apron.runWords a h).cell p .ramp).unresolved = 0 ↔
      ¬ Apron.Unresolved a h p .ramp := Apron.unresolved_word a h p .ramp
  have r3 := Apron.words_clean a h p .ramp
  have r4 : ((Apron.runWords a h).status p).present.movement = 0 ↔
      ¬ Apron.Present h p .movement := Apron.present_word a h p .movement
  have r5 := Apron.words_clean a h p .movement
  simp only [readyWord, Bool.and_eq_true, beq_iff_eq]
  rw [r1, r2, r3, r4, r5, ready_iff]
  simp only [and_assoc]

theorem clearance_ready (a : Apron.Airport) (h : List Apron.Fact) (p : Apron.Party) :
    clearanceWord ((Apron.runWords a h).status p) ((Apron.runWords a h).cell p .ramp)
        ((Apron.runWords a h).findings (Apron.encodeAirport a) p .ramp)
        ((Apron.runWords a h).findings (Apron.encodeAirport a) p .movement) =
      (open Classical in if Ready a h p then Lane.Clearance.entry else .none).word := by
  unfold clearanceWord
  by_cases hr : Ready a h p
  · rw [ite_eq_left ((readyWord_iff a h p).mpr hr)]
    simp only [hr, ite_true]
    rfl
  · rw [ite_eq_right (fun x => hr ((readyWord_iff a h p).mp x))]
    simp only [hr, ite_false]
    rfl

/-- The request words that the host passes to the lane are the words of the derived request. -/
theorem requestWords_derive (a : Apron.Airport) (h : List Apron.Fact) (m : Movement) :
    requestWords (Apron.encodeAirport a) (Apron.runWords a h) m = (derive a h m).words := by
  unfold requestWords entryWords
  rw [clearance_ready]
  rfl

/-! ## The word fold against the projections -/

theorem board_run (a : Apron.Airport) : ∀ h : List Event,
    (run a h).board = Apron.runWords a (areaOf h)
  | [] => rfl
  | e :: h => by
    cases e <;> simp only [run, step, areaOf, Apron.runWords, board_run a h]

theorem choice_run (a : Apron.Airport) (h : List Event) (c : Lane.Clock) (q : List Movement) :
    choiceWords (Apron.encodeAirport a) (run a h).board c q =
      Lane.encodeChoice (Lane.select c (q.map (derive a (areaOf h)))) := by
  unfold choiceWords
  rw [board_run, show q.map (requestWords (Apron.encodeAirport a) (Apron.runWords a (areaOf h))) =
      (q.map (derive a (areaOf h))).map Lane.Request.words from by
    rw [List.map_map]
    exact List.map_congr_left fun m _ => requestWords_derive a _ m]
  rw [Lane.picks_select]

theorem lane_run (a : Apron.Airport) : ∀ h : List Event,
    (run a h).lane = Lane.encodeState (Lane.run (laneOf a h))
  | [] => rfl
  | e :: h => by
    cases e with
    | area f => exact lane_run a h
    | close =>
      show (Lane.event (run a h).lane ⟨0, 0, 0⟩).1 = _
      rw [lane_run a h, Lane.event_values _ (e := .close) rfl]
      rfl
    | reopen =>
      show (Lane.event (run a h).lane ⟨1, 0, 0⟩).1 = _
      rw [lane_run a h, Lane.event_values _ (e := .reopen) rfl]
      rfl
    | exit i s =>
      show (Lane.event (run a h).lane ⟨2, i, Lane.endWord s⟩).1 = _
      rw [lane_run a h, Lane.event_values _ (e := .exit i s) rfl]
      rfl
    | sight =>
      show (Lane.event (run a h).lane ⟨3, 0, 0⟩).1 = _
      rw [lane_run a h, Lane.event_values _ (e := .sight) rfl]
      rfl
    | clear =>
      show (Lane.event (run a h).lane ⟨4, 0, 0⟩).1 = _
      rw [lane_run a h, Lane.event_values _ (e := .clear) rfl]
      rfl
    | propose c q =>
      show (Lane.grant (run a h).lane (choiceWords _ (run a h).board c q)).1 = _
      rw [choice_run, lane_run a h, Lane.grant_values]
      rfl

/-- The reply of a proposal's grant call: 0 when the lane's state is free and the selection names
a movement, 11 when it is free and names none, and otherwise the lane's blocker code. -/
theorem propose_run (a : Apron.Airport) (h : List Event) (c : Lane.Clock) (q : List Movement) :
    proposeWords (Apron.encodeAirport a) (run a h) c q =
      (Lane.encodeState (Lane.run (laneOf a (.propose c q :: h))),
        if Lane.blocker (Lane.run (laneOf a h)) = .ok then
          (if (Lane.select c (q.map (derive a (areaOf h)))).id = 0 then 11 else 0)
        else (Lane.blocker (Lane.run (laneOf a h))).code) := by
  unfold proposeWords
  rw [choice_run, lane_run a h, Lane.grant_values]
  rfl

/-! ## Selection -/

theorem eligible_derive (a : Apron.Airport) (h : List Apron.Fact) (c : Lane.Clock)
    (m : Movement) : Lane.Eligible c (derive a h m) ↔ Qualifies a h c m := by
  have cl : (derive a h m).clearance = .entry ↔ Ready a h m.party := by
    unfold derive
    by_cases hr : Ready a h m.party <;> simp [hr]
  constructor
  · intro e
    exact ⟨cl.mp e.authorized, e.identified, e.located, e.vehicle, e.ranked, e.exit, e.fresh⟩
  · intro q
    exact ⟨q.identified, cl.mpr q.ready, q.located, q.vehicle, q.ranked, q.exit, q.fresh⟩

theorem firstQualified_cons (a : Apron.Airport) (h : List Apron.Fact) (c : Lane.Clock)
    (y : Movement) (q : List Movement) (m : Movement) :
    FirstQualified a h c (y :: q) m ↔
      (Qualifies a h c y ∧ m = y) ∨ (¬ Qualifies a h c y ∧ FirstQualified a h c q m) := by
  constructor
  · rintro ⟨pre, post, eq, qm, before⟩
    cases pre with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj eq
      exact .inl ⟨qm, rfl⟩
    | cons z pre =>
      obtain ⟨e, rest⟩ := List.cons.inj eq
      refine .inr ⟨?_, pre, post, rest, qm, fun w hw => before w (.tail _ hw)⟩
      rw [e]
      exact before z (.head _)
  · rintro (⟨qy, rfl⟩ | ⟨ny, pre, post, rfl, qm, before⟩)
    · exact ⟨[], q, rfl, qy, nofun⟩
    · refine ⟨y :: pre, post, rfl, qm, fun w hw => ?_⟩
      cases hw with
      | head => exact ny
      | tail _ hw => exact before w hw

/-- The first eligible derived request of a queue is the derived request of its first movement
that qualifies. -/
theorem first_derive (a : Apron.Airport) (h : List Apron.Fact) (c : Lane.Clock) :
    ∀ (q : List Movement) (x : Lane.Request),
      Lane.First c (q.map (derive a h)) x ↔ ∃ m, x = derive a h m ∧ FirstQualified a h c q m
  | [], x => by
    constructor
    · rintro ⟨pre, _, eq, _⟩
      cases pre <;> cases eq
    · rintro ⟨m, -, pre, _, eq, _⟩
      cases pre <;> cases eq
  | y :: q, x => by
    rw [List.map_cons, Lane.first_cons, eligible_derive, first_derive a h c q x]
    constructor
    · rintro (⟨qy, rfl⟩ | ⟨ny, m, rfl, fm⟩)
      · exact ⟨y, rfl, (firstQualified_cons a h c y q y).mpr (.inl ⟨qy, rfl⟩)⟩
      · exact ⟨m, rfl, (firstQualified_cons a h c y q m).mpr (.inr ⟨ny, fm⟩)⟩
    · rintro ⟨m, rfl, fm⟩
      rcases (firstQualified_cons a h c y q m).mp fm with ⟨qy, rfl⟩ | ⟨ny, fm⟩
      · exact .inl ⟨qy, rfl⟩
      · exact .inr ⟨ny, m, rfl, fm⟩

theorem firstQualified_unique {a : Apron.Airport} {h : List Apron.Fact} {c : Lane.Clock} :
    ∀ {q : List Movement} {m m' : Movement},
      FirstQualified a h c q m → FirstQualified a h c q m' → m = m'
  | [], _, _, ⟨pre, _, eq, _⟩, _ => by cases pre <;> cases eq
  | y :: q, m, m', fm, fm' => by
    rcases (firstQualified_cons a h c y q m).mp fm with ⟨qy, e⟩ | ⟨ny, fm⟩ <;>
      rcases (firstQualified_cons a h c y q m').mp fm' with ⟨qy', e'⟩ | ⟨ny', fm'⟩
    · rw [e, e']
    · exact absurd qy ny'
    · exact absurd qy' ny
    · exact firstQualified_unique fm fm'

theorem derive_choice (a : Apron.Airport) (h : List Apron.Fact) (m : Movement) :
    (derive a h m).choice = m.request.choice := rfl

theorem free_run (a : Apron.Airport) (h : List Event) :
    Lane.blocker (Lane.run (laneOf a h)) = .ok ↔ Lane.Free (laneOf a h) :=
  (Lane.run_represents _).free_iff

/-- A proposal's grant call returns 0 exactly when the proposal selects a movement. -/
theorem granted_iff (a : Apron.Airport) (h : List Event) (c : Lane.Clock) (q : List Movement) :
    (proposeWords (Apron.encodeAirport a) (run a h) c q).2 = 0 ↔ ∃ m, Selects a h c q m := by
  rw [propose_run]
  show (if Lane.blocker (Lane.run (laneOf a h)) = .ok then
      (if (Lane.select c (q.map (derive a (areaOf h)))).id = 0 then (11 : UInt64) else 0)
    else (Lane.blocker (Lane.run (laneOf a h))).code) = 0 ↔ _
  by_cases ok : Lane.blocker (Lane.run (laneOf a h)) = .ok
  · rw [ite_eq_left ok]
    have free := (free_run a h).mp ok
    rcases Lane.select_spec c (q.map (derive a (areaOf h))) with ⟨x, fx, eq⟩ | ⟨none, eq⟩
    · obtain ⟨m, rfl, fm⟩ := (first_derive a _ c q x).mp fx
      have nz : (Lane.select c (q.map (derive a (areaOf h)))).id ≠ 0 := by
        rw [eq]
        exact fm.choose_spec.choose_spec.2.1.identified
      rw [ite_eq_right nz]
      exact iff_of_true rfl ⟨m, free, fm⟩
    · rw [eq]
      show (if (0 : UInt64) = 0 then (11 : UInt64) else 0) = 0 ↔ _
      rw [ite_eq_left rfl]
      exact iff_of_false (by decide) fun ⟨m, _, fm⟩ =>
        none (derive a (areaOf h) m) ((first_derive a _ c q _).mpr ⟨m, rfl, fm⟩)
  · rw [ite_eq_right ok]
    refine iff_of_false (fun z => ok (Lane.code_zero.mp z)) fun ⟨_, free, _⟩ => ok ?_
    exact (free_run a h).mpr free

/-- The lane model's grant on the lane history is the transfer's selection: a request is
granted at a proposal exactly when the proposal selects a movement, and that request is the
movement's derived request. -/
theorem grants_iff (a : Apron.Airport) (h : List Event) (c : Lane.Clock) (q : List Movement)
    (x : Lane.Request) :
    Lane.Grants (laneOf a h) c (q.map (derive a (areaOf h))) x ↔
      ∃ m, x = derive a (areaOf h) m ∧ Selects a h c q m := by
  constructor
  · rintro ⟨free, fx⟩
    obtain ⟨m, rfl, fm⟩ := (first_derive a _ c q x).mp fx
    exact ⟨m, rfl, free, fm⟩
  · rintro ⟨m, rfl, free, fm⟩
    exact ⟨free, (first_derive a _ c q _).mpr ⟨m, rfl, fm⟩⟩

/-- A selection's movement is the one whose identity and end the final choice carries. -/
theorem selects_choice {a : Apron.Airport} {h : List Event} {c : Lane.Clock} {q : List Movement}
    {m : Movement} (sel : Selects a h c q m) :
    choiceWords (Apron.encodeAirport a) (run a h).board c q = Lane.encodeChoice m.request.choice
    := by
  rw [choice_run, Lane.select_first ((first_derive a _ c q _).mpr ⟨m, rfl, sel.2⟩),
    derive_choice]

theorem selects_unique {a : Apron.Airport} {h : List Event} {c : Lane.Clock} {q : List Movement}
    {m m' : Movement} (s : Selects a h c q m) (s' : Selects a h c q m') : m = m' :=
  firstQualified_unique s.2 s'.2

/-- The exact criterion of a selection: for a movement of a queue whose identities are distinct,
the proposal's grant call returns 0 with the final choice naming the movement exactly when the
proposal selects it. -/
theorem selects_iff (a : Apron.Airport) (h : List Event) (c : Lane.Clock) (q : List Movement)
    (m : Movement) (d : Distinct q) (mem : m ∈ q) :
    ((proposeWords (Apron.encodeAirport a) (run a h) c q).2 = 0 ∧
        choiceWords (Apron.encodeAirport a) (run a h).board c q =
          Lane.encodeChoice m.request.choice) ↔
      Selects a h c q m := by
  constructor
  · rintro ⟨g, ch⟩
    obtain ⟨m', sel⟩ := (granted_iff a h c q).mp g
    rw [selects_choice sel] at ch
    have same : m'.request.id = m.request.id := by
      have := congrArg Lane.ChoiceWords.id ch
      exact this
    have mem' : m' ∈ q := by
      obtain ⟨pre, post, rfl, _⟩ := sel.2
      exact List.mem_append_right _ (.head _)
    have : m' = m := by
      unfold Distinct at d
      exact List.inj_on_of_nodup_map d mem' mem same
    exact this ▸ sel
  · intro sel
    exact ⟨(granted_iff a h c q).mpr ⟨m, sel⟩, selects_choice sel⟩

/-! ## Holders -/

/-- The lane history of later events: the lane events that they add, whose exits are the exits
among them and which hold a verified clear exactly when the later events do. -/
theorem laneOf_append (a : Apron.Airport) :
    ∀ newer older : List Event, ∃ L, laneOf a (newer ++ older) = L ++ laneOf a older ∧
      (∀ i s, Lane.Event.exit i s ∈ L ↔ Event.exit i s ∈ newer) ∧
      (Lane.Event.clear ∈ L ↔ Event.clear ∈ newer)
  | [], older => ⟨[], rfl, by simp, by simp⟩
  | e :: newer, older => by
    obtain ⟨L, eq, ex, cl⟩ := laneOf_append a newer older
    cases e with
    | area f => exact ⟨L, eq, by simp [ex], by simp [cl]⟩
    | close => exact ⟨.close :: L, by simp [laneOf, eq], by simp [ex], by simp [cl]⟩
    | reopen => exact ⟨.reopen :: L, by simp [laneOf, eq], by simp [ex], by simp [cl]⟩
    | exit j t => exact ⟨.exit j t :: L, by simp [laneOf, eq], by simp [ex], by simp [cl]⟩
    | sight => exact ⟨.sight :: L, by simp [laneOf, eq], by simp [ex], by simp [cl]⟩
    | clear => exact ⟨.clear :: L, by simp [laneOf, eq], by simp [ex], by simp⟩
    | propose c q =>
      exact ⟨.propose c (q.map (derive a (areaOf (newer ++ older)))) :: L,
        by simp [laneOf, eq], by simp [ex], by simp [cl]⟩

/-- A proposal of the lane history comes from a proposal of the transfer history, with its
requests derived on the apron history before it. -/
theorem laneOf_split (a : Apron.Airport) (c : Lane.Clock) (q' : List Lane.Request) :
    ∀ (h : List Event) (newer' older' : List Lane.Event),
      laneOf a h = newer' ++ .propose c q' :: older' →
      ∃ newer q older, h = newer ++ .propose c q :: older ∧
        q' = q.map (derive a (areaOf older)) ∧ older' = laneOf a older ∧
        ∀ i s, Lane.Event.exit i s ∈ newer' ↔ Event.exit i s ∈ newer
  | [], newer', _, eq => by cases newer' <;> cases eq
  | e :: h, newer', older', eq => by
    cases e with
    | area f =>
      obtain ⟨newer, q, older, rfl, hq, ho, ex⟩ := laneOf_split a c q' h newer' older' eq
      exact ⟨.area f :: newer, q, older, rfl, hq, ho, by simp [ex]⟩
    | close =>
      have eq' : Lane.Event.close :: laneOf a h = newer' ++ .propose c q' :: older' := eq
      cases newer' with
      | nil => cases eq'
      | cons z n =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq'
        obtain ⟨newer, q, older, rfl, hq, ho, ex⟩ := laneOf_split a c q' h n older' rest
        exact ⟨.close :: newer, q, older, rfl, hq, ho, by simp [ex]⟩
    | reopen =>
      have eq' : Lane.Event.reopen :: laneOf a h = newer' ++ .propose c q' :: older' := eq
      cases newer' with
      | nil => cases eq'
      | cons z n =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq'
        obtain ⟨newer, q, older, rfl, hq, ho, ex⟩ := laneOf_split a c q' h n older' rest
        exact ⟨.reopen :: newer, q, older, rfl, hq, ho, by simp [ex]⟩
    | sight =>
      have eq' : Lane.Event.sight :: laneOf a h = newer' ++ .propose c q' :: older' := eq
      cases newer' with
      | nil => cases eq'
      | cons z n =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq'
        obtain ⟨newer, q, older, rfl, hq, ho, ex⟩ := laneOf_split a c q' h n older' rest
        exact ⟨.sight :: newer, q, older, rfl, hq, ho, by simp [ex]⟩
    | clear =>
      have eq' : Lane.Event.clear :: laneOf a h = newer' ++ .propose c q' :: older' := eq
      cases newer' with
      | nil => cases eq'
      | cons z n =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq'
        obtain ⟨newer, q, older, rfl, hq, ho, ex⟩ := laneOf_split a c q' h n older' rest
        exact ⟨.clear :: newer, q, older, rfl, hq, ho, by simp [ex]⟩
    | exit j t =>
      have eq' : Lane.Event.exit j t :: laneOf a h = newer' ++ .propose c q' :: older' := eq
      cases newer' with
      | nil => cases eq'
      | cons z n =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq'
        obtain ⟨newer, q, older, rfl, hq, ho, ex⟩ := laneOf_split a c q' h n older' rest
        exact ⟨.exit j t :: newer, q, older, rfl, hq, ho, by simp [ex]⟩
    | propose c₀ q₀ =>
      have eq' : Lane.Event.propose c₀ (q₀.map (derive a (areaOf h))) :: laneOf a h =
          newer' ++ .propose c q' :: older' := eq
      cases newer' with
      | nil =>
        obtain ⟨e1, rfl⟩ := List.cons.inj eq'
        obtain ⟨rfl, rfl⟩ := Lane.Event.propose.inj e1
        exact ⟨[], q₀, h, rfl, rfl, rfl, by simp⟩
      | cons z n =>
        obtain ⟨rfl, rest⟩ := List.cons.inj eq'
        obtain ⟨newer, q, older, rfl, hq, ho, ex⟩ := laneOf_split a c q' h n older' rest
        exact ⟨.propose c₀ q₀ :: newer, q, older, rfl, hq, ho, by simp [ex]⟩

/-- Every holder of the segment has its witness at the time of its grant: a proposal of the
transfer history selected its movement, whose party was then `Ready` and first to qualify in the
queue, on a free segment, and no later event of the history is its verified exit at its far end.
-/
theorem holder_witness (a : Apron.Airport) (h : List Event) (x : Lane.Request)
    (hx : Lane.Holds (laneOf a h) x) :
    ∃ newer c q older m, h = newer ++ .propose c q :: older ∧ Selects a older c q m ∧
      x = derive a (areaOf older) m ∧ Event.exit x.id x.side.other ∉ newer := by
  obtain ⟨newer', c, q', older', eq, g, live⟩ := (Lane.holds_iff _ x).mp hx
  obtain ⟨newer, q, older, rfl, rfl, rfl, ex⟩ := laneOf_split a c q' h newer' older' eq
  obtain ⟨m, rfl, fm⟩ := (first_derive a _ c q x).mp g.2
  exact ⟨newer, c, q, older, m, rfl, ⟨g.1, fm⟩, rfl,
    fun mem => live _ ((ex _ _).mpr mem) rfl⟩

/-- The holder's words after a history name the movement of a witness. -/
theorem holder_words (a : Apron.Airport) (h : List Event) (held : (run a h).lane.holder ≠ 0) :
    ∃ newer c q older m, h = newer ++ .propose c q :: older ∧ Selects a older c q m ∧
      (run a h).lane.holder = m.request.id ∧
      (run a h).lane.side = Lane.endWord m.request.side ∧
      Event.exit m.request.id m.request.side.other ∉ newer ∧
      Lane.Holds (laneOf a h) (derive a (areaOf older) m) := by
  have rep := Lane.run_represents (laneOf a h)
  rw [lane_run] at held ⊢
  obtain ⟨x, hx⟩ : ∃ x, Lane.Holds (laneOf a h) x :=
    Classical.byContradiction fun none => held (rep.free.mpr fun x hx => none ⟨x, hx⟩)
  obtain ⟨newer, c, q, older, m, eq, sel, rfl, no⟩ := holder_witness a h x hx
  obtain ⟨hi, hs⟩ := rep.holder _ hx
  refine ⟨newer, c, q, older, m, eq, sel, hi, ?_, no, hx⟩
  show Lane.endWord (Lane.run (laneOf a h)).side = _
  rw [hs]
  rfl

/-- A holder keeps the segment through every later event other than its own verified exit at its
far end: no area observation, among them a loss or a restoration of evidence or a contradicting
report, and no other lane event, among them an exit of another movement or at the near end, frees
it. -/
theorem holds_kept (a : Apron.Airport) (h newer : List Event) (x : Lane.Request)
    (hx : Lane.Holds (laneOf a h) x) (no : Event.exit x.id x.side.other ∉ newer) :
    Lane.Holds (laneOf a (newer ++ h)) x := by
  obtain ⟨L, eq, ex, _⟩ := laneOf_append a newer h
  rw [eq]
  exact Lane.holds_append hx fun e mem r => no ((ex _ _).mp (r ▸ mem))

/-- A selection holds the segment until its movement's verified exit at its far end. -/
theorem selected_holds (a : Apron.Airport) {newer older : List Event} {c : Lane.Clock}
    {q : List Movement} {m : Movement} (sel : Selects a older c q m)
    (no : Event.exit m.request.id m.request.side.other ∉ newer) :
    Lane.Holds (laneOf a (newer ++ .propose c q :: older)) (derive a (areaOf older) m) := by
  have g : Lane.Grants (laneOf a older) c (q.map (derive a (areaOf older)))
      (derive a (areaOf older) m) := (grants_iff a older c q _).mpr ⟨m, rfl, sel⟩
  have hx : Lane.Holds (laneOf a (.propose c q :: older)) (derive a (areaOf older) m) :=
    (Lane.holds_cons _ (laneOf a older) _).mpr (.inl ⟨c, _, rfl, g⟩)
  exact holds_kept a _ newer _ hx no

/-- The holders of the segment are exactly the derived requests of selections that no later
event of the history ends by the movement's verified exit at its far end. -/
theorem holder_iff (a : Apron.Airport) (h : List Event) (x : Lane.Request) :
    Lane.Holds (laneOf a h) x ↔
      ∃ newer c q older m, h = newer ++ .propose c q :: older ∧ Selects a older c q m ∧
        x = derive a (areaOf older) m ∧ Event.exit x.id x.side.other ∉ newer := by
  constructor
  · exact holder_witness a h x
  · rintro ⟨newer, c, q, older, m, rfl, sel, rfl, no⟩
    exact selected_holds a sel no

/-- On words: the holder's identity and end stay as they are through every later event other than
the holder's verified exit at its far end. -/
theorem kept_words (a : Apron.Airport) (h newer : List Event)
    (held : (run a h).lane.holder ≠ 0)
    (no : Event.exit (run a h).lane.holder (Lane.endOf (run a h).lane.side).other ∉ newer) :
    (run a (newer ++ h)).lane.holder = (run a h).lane.holder ∧
      (run a (newer ++ h)).lane.side = (run a h).lane.side := by
  obtain ⟨_, _, _, older, m, _, _, hi, hs, _, hx⟩ := holder_words a h held
  have side : Lane.endOf (run a h).lane.side = m.request.side := by
    rw [hs, Lane.endOf_word]
  rw [hi, side] at no
  have kept := holds_kept a h newer _ hx no
  have rep := (Lane.run_represents (laneOf a (newer ++ h))).holder _ kept
  rw [lane_run, lane_run]
  rw [lane_run] at hi hs
  refine ⟨?_, ?_⟩
  · show (Lane.run (laneOf a (newer ++ h))).holder = (Lane.run (laneOf a h)).holder
    rw [rep.1]
    exact hi.symm
  · show Lane.endWord (Lane.run (laneOf a (newer ++ h))).side =
      Lane.endWord (Lane.run (laneOf a h)).side
    rw [rep.2]
    exact hs.symm

/-! ## Exclusion -/

/-- At most one movement holds the segment. -/
theorem exclusive (a : Apron.Airport) (h : List Event) {x y : Lane.Request}
    (hx : Lane.Holds (laneOf a h) x) (hy : Lane.Holds (laneOf a h) y) : x = y :=
  Lane.exclusive hx hy

/-- No proposal selects a movement while the segment is held. -/
theorem no_selection_while_held (a : Apron.Airport) (h : List Event) {x : Lane.Request}
    (hx : Lane.Holds (laneOf a h) x) (c : Lane.Clock) (q : List Movement) (m : Movement) :
    ¬ Selects a h c q m :=
  fun sel => sel.1.2.2 x hx

/-- Between two selections, the verified exit of the first movement at its far end occurs. -/
theorem intervening_exit (a : Apron.Airport) {between older : List Event} {c₁ c₂ : Lane.Clock}
    {q₁ q₂ : List Movement} {m₁ m₂ : Movement} (first : Selects a older c₁ q₁ m₁)
    (second : Selects a (between ++ .propose c₁ q₁ :: older) c₂ q₂ m₂) :
    Event.exit m₁.request.id m₁.request.side.other ∈ between := by
  obtain ⟨L, eq, ex, _⟩ := laneOf_append a between (.propose c₁ q₁ :: older)
  have g : Lane.Grants (laneOf a older) c₁ (q₁.map (derive a (areaOf older)))
      (derive a (areaOf older) m₁) :=
    ⟨first.1, (first_derive a _ c₁ q₁ _).mpr ⟨m₁, rfl, first.2⟩⟩
  have free := second.1
  rw [eq] at free
  have g₂ : Lane.Grants (L ++ .propose c₁ (q₁.map (derive a (areaOf older))) :: laneOf a older)
      c₂ (q₂.map (derive a (areaOf (between ++ .propose c₁ q₁ :: older))))
      (derive a _ m₂) :=
    ⟨free, (first_derive a _ c₂ q₂ _).mpr ⟨m₂, rfl, second.2⟩⟩
  obtain ⟨e, mem, r⟩ := Lane.intervening_release g g₂
  exact (ex _ _).mp (r ▸ mem)

/-- After a sighting, no proposal selects a movement until a later event of the history is a
verified clear of the segment. -/
theorem sighting_blocks (a : Apron.Airport) {newer older : List Event}
    (absent : Event.clear ∉ newer) (c : Lane.Clock) (q : List Movement) (m : Movement) :
    ¬ Selects a (newer ++ .sight :: older) c q m := by
  obtain ⟨L, eq, _, cl⟩ := laneOf_append a newer (.sight :: older)
  intro sel
  have free := sel.1
  rw [eq] at free
  exact free.2.1 ⟨L, laneOf a older, rfl, fun mem => absent (cl.mp mem)⟩

/-! ## Independence of the two models -/

/-- An area observation changes no lane word: no apron fact clears, sights, frees, or grants the
segment. -/
theorem area_lane (a : Apron.Airport) (h : List Event) (f : Apron.Fact) :
    (run a (.area f :: h)).lane = (run a h).lane ∧ laneOf a (.area f :: h) = laneOf a h :=
  ⟨rfl, rfl⟩

/-- The apron words are those of the history's area observations alone: every observation is
recorded, an entry without authority among them, whatever the segment's decisions. -/
theorem board_area (a : Apron.Airport) (h : List Event) (p : Apron.Party) (pl : Apron.Place) :
    (((run a h).board.status p).present.at pl = 1 ↔ Apron.Present (areaOf h) p pl) ∧
      (((run a h).board.cell p pl).unresolved = 1 ↔ Apron.Unresolved a (areaOf h) p pl) := by
  rw [board_run]
  exact ⟨Apron.words_present a _ p pl, Apron.words_unresolved a _ p pl⟩

end Demos.ATC.TransferLane
