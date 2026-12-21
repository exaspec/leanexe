module

public import Demos.ATC.Lane

@[expose] public section

/-! The executable decision agrees with the specification over every history.  `run_represents`
relates the state after a history to the specification's facts, and `decide_iff` states that a
proposal grants exactly the first eligible request of its list on a free segment, with that
request's identity and end.  The remaining theorems state the specification's guarantees:
one holder at a time, release only by the holder's verified exit, and no effect of closures,
reopenings, or sightings on the holder. -/

namespace Demos.ATC.Lane

variable {c : Clock} {q : List Request} {x y : Request} {e : Event} {h : List Event} {s : State}

/-! ## Requests and selection -/

theorem fresh_iff (c : Clock) (x : Request) :
    (x.asOf ≤ c.now ∧ c.now - x.asOf ≤ c.limit) ↔ x.Fresh c := by
  constructor
  · rintro ⟨le, age⟩
    refine ⟨UInt64.le_iff_toNat_le.mp le, ?_⟩
    have := UInt64.le_iff_toNat_le.mp age
    rwa [UInt64.toNat_sub_of_le _ _ le] at this
  · rintro ⟨le, age⟩
    have le' : x.asOf ≤ c.now := UInt64.le_iff_toNat_le.mpr le
    refine ⟨le', UInt64.le_iff_toNat_le.mpr ?_⟩
    rwa [UInt64.toNat_sub_of_le _ _ le']

theorem reason_ok (c : Clock) (x : Request) : reason c x = .ok ↔ Eligible c x := by
  have conj : Eligible c x ↔ x.id ≠ 0 ∧ x.clearance = .entry ∧ x.located = true ∧
      x.vehicle = true ∧ x.ranked = true ∧ x.exit = .free ∧
      (x.asOf ≤ c.now ∧ c.now - x.asOf ≤ c.limit) :=
    ⟨fun e => ⟨e.1, e.2, e.3, e.4, e.5, e.6, (fresh_iff c x).mpr e.7⟩,
     fun ⟨i, a, l, v, r, e, f⟩ => ⟨i, a, l, v, r, e, (fresh_iff c x).mp f⟩⟩
  rw [conj]
  unfold reason
  repeat' split
  all_goals simp_all

/-- The condition that a failure code names. -/
def Reason.Explains (c : Clock) (x : Request) : Reason → Prop
  | .identity => x.id = 0
  | .clearance => x.clearance ≠ .entry
  | .position => x.located = false
  | .vehicle => x.vehicle = false
  | .priority => x.ranked = false
  | .exit => x.exit ≠ .free
  | .stale => ¬ x.Fresh c
  | _ => False

/-- A refusal of a request names a condition that the request fails. -/
theorem reason_explains (c : Clock) (x : Request) (no : reason c x ≠ .ok) :
    (reason c x).Explains c x := by
  revert no
  unfold reason
  repeat' split
  all_goals simp_all [Reason.Explains, ← fresh_iff]

theorem first_cons :
    First c (y :: q) x ↔ (Eligible c y ∧ x = y) ∨ (¬ Eligible c y ∧ First c q x) := by
  constructor
  · rintro ⟨pre, post, eq, ex, before⟩
    cases pre with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj eq
      exact .inl ⟨ex, rfl⟩
    | cons z pre =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact .inr ⟨before _ (.head _), pre, post, rest, ex, fun w m => before w (.tail _ m)⟩
  · rintro (⟨ey, rfl⟩ | ⟨ny, pre, post, rfl, ex, before⟩)
    · exact ⟨[], q, rfl, ey, nofun⟩
    · refine ⟨y :: pre, post, rfl, ex, fun w m => ?_⟩
      cases m with
      | head => exact ny
      | tail _ m => exact before w m

theorem first_unique : ∀ {q : List Request}, First c q x → First c q y → x = y
  | [], ⟨pre, _, eq, _⟩, _ => by cases pre <;> cases eq
  | z :: q, fx, fy => by
    rcases first_cons.mp fx with ⟨_, rfl⟩ | ⟨nz, fx⟩ <;>
      rcases first_cons.mp fy with ⟨ez, rfl⟩ | ⟨_, fy⟩
    · rfl
    · exact absurd ‹Eligible c x› ‹¬ Eligible c x›
    · exact absurd ez nz
    · exact first_unique fx fy

theorem first_of_mem : ∀ {q : List Request}, x ∈ q → Eligible c x → ∃ y, First c q y
  | z :: q, m, ex => by
    by_cases ez : Eligible c z
    · exact ⟨z, first_cons.mpr (.inl ⟨ez, rfl⟩)⟩
    · cases m with
      | head => exact absurd ex ez
      | tail _ m =>
        obtain ⟨y, fy⟩ := first_of_mem m ex
        exact ⟨y, first_cons.mpr (.inr ⟨ez, fy⟩)⟩

theorem first_mem (f : First c q x) : x ∈ q ∧ Eligible c x := by
  obtain ⟨pre, post, rfl, ex, _⟩ := f
  exact ⟨List.mem_append_right _ (.head _), ex⟩

theorem pick_kept (c : Clock) :
    ∀ (q : List Request) (ch : Choice), ch.id ≠ 0 → q.foldl (pick c) ch = ch
  | [], _, _ => rfl
  | x :: q, ch, ne => by
    rw [List.foldl_cons, show pick c ch x = ch from ite_eq_right ne]
    exact pick_kept c q ch ne

theorem select_cons (c : Clock) (x : Request) (q : List Request) :
    select c (x :: q) = if reason c x = .ok then x.choice else select c q := by
  unfold select
  rw [List.foldl_cons]
  by_cases ok : reason c x = .ok
  · rw [ite_eq_left ok]
    have pk : pick c .none x = x.choice := by
      unfold pick
      rw [ite_eq_left (show Choice.none.id = 0 from rfl), ite_eq_left ok]
    rw [pk]
    exact pick_kept c q x.choice ((reason_ok c x).mp ok).identified
  · rw [ite_eq_right ok]
    have pk : pick c .none x = .none := by
      unfold pick
      rw [ite_eq_left (show Choice.none.id = 0 from rfl), ite_eq_right ok]
    rw [pk]

/-- The fold returns the first eligible request's identity and end, or no choice. -/
theorem select_spec (c : Clock) :
    ∀ q : List Request, (∃ x, First c q x ∧ select c q = x.choice) ∨
      ((∀ x, ¬ First c q x) ∧ select c q = .none)
  | [] => .inr ⟨fun _ ⟨pre, _, eq, _⟩ => (by cases pre <;> cases eq), rfl⟩
  | y :: q => by
    rw [select_cons]
    by_cases ok : reason c y = .ok
    · rw [ite_eq_left ok]
      exact .inl ⟨y, first_cons.mpr (.inl ⟨(reason_ok c y).mp ok, rfl⟩), rfl⟩
    · rw [ite_eq_right ok]
      have ny : ¬ Eligible c y := fun e => ok ((reason_ok c y).mpr e)
      rcases select_spec c q with ⟨x, fx, eq⟩ | ⟨none, eq⟩
      · exact .inl ⟨x, first_cons.mpr (.inr ⟨ny, fx⟩), eq⟩
      · refine .inr ⟨fun x fx => ?_, eq⟩
        rcases first_cons.mp fx with ⟨ey, _⟩ | ⟨_, fx⟩
        · exact ny ey
        · exact none x fx

theorem select_first (f : First c q x) : select c q = x.choice := by
  rcases select_spec c q with ⟨y, fy, eq⟩ | ⟨none, _⟩
  · rw [eq, first_unique fy f]
  · exact absurd f (none x)

theorem select_some (ne : (select c q).id ≠ 0) : ∃ x, First c q x ∧ select c q = x.choice := by
  rcases select_spec c q with found | ⟨_, eq⟩
  · exact found
  · exact absurd (by rw [eq]; rfl) ne

/-- A list without repeated entries keeps its first eligible request when entries other than that
request are omitted. -/
theorem first_sublist {q' : List Request} (sub : q'.Sublist q) (nd : q.Nodup) (f : First c q x)
    (m : x ∈ q') : First c q' x := by
  induction sub with
  | slnil => cases m
  | cons a sub ih =>
    rcases first_cons.mp f with ⟨_, rfl⟩ | ⟨_, f⟩
    · exact absurd (sub.subset m) (List.nodup_cons.mp nd).1
    · exact ih (List.nodup_cons.mp nd).2 f m
  | cons_cons a sub ih =>
    rcases first_cons.mp f with ⟨ea, rfl⟩ | ⟨na, f⟩
    · exact first_cons.mpr (.inl ⟨ea, rfl⟩)
    · cases m with
      | head => exact absurd (first_mem f).2 na
      | tail _ m => exact first_cons.mpr (.inr ⟨na, ih (List.nodup_cons.mp nd).2 f m⟩)

/-- For a list without repeated entries, omitting entries other than its first eligible request
leaves the selection unchanged. -/
theorem select_sublist {q' : List Request} (sub : q'.Sublist q) (nd : q.Nodup) (f : First c q x)
    (m : x ∈ q') : select c q' = select c q := by
  rw [select_first f, select_first (first_sublist sub nd f m)]

/-! ## The specification -/

theorem since_cons (a b e : Event) (h : List Event) :
    Since a b (e :: h) ↔ e = a ∨ (e ≠ b ∧ Since a b h) := by
  constructor
  · rintro ⟨newer, older, eq, absent⟩
    cases newer with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj eq
      exact .inl rfl
    | cons z newer =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact .inr ⟨by rintro rfl; exact absent (.head _), newer, older, rest,
        fun m => absent (.tail _ m)⟩
  · rintro (rfl | ⟨ne, newer, older, rfl, absent⟩)
    · exact ⟨[], h, rfl, nofun⟩
    · refine ⟨e :: newer, older, rfl, fun m => ?_⟩
      cases m with
      | head => exact ne rfl
      | tail _ m => exact absent m

theorem since_nil (a b : Event) : ¬ Since a b [] := by
  rintro ⟨newer, older, eq, _⟩
  cases newer <;> cases eq

theorem holds_cons (e : Event) (h : List Event) (x : Request) :
    Holds (e :: h) x ↔ (∃ c q, e = .propose c q ∧ Grants h c q x) ∨ (Holds h x ∧ ¬ Releases x e) :=
  .rfl

theorem holds_id : ∀ {h : List Event}, Holds h x → x.id ≠ 0
  | [], hx => hx.elim
  | e :: h, hx => by
    rcases (holds_cons e h x).mp hx with ⟨_, _, _, _, f⟩ | ⟨hx, _⟩
    · exact (first_mem f).2.identified
    · exact holds_id hx

/-- At most one request holds the segment, so no two movements in opposite directions hold it. -/
theorem exclusive : ∀ {h : List Event}, Holds h x → Holds h y → x = y
  | [], hx, _ => hx.elim
  | e :: h, hx, hy => by
    rcases (holds_cons e h x).mp hx with ⟨c, q, rfl, free, fx⟩ | ⟨hx, _⟩ <;>
      rcases (holds_cons _ h y).mp hy with ⟨c', q', eq, free', fy⟩ | ⟨hy, _⟩
    · cases eq
      exact first_unique fx fy
    · exact (free.2.2 y hy).elim
    · exact (free'.2.2 x hx).elim
    · exact exclusive hx hy

theorem keeps (hx : Holds h x) (no : ¬ Releases x e) : Holds (e :: h) x :=
  (holds_cons e h x).mpr (.inr ⟨hx, no⟩)

theorem holds_append (hx : Holds h x) :
    ∀ {newer : List Event}, (∀ e ∈ newer, ¬ Releases x e) → Holds (newer ++ h) x
  | [], _ => hx
  | e :: _, no => keeps (holds_append hx fun e' m => no e' (.tail _ m)) (no e (.head _))

/-- The holder is the request of a grant that no later verified exit of it ended. -/
theorem holds_iff (h : List Event) (x : Request) :
    Holds h x ↔ ∃ newer c q older, h = newer ++ .propose c q :: older ∧ Grants older c q x ∧
      ∀ e ∈ newer, ¬ Releases x e := by
  constructor
  · intro hx
    induction h with
    | nil => exact hx.elim
    | cons e h ih =>
      rcases (holds_cons e h x).mp hx with ⟨c, q, rfl, g⟩ | ⟨hx, no⟩
      · exact ⟨[], c, q, h, rfl, g, nofun⟩
      · obtain ⟨newer, c, q, older, rfl, g, live⟩ := ih hx
        refine ⟨e :: newer, c, q, older, rfl, g, fun e' m => ?_⟩
        cases m with
        | head => exact no
        | tail _ m => exact live e' m
  · rintro ⟨newer, c, q, older, rfl, g, live⟩
    exact holds_append ((holds_cons _ older x).mpr (.inl ⟨c, q, rfl, g⟩)) live

/-- Only the verified exit of the holder at its far end ends its hold. -/
theorem released (hx : Holds h x) (gone : ¬ Holds (e :: h) x) : Releases x e :=
  Classical.byContradiction fun no => gone (keeps hx no)

theorem close_keeps : Holds (.close :: h) x ↔ Holds h x := by
  simp [holds_cons, Releases]

theorem reopen_keeps : Holds (.reopen :: h) x ↔ Holds h x := by
  simp [holds_cons, Releases]

/-- A sighting neither creates nor ends a hold. -/
theorem sight_keeps : Holds (.sight :: h) x ↔ Holds h x := by
  simp [holds_cons, Releases]

/-- No proposal grants the segment after a sighting until the segment is verified clear. -/
theorem sighting_blocks {newer older : List Event} (absent : Event.clear ∉ newer) :
    ¬ Grants (newer ++ .sight :: older) c q x :=
  fun g => g.1.2.1 ⟨newer, older, rfl, absent⟩

/-- Between two grants, the first holder's verified exit occurs, whatever the directions. -/
theorem intervening_release {between older : List Event} {c₁ c₂ : Clock}
    {q₁ q₂ : List Request} (first : Grants older c₁ q₁ x)
    (second : Grants (between ++ .propose c₁ q₁ :: older) c₂ q₂ y) :
    ∃ e ∈ between, Releases x e :=
  Classical.byContradiction fun absent =>
    second.1.2.2 x (holds_append ((holds_cons _ older x).mpr (.inl ⟨c₁, q₁, rfl, first⟩))
      fun e m r => absent ⟨e, m, r⟩)

theorem granted_cons (e : Event) (h : List Event) (y : Request) :
    Granted (e :: h) y ↔ (∃ c q, e = .propose c q ∧ Grants h c q y) ∨ Granted h y := by
  constructor
  · rintro ⟨newer, c, q, older, eq, g⟩
    cases newer with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inl ⟨c, q, rfl, g⟩
    | cons z newer =>
      obtain ⟨rfl, rest⟩ := List.cons.inj eq
      exact .inr ⟨newer, c, q, older, rest, g⟩
  · rintro (⟨c, q, rfl, g⟩ | ⟨newer, c, q, older, rfl, g⟩)
    · exact ⟨[], c, q, h, rfl, g⟩
    · exact ⟨e :: newer, c, q, older, rfl, g⟩

theorem unique_cons (e : Event) (h : List Event) :
    Unique (e :: h) ↔ Unique h ∧
      ∀ c q x, e = .propose c q → Grants h c q x → ∀ y, Granted h y → y.id ≠ x.id := by
  constructor
  · intro u
    exact ⟨fun newer c q older x eq => u (e :: newer) c q older x (by rw [eq]; rfl),
      fun c q x eq => u [] c q h x (by rw [eq]; rfl)⟩
  · rintro ⟨u, top⟩ newer c q older x eq
    cases newer with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact top c q x rfl
    | cons z newer => exact u newer c q older x (List.cons.inj eq).2

/-- With identities that no two grants share, the holder's identity names only its own grant. -/
theorem granted_holder : ∀ {h : List Event}, Unique h → Holds h x → Granted h y →
    y.id = x.id → y = x
  | [], _, hx, _, _ => hx.elim
  | e :: h, u, hx, gy, same => by
    obtain ⟨u, top⟩ := (unique_cons e h).mp u
    rcases (holds_cons e h x).mp hx with ⟨c, q, rfl, gx⟩ | ⟨hx, _⟩ <;>
      rcases (granted_cons _ h y).mp gy with ⟨c', q', eq, g⟩ | gy
    · cases eq
      exact first_unique g.2 gx.2
    · exact absurd same (top c q x rfl gx y gy)
    · exact absurd hx (g.1.2.2 x)
    · exact granted_holder u hx gy same

/-- The exit evidence of an earlier movement, repeated, does not end a later hold. -/
theorem old_release (u : Unique h) (hx : Holds h x) (hy : Granted h y) (other : y ≠ x)
    (r : Releases y e) : Holds (e :: h) x :=
  keeps hx fun rx => by
    rw [Releases] at r rx
    rw [r] at rx
    exact other (granted_holder u hx hy (Event.exit.inj rx).1)

/-! ## The executable state -/

theorem false_iff_of {b : Bool} {p : Prop} (h : b = true ↔ ¬ p) : b = false ↔ p := by
  cases b
  · exact iff_of_true rfl (Classical.byContradiction fun np => nomatch h.mpr np)
  · exact iff_of_false nofun (h.mp rfl)

theorem false_iff_not {b : Bool} {p : Prop} (h : b = true ↔ p) : b = false ↔ ¬ p := by
  cases b
  · exact iff_of_true rfl fun hp => nomatch h.mpr hp
  · exact iff_of_false nofun fun np => np (h.mp rfl)

/-- The state agrees with the specification's facts about the history. -/
structure Represents (s : State) (h : List Event) : Prop where
  closed : s.closed = true ↔ ¬ Opened h
  intruded : s.intruded = true ↔ Intruded h
  holder : ∀ x, Holds h x → s.holder = x.id ∧ s.side = x.side
  free : s.holder = 0 ↔ ∀ x, ¬ Holds h x

theorem blocker_ok_iff (s : State) :
    blocker s = .ok ↔ s.closed = false ∧ s.intruded = false ∧ s.holder = 0 := by
  unfold blocker
  cases s.closed <;> cases s.intruded <;> by_cases z : s.holder = 0 <;> simp [z]

theorem Represents.free_iff (rep : Represents s h) : blocker s = .ok ↔ Free h := by
  rw [blocker_ok_iff, Free, ← rep.free]
  have o : s.closed = false ↔ Opened h := false_iff_of rep.closed
  have i : s.intruded = false ↔ ¬ Intruded h := false_iff_not rep.intruded
  rw [o, i]

theorem blocker_closed (rep : Represents s h) : blocker s = .closed ↔ ¬ Opened h := by
  rw [← rep.closed]
  unfold blocker
  cases s.closed <;> cases s.intruded <;> by_cases z : s.holder = 0 <;> simp [z]

theorem blocker_intruded (rep : Represents s h) :
    blocker s = .intruded ↔ Opened h ∧ Intruded h := by
  have o : s.closed = false ↔ Opened h := false_iff_of rep.closed
  rw [← o, ← rep.intruded]
  unfold blocker
  cases s.closed <;> cases s.intruded <;> by_cases z : s.holder = 0 <;> simp [z]

theorem blocker_occupied (rep : Represents s h) :
    blocker s = .occupied ↔ Opened h ∧ ¬ Intruded h ∧ ∃ x, Holds h x := by
  have o : s.closed = false ↔ Opened h := false_iff_of rep.closed
  have i : s.intruded = false ↔ ¬ Intruded h := false_iff_not rep.intruded
  have held : s.holder ≠ 0 ↔ ∃ x, Holds h x := by
    rw [ne_eq, rep.free]
    exact ⟨fun n => Classical.byContradiction fun none => n fun x hx => none ⟨x, hx⟩,
      fun ⟨x, hx⟩ all => all x hx⟩
  rw [← o, ← i, ← held]
  unfold blocker
  cases s.closed <;> cases s.intruded <;> by_cases z : s.holder = 0 <;> simp [z]

theorem initial_represents : Represents initial [] where
  closed := iff_of_true rfl (since_nil _ _)
  intruded := iff_of_false nofun (since_nil _ _)
  holder := fun _ hx => hx.elim
  free := iff_of_true rfl fun _ hx => hx

theorem decision_eq (rep : Represents s h) (g : Grants h c q x) : decision s c q = x.choice := by
  unfold decision
  rw [ite_eq_left (rep.free_iff.mpr g.1)]
  exact select_first g.2

theorem decision_grants (rep : Represents s h) (ne : (decision s c q).id ≠ 0) :
    ∃ x, Grants h c q x ∧ decision s c q = x.choice := by
  unfold decision at ne ⊢
  by_cases ok : blocker s = .ok
  · rw [ite_eq_left ok] at ne ⊢
    obtain ⟨x, fx, eq⟩ := select_some ne
    exact ⟨x, ⟨rep.free_iff.mp ok, fx⟩, eq⟩
  · rw [ite_eq_right ok] at ne
    exact absurd rfl ne

/-- A choice that the caller supplies changes nothing while the segment refuses grants. -/
theorem admit_blocked (s : State) (ch : Choice) (no : blocker s ≠ .ok) : admit s ch = s := by
  unfold admit
  by_cases z : ch.id = 0
  · rw [ite_eq_left z]
  · rw [ite_eq_right z, ite_eq_right no]

theorem step_propose (s : State) (c : Clock) (q : List Request) :
    step s (.propose c q) = admit s (decision s c q) := by
  show admit s (select c q) = _
  by_cases ok : blocker s = .ok
  · rw [show decision s c q = select c q from ite_eq_left ok]
  · rw [show decision s c q = .none from ite_eq_right ok]
    rw [admit_blocked s _ ok, admit_blocked s _ ok]

theorem Represents.step (rep : Represents s h) (e : Event) : Represents (step s e) (e :: h) := by
  have opened : ∀ e, Opened (e :: h) ↔ e = .reopen ∨ (e ≠ .close ∧ Opened h) :=
    fun e => since_cons _ _ e h
  have intruded : ∀ e, Intruded (e :: h) ↔ e = .sight ∨ (e ≠ .clear ∧ Intruded h) :=
    fun e => since_cons _ _ e h
  cases e with
  | close =>
    refine ⟨?_, ?_, fun x hx => rep.holder x (close_keeps.mp hx), ?_⟩
    · simp [Lane.step, opened]
    · simpa [Lane.step, intruded] using rep.intruded
    · simpa [Lane.step, close_keeps] using rep.free
  | reopen =>
    refine ⟨?_, ?_, fun x hx => rep.holder x (reopen_keeps.mp hx), ?_⟩
    · simp [Lane.step, opened]
    · simpa [Lane.step, intruded] using rep.intruded
    · simpa [Lane.step, reopen_keeps] using rep.free
  | sight =>
    refine ⟨?_, ?_, fun x hx => rep.holder x (sight_keeps.mp hx), ?_⟩
    · simpa [Lane.step, opened] using rep.closed
    · simp [Lane.step, intruded]
    · simpa [Lane.step, sight_keeps] using rep.free
  | clear =>
    have keep : ∀ x, Holds (.clear :: h) x ↔ Holds h x := fun x => by
      simp [holds_cons, Releases]
    refine ⟨?_, ?_, fun x hx => rep.holder x ((keep x).mp hx), ?_⟩
    · simpa [Lane.step, opened] using rep.closed
    · simp [Lane.step, intruded]
    · simpa [Lane.step, keep] using rep.free
  | propose c q =>
    have keep : ∀ x, Holds (.propose c q :: h) x ↔ Grants h c q x ∨ Holds h x := fun x => by
      rw [holds_cons]
      constructor
      · rintro (⟨c', q', eq, g⟩ | ⟨hx, _⟩)
        · cases eq
          exact .inl g
        · exact .inr hx
      · rintro (g | hx)
        · exact .inl ⟨c, q, rfl, g⟩
        · exact .inr ⟨hx, by simp [Releases]⟩
    have o : Opened (.propose c q :: h) ↔ Opened h := by simp [opened]
    have i : Intruded (.propose c q :: h) ↔ Intruded h := by simp [intruded]
    rw [step_propose]
    by_cases ne : (decision s c q).id = 0
    · have none : ∀ x, ¬ Grants h c q x := fun x g => by
        rw [decision_eq rep g] at ne
        exact (first_mem g.2).2.identified ne
      have same : admit s (decision s c q) = s := by unfold admit; rw [ite_eq_left ne]
      rw [same]
      refine ⟨by rw [o]; exact rep.closed, by rw [i]; exact rep.intruded, fun x hx => ?_, ?_⟩
      · rcases (keep x).mp hx with g | hx
        · exact absurd g (none x)
        · exact rep.holder x hx
      · rw [rep.free]
        exact ⟨fun all x hx => ((keep x).mp hx).elim (none x) (all x),
          fun all x hx => all x ((keep x).mpr (.inr hx))⟩
    · obtain ⟨x, g, eq⟩ := decision_grants rep ne
      have ok : blocker s = .ok := rep.free_iff.mpr g.1
      have new : admit s (decision s c q) = { s with holder := x.id, side := x.side } := by
        unfold admit
        rw [ite_eq_right ne, ite_eq_left ok, eq]
        rfl
      have only : ∀ y, Holds (.propose c q :: h) y ↔ y = x := fun y => by
        rw [keep]
        constructor
        · rintro (gy | hy)
          · exact first_unique gy.2 g.2
          · exact absurd hy (g.1.2.2 y)
        · rintro rfl
          exact .inl g
      rw [new]
      refine ⟨by rw [o]; exact rep.closed, by rw [i]; exact rep.intruded, fun y hy => ?_, ?_⟩
      · obtain rfl := (only y).mp hy
        exact ⟨rfl, rfl⟩
      · exact iff_of_false (first_mem g.2).2.identified fun all => all x ((only x).mpr rfl)
  | exit i e =>
    have keep : ∀ x, Holds (.exit i e :: h) x ↔ Holds h x ∧ ¬ (i = x.id ∧ e = x.side.other) :=
      fun x => by simp [holds_cons, Releases]
    have o : Opened (.exit i e :: h) ↔ Opened h := by simp [opened]
    have n : Intruded (.exit i e :: h) ↔ Intruded h := by simp [intruded]
    show Represents (release s i e) _
    unfold release
    by_cases m : i = s.holder ∧ e = s.side.other
    · rw [ite_eq_left m]
      refine ⟨by rw [o]; exact rep.closed, by rw [n]; exact rep.intruded, fun x hx => ?_, ?_⟩
      · obtain ⟨hx, no⟩ := (keep x).mp hx
        obtain ⟨hi, hs⟩ := rep.holder x hx
        exact absurd ⟨m.1.trans hi, hs ▸ m.2⟩ no
      · refine iff_of_true rfl fun x hx => ?_
        obtain ⟨hx, no⟩ := (keep x).mp hx
        obtain ⟨hi, hs⟩ := rep.holder x hx
        exact no ⟨m.1.trans hi, hs ▸ m.2⟩
    · rw [ite_eq_right m]
      have same : ∀ x, Holds (.exit i e :: h) x ↔ Holds h x := fun x => by
        rw [keep]
        refine ⟨And.left, fun hx => ⟨hx, fun ⟨hi, hs⟩ => m ?_⟩⟩
        obtain ⟨hi', hs'⟩ := rep.holder x hx
        exact ⟨hi.trans hi'.symm, hs'.symm ▸ hs⟩
      refine ⟨by rw [o]; exact rep.closed, by rw [n]; exact rep.intruded,
        fun x hx => rep.holder x ((same x).mp hx), ?_⟩
      rw [rep.free]
      exact forall_congr' fun x => not_congr (same x).symm

/-- The state after any history represents it. -/
theorem run_represents : ∀ h : List Event, Represents (run h) h
  | [] => initial_represents
  | e :: h => (run_represents h).step e

/-- A proposal after a history grants exactly the first eligible request of its list on a free
segment, and the granted movement carries that request's identity and end. -/
theorem decide_iff (h : List Event) (c : Clock) (q : List Request) (ch : Choice) :
    (decision (run h) c q = ch ∧ ch.id ≠ 0) ↔ ∃ x, Grants h c q x ∧ x.choice = ch := by
  constructor
  · rintro ⟨rfl, ne⟩
    obtain ⟨x, g, eq⟩ := decision_grants (run_represents h) ne
    exact ⟨x, g, eq.symm⟩
  · rintro ⟨x, g, rfl⟩
    exact ⟨decision_eq (run_represents h) g, (first_mem g.2).2.identified⟩

/-- A proposal refuses, with the empty choice, exactly when the specification grants to no
request. -/
theorem decision_none (h : List Event) (c : Clock) (q : List Request) :
    decision (run h) c q = .none ↔ ∀ x, ¬ Grants h c q x := by
  constructor
  · intro none x g
    have := decision_eq (run_represents h) g
    rw [none] at this
    exact (first_mem g.2).2.identified (congrArg Choice.id this).symm
  · intro no
    unfold decision
    by_cases ok : blocker (run h) = .ok
    · rw [ite_eq_left ok]
      rcases select_spec c q with ⟨x, fx, _⟩ | ⟨_, eq⟩
      · exact absurd ⟨(run_represents h).free_iff.mp ok, fx⟩ (no x)
      · exact eq
    · rw [ite_eq_right ok]

/-- After a proposal, the state's holder is the granted request, with its identity and end. -/
theorem run_holder (h : List Event) (x : Request) (hx : Holds h x) :
    (run h).holder = x.id ∧ (run h).side = x.side :=
  (run_represents h).holder x hx

end Demos.ATC.Lane
