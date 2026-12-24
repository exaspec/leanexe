module

public import Demos.ATC.LaneProof

@[expose] public section

/-! Progress of one waiting request over an infinite run of the executable step.  The run takes
at most one event at each time, and a time without an event lets time elapse.  `served` states
that a request that stays listed and eligible receives the segment, when, while it waits, the
segment stays open and free of incursions, every holder's verified exit occurs in finite time, a
proposal occurs in finite time whenever the segment is free and a listed request is eligible, no
request joins the list ahead of it, and a request that receives the segment leaves the list.  The
premises say nothing about the run after the request is served.  `blocked_exit` and
`held_forever` show what fails without the exit premises. -/

namespace Demos.ATC.Lane

/-- The state after a time that brings the event `e`, or no event. -/
def advance (s : State) : Option Event → State
  | none => s
  | some e => step s e

/-- A run of the segment in discrete time.  At each time the caller holds a list of waiting
requests in the supplied priority order and a clock, and at most one event occurs. -/
structure Trace where
  start : State
  event : Nat → Option Event
  queue : Nat → List Request
  clock : Nat → Clock

def Trace.state (τ : Trace) : Nat → State
  | 0 => τ.start
  | t + 1 => advance (τ.state t) (τ.event t)

/-- The run from time `t₀`, which starts in the state at `t₀`. -/
def Trace.after (τ : Trace) (t₀ : Nat) : Trace :=
  ⟨τ.state t₀, fun t => τ.event (t₀ + t), fun t => τ.queue (t₀ + t), fun t => τ.clock (t₀ + t)⟩

/-- The identities of the entries before the first entry of identity `r`. -/
def ahead (r : UInt64) (q : List Request) : List UInt64 :=
  (q.takeWhile fun x => x.id != r).map (·.id)

/-- The first entry of identity `r`. -/
def entry (r : UInt64) (q : List Request) : Option Request :=
  q.find? fun x => x.id == r

/-- At time `t`, a proposal over the current list and clock grants the free segment to the
movement of identity `r`. -/
def Served (τ : Trace) (r : UInt64) (t : Nat) : Prop :=
  r ≠ 0 ∧ τ.event t = some (.propose (τ.clock t) (τ.queue t)) ∧ (τ.state t).holder = 0 ∧
    (τ.state (t + 1)).holder = r

/-- The movement of identity `r` was not served before time `t`. -/
def Waiting (τ : Trace) (r : UInt64) (t : Nat) : Prop := ∀ u < t, ¬ Served τ r u

/-- While the request of identity `r` waits, the segment stays open and free of incursions, and
each proposal uses the caller's current list and clock. -/
structure Segment (τ : Trace) (r : UInt64) : Prop where
  opened : τ.start.closed = false
  clear : τ.start.intruded = false
  noClose : ∀ t, Waiting τ r t → τ.event t ≠ some .close
  noSight : ∀ t, Waiting τ r t → τ.event t ≠ some .sight
  current : ∀ t c q, Waiting τ r t → τ.event t = some (.propose c q) →
    c = τ.clock t ∧ q = τ.queue t

/-- The caller's list while the request of identity `r` waits: identities differ, no request
joins the list ahead of `r`, and a request that receives the segment leaves the list. -/
structure Queue (τ : Trace) (r : UInt64) : Prop where
  distinct : ∀ t, Waiting τ r t → ((τ.queue t).map (·.id)).Nodup
  behind : ∀ t, Waiting τ r (t + 1) → ∀ i ∈ ahead r (τ.queue (t + 1)), i ∈ ahead r (τ.queue t)
  leaves : ∀ t, Waiting τ r (t + 1) → (τ.state t).holder = 0 → (τ.state (t + 1)).holder ≠ 0 →
    (τ.state (t + 1)).holder ∉ (τ.queue (t + 1)).map (·.id)

/-- Fairness while the request of identity `r` waits: the verified exit of a holder at its far
end occurs in finite time, and while the segment is free and a listed request is eligible, a
proposal occurs in finite time. -/
structure Fair (τ : Trace) (r : UInt64) : Prop where
  releases : ∀ t, Waiting τ r t → (τ.state t).holder ≠ 0 →
    ∃ u ≥ t, τ.event u = some (.exit (τ.state t).holder (τ.state t).side.other)
  proposes : ∀ t, Waiting τ r t → (τ.state t).holder = 0 →
    (∃ x ∈ τ.queue t, Eligible (τ.clock t) x) → ∃ u ≥ t, ∃ c q, τ.event u = some (.propose c q)

/-- The request of identity `r` is listed and eligible at every time before it is served. -/
def Waits (τ : Trace) (r : UInt64) : Prop :=
  ∀ t, Waiting τ r t → ∃ x, entry r (τ.queue t) = some x ∧ Eligible (τ.clock t) x

/-! ## The step -/

/-- `admit` keeps the flags, and it keeps the holder or installs the choice on a segment that
allows a grant. -/
theorem admit_cases (s : State) (ch : Choice) :
    (admit s ch).closed = s.closed ∧ (admit s ch).intruded = s.intruded ∧
      (((admit s ch).holder = s.holder ∧ (admit s ch).side = s.side) ∨
        ((admit s ch).holder = ch.id ∧ (admit s ch).side = ch.side ∧ blocker s = .ok)) := by
  unfold admit
  by_cases z : ch.id = 0
  · rw [ite_eq_left z]
    exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · rw [ite_eq_right z]
    by_cases ok : blocker s = .ok
    · rw [ite_eq_left ok]
      exact ⟨rfl, rfl, .inr ⟨rfl, rfl, ok⟩⟩
    · rw [ite_eq_right ok]
      exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩

theorem release_cases (s : State) (i : UInt64) (e : End) :
    (release s i e).closed = s.closed ∧ (release s i e).intruded = s.intruded ∧
      (release s i e).side = s.side ∧
      ((release s i e).holder = s.holder ∨ (release s i e).holder = 0) := by
  unfold release
  by_cases m : i = s.holder ∧ e = s.side.other
  · rw [ite_eq_left m]
    exact ⟨rfl, rfl, rfl, .inr rfl⟩
  · rw [ite_eq_right m]
    exact ⟨rfl, rfl, rfl, .inl rfl⟩

theorem step_flags (s : State) (e : Event) (nc : e ≠ .close) (ns : e ≠ .sight)
    (o : s.closed = false) (i : s.intruded = false) :
    (step s e).closed = false ∧ (step s e).intruded = false := by
  cases e with
  | close => exact absurd rfl nc
  | sight => exact absurd rfl ns
  | reopen => exact ⟨rfl, i⟩
  | clear => exact ⟨o, rfl⟩
  | propose c q =>
    obtain ⟨co, io, _⟩ := admit_cases s (select c q)
    exact ⟨co.trans o, io.trans i⟩
  | exit id side =>
    obtain ⟨co, io, _⟩ := release_cases s id side
    exact ⟨co.trans o, io.trans i⟩

/-- An event other than the holder's verified exit at its far end keeps the holder. -/
theorem step_keeps (s : State) (e : Event) (held : s.holder ≠ 0)
    (other : e ≠ .exit s.holder s.side.other) :
    (step s e).holder = s.holder ∧ (step s e).side = s.side := by
  cases e with
  | propose c q =>
    have blocked : blocker s ≠ .ok := fun ok => held ((blocker_ok_iff s).mp ok).2.2
    show (admit s (select c q)).holder = s.holder ∧ (admit s (select c q)).side = s.side
    unfold admit
    by_cases z : (select c q).id = 0
    · rw [ite_eq_left z]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right z, ite_eq_right blocked]
      exact ⟨rfl, rfl⟩
  | exit i side =>
    show (release s i side).holder = s.holder ∧ (release s i side).side = s.side
    unfold release
    have m : ¬ (i = s.holder ∧ side = s.side.other) := fun ⟨hi, hs⟩ => other (by rw [hi, hs])
    rw [ite_eq_right m]
    exact ⟨rfl, rfl⟩
  | close | reopen | sight | clear => exact ⟨rfl, rfl⟩

theorem step_exit (s : State) : (step s (.exit s.holder s.side.other)).holder = 0 := by
  show (release s s.holder s.side.other).holder = 0
  unfold release
  rw [ite_eq_left ⟨rfl, rfl⟩]

/-- A step that occupies a free segment is a proposal, and the holder is the selected movement. -/
theorem step_grant (s : State) (e : Event) (free : s.holder = 0) (taken : (step s e).holder ≠ 0) :
    ∃ c q, e = .propose c q ∧ (step s e).holder = (select c q).id := by
  cases e with
  | propose c q =>
    refine ⟨c, q, rfl, ?_⟩
    rcases (admit_cases s (select c q)).2.2 with same | new
    · exact absurd (same.1.trans free) taken
    · exact new.1
  | exit i side =>
    rcases (release_cases s i side).2.2.2 with same | zero
    · exact absurd (same.trans free) taken
    · exact absurd zero taken
  | close | reopen | sight | clear => exact absurd free taken

theorem step_propose_free (s : State) (c : Clock) (q : List Request) (o : s.closed = false)
    (i : s.intruded = false) (free : s.holder = 0) :
    (step s (.propose c q)).holder = (select c q).id := by
  show (admit s (select c q)).holder = _
  unfold admit
  by_cases z : (select c q).id = 0
  · rw [ite_eq_left z, free, z]
  · rw [ite_eq_right z, ite_eq_left ((blocker_ok_iff s).mpr ⟨o, i, free⟩)]

/-! ## Selection over the caller's list -/

/-- When the first entry of identity `r` is eligible, the selection is that entry or an entry
ahead of it. -/
theorem select_ahead (c : Clock) (r : UInt64) :
    ∀ (q : List Request) (x : Request), entry r q = some x → Eligible c x →
      (select c q).id = r ∨ (select c q).id ∈ ahead r q
  | [], _, found, _ => nomatch found
  | y :: q, x, found, ex => by
    unfold entry at found
    unfold ahead
    rw [select_cons, List.find?_cons] at *
    by_cases same : y.id = r
    · rw [show (y.id == r) = true from beq_iff_eq.mpr same] at found
      cases found
      rw [ite_eq_left ((reason_ok c y).mpr ex)]
      exact .inl same
    · rw [show (y.id == r) = false from beq_eq_false_iff_ne.mpr same] at found
      rw [List.takeWhile_cons, ite_eq_left (bne_iff_ne.mpr same), List.map_cons]
      by_cases ok : reason c y = .ok
      · rw [ite_eq_left ok]
        exact .inr (.head _)
      · rw [ite_eq_right ok]
        rcases select_ahead c r q x found ex with here | there
        · exact .inl here
        · exact .inr (.tail _ there)

theorem ahead_sublist (r : UInt64) (q : List Request) : (ahead r q).Sublist (q.map (·.id)) :=
  (List.takeWhile_sublist _).map _

/-- In a list with distinct identities, an entry of identity `r` is the first such entry. -/
theorem entry_of_mem (r : UInt64) :
    ∀ {q : List Request} {x : Request}, (q.map (·.id)).Nodup → x ∈ q → x.id = r →
      entry r q = some x
  | z :: q, x, nd, m, same => by
    unfold entry
    rw [List.find?_cons]
    rw [List.map_cons] at nd
    obtain ⟨notin, nd⟩ := List.nodup_cons.mp nd
    by_cases zr : z.id = r
    · rw [show (z.id == r) = true from beq_iff_eq.mpr zr]
      cases m with
      | head => rfl
      | tail _ m => exact absurd (List.mem_map.mpr ⟨x, m, same.trans zr.symm⟩) notin
    · rw [show (z.id == r) = false from beq_eq_false_iff_ne.mpr zr]
      cases m with
      | head => exact absurd same zr
      | tail _ m => exact entry_of_mem r nd m same

/-- A property that holds at some time holds at a first time. -/
theorem first_time (P : Nat → Prop) : ∀ n, P n → ∃ t, P t ∧ ∀ u < t, ¬ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pn
    by_cases earlier : ∃ u < n, P u
    · obtain ⟨u, lt, pu⟩ := earlier
      exact ih u lt pu
    · exact ⟨n, pn, fun u lt pu => earlier ⟨u, lt, pu⟩⟩

/-! ## Progress -/

namespace Trace

variable {τ : Trace} {r : UInt64}

theorem state_succ (τ : Trace) (t : Nat) : τ.state (t + 1) = advance (τ.state t) (τ.event t) :=
  rfl

theorem not_waiting {s t : Nat} (served : Served τ r s) (lt : s < t) : ¬ Waiting τ r t :=
  fun w => w s lt served

theorem Segment.flags (seg : Segment τ r) (w : ∀ t, Waiting τ r t) :
    ∀ t, (τ.state t).closed = false ∧ (τ.state t).intruded = false
  | 0 => ⟨seg.opened, seg.clear⟩
  | t + 1 => by
    obtain ⟨o, i⟩ := Segment.flags seg w t
    rw [state_succ]
    cases ev : τ.event t with
    | none => exact ⟨o, i⟩
    | some e =>
      exact step_flags _ e (fun h => seg.noClose t (w t) (by rw [ev, h]))
        (fun h => seg.noSight t (w t) (by rw [ev, h])) o i

/-- From a time with a holder, the holder and its end persist while the segment stays held. -/
theorem held_on (t : Nat) (held : (τ.state t).holder ≠ 0) :
    ∀ k, (∀ j ≤ k, (τ.state (t + j)).holder ≠ 0) →
      (τ.state (t + k)).holder = (τ.state t).holder ∧ (τ.state (t + k)).side = (τ.state t).side
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, all => by
    obtain ⟨hk, sk⟩ := held_on t held k fun j le => all j (Nat.le_succ_of_le le)
    have next := all (k + 1) (Nat.le_refl _)
    rw [← Nat.add_assoc, state_succ] at next ⊢
    cases ev : τ.event (t + k) with
    | none => exact ⟨hk, sk⟩
    | some e =>
      rw [ev] at next
      have now : (τ.state (t + k)).holder ≠ 0 := all k (Nat.le_succ k)
      by_cases m : e = .exit (τ.state (t + k)).holder (τ.state (t + k)).side.other
      · rw [m] at next
        exact absurd (step_exit _) next
      · obtain ⟨h', s'⟩ := step_keeps _ e now m
        exact ⟨h'.trans hk, s'.trans sk⟩

theorem rise (f : Nat → UInt64) (t : Nat) :
    ∀ u, t ≤ u → f t = 0 → f u ≠ 0 → ∃ v, t ≤ v ∧ v < u ∧ f v = 0 ∧ f (v + 1) ≠ 0
  | 0, le, z, nz => absurd (Nat.le_zero.mp le ▸ z) nz
  | u + 1, le, z, nz => by
    by_cases at_t : t = u + 1
    · exact absurd (at_t ▸ z) nz
    have le' : t ≤ u := by omega
    by_cases fu : f u = 0
    · exact ⟨u, le', Nat.lt_succ_self u, fu, nz⟩
    · obtain ⟨v, tv, vu, fv, fv1⟩ := rise f t u le' z fu
      exact ⟨v, tv, Nat.lt_succ_of_lt vu, fv, fv1⟩

/-- Under the release premise, the segment is free at some later time. -/
theorem free_later (fair : Fair τ r) (w : ∀ t, Waiting τ r t) (t : Nat) :
    ∃ u ≥ t, (τ.state u).holder = 0 := by
  by_cases z : (τ.state t).holder = 0
  · exact ⟨t, Nat.le_refl t, z⟩
  obtain ⟨u, tu, ev⟩ := fair.releases t (w t) z
  by_cases between : ∃ j, t ≤ j ∧ j ≤ u ∧ (τ.state j).holder = 0
  · obtain ⟨j, tj, _, hj⟩ := between
    exact ⟨j, tj, hj⟩
  have all : ∀ j ≤ u - t, (τ.state (t + j)).holder ≠ 0 := fun j le hj =>
    between ⟨t + j, Nat.le_add_right t j, by omega, hj⟩
  obtain ⟨hu, su⟩ := held_on t z (u - t) all
  rw [Nat.add_sub_cancel' tu] at hu su
  refine ⟨u + 1, Nat.le_succ_of_le tu, ?_⟩
  rw [state_succ, ev, advance, ← hu, ← su]
  exact step_exit _

/-- While the request stays eligible, every free time is followed by a grant. -/
theorem grant_later (seg : Segment τ r) (fair : Fair τ r) (w : ∀ t, Waiting τ r t)
    (elig : ∀ t, ∃ x, entry r (τ.queue t) = some x ∧ Eligible (τ.clock t) x) (t : Nat)
    (free : (τ.state t).holder = 0) :
    ∃ v ≥ t, (τ.state v).holder = 0 ∧ (τ.state (v + 1)).holder ≠ 0 := by
  obtain ⟨x, found, ex⟩ := elig t
  obtain ⟨u, tu, c, q, ev⟩ :=
    fair.proposes t (w t) free ⟨x, List.mem_of_find?_eq_some found, ex⟩
  obtain ⟨rfl, rfl⟩ := seg.current u c q (w u) ev
  by_cases fu : (τ.state u).holder = 0
  · refine ⟨u, tu, fu, ?_⟩
    obtain ⟨o, i⟩ := Segment.flags seg w u
    rw [state_succ, ev, advance, step_propose_free _ _ _ o i fu]
    obtain ⟨x', found', ex'⟩ := elig u
    obtain ⟨y, fy⟩ := first_of_mem (List.mem_of_find?_eq_some found') ex'
    rw [select_first fy]
    exact (first_mem fy).2.identified
  · obtain ⟨v, tv, _, fv, fv1⟩ := rise (fun t => (τ.state t).holder) t u tu free fu
    exact ⟨v, tv, fv, fv1⟩

/-- A grant at `v` goes to the selection over the list at `v`. -/
theorem grant_select (seg : Segment τ r) {v : Nat} (wv : Waiting τ r v)
    (fv : (τ.state v).holder = 0)
    (fv1 : (τ.state (v + 1)).holder ≠ 0) :
    τ.event v = some (.propose (τ.clock v) (τ.queue v)) ∧
      (τ.state (v + 1)).holder = (select (τ.clock v) (τ.queue v)).id := by
  rw [state_succ] at fv1 ⊢
  cases ev : τ.event v with
  | none =>
    rw [ev] at fv1
    exact absurd fv fv1
  | some e =>
    rw [ev] at fv1
    obtain ⟨c, q, rfl, eq⟩ := step_grant _ e fv fv1
    obtain ⟨rfl, rfl⟩ := seg.current v c q wv ev
    exact ⟨rfl, eq⟩

theorem ahead_nodup (que : Queue τ r) {t : Nat} (wt : Waiting τ r t) :
    (ahead r (τ.queue t)).Nodup :=
  (que.distinct t wt).sublist (ahead_sublist r _)

/-- A service takes the first entry of the identity, with that entry's end. -/
theorem served_entry {t : Nat} (s : Served τ r t) (distinct : ((τ.queue t).map (·.id)).Nodup) :
    ∃ x, entry r (τ.queue t) = some x ∧ (τ.state (t + 1)).side = x.side := by
  obtain ⟨nz, ev, fv, fv1⟩ := s
  rw [state_succ, ev] at fv1 ⊢
  change (admit (τ.state t) (select (τ.clock t) (τ.queue t))).holder = r at fv1
  show ∃ x : Request, _ ∧ (admit (τ.state t) (select (τ.clock t) (τ.queue t))).side = x.side
  rcases (admit_cases (τ.state t) (select (τ.clock t) (τ.queue t))).2.2 with
    ⟨same, _⟩ | ⟨new, side, _⟩
  · exact absurd (fv1.symm.trans (same.trans fv)) nz
  · rw [new] at fv1
    obtain ⟨x, fx, eq⟩ := select_some (fv1 ▸ nz)
    have id : x.id = r := by rw [← fv1, eq]; rfl
    refine ⟨x, entry_of_mem r distinct (first_mem fx).1 id, ?_⟩
    rw [side, eq]
    rfl

/-- Under the premises, the request is served at some time. -/
theorem eventually (seg : Segment τ r) (que : Queue τ r) (fair : Fair τ r) (waits : Waits τ r) :
    ∃ t, Served τ r t := by
  refine Classical.byContradiction fun never => ?_
  have w : ∀ t, Waiting τ r t := fun t u _ su => never ⟨u, su⟩
  have elig : ∀ t, ∃ x, entry r (τ.queue t) = some x ∧ Eligible (τ.clock t) x :=
    fun t => waits t (w t)
  let m := fun t => (ahead r (τ.queue t)).length
  have mono : ∀ t, m (t + 1) ≤ m t := fun t =>
    (ahead_nodup que (w (t + 1))).length_le_of_subset fun i hi => que.behind t (w (t + 1)) i hi
  have mono' : ∀ t k, m (t + k) ≤ m t := by
    intro t k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans (mono (t + k)) ih
  have drop : ∀ v, (τ.state v).holder = 0 → (τ.state (v + 1)).holder ≠ 0 → m (v + 1) < m v := by
    intro v fv fv1
    obtain ⟨ev, eq⟩ := grant_select seg (w v) fv fv1
    obtain ⟨x, found, ex⟩ := elig v
    have gone := que.leaves v (w (v + 1)) fv fv1
    rcases select_ahead _ r _ x found ex with here | there
    · exact absurd ⟨fun z => fv1 (by rw [eq, here, z]), ev, fv, eq.trans here⟩
        fun s => never ⟨v, s⟩
    · rw [← eq] at there
      have sub : ahead r (τ.queue (v + 1)) ⊆ (ahead r (τ.queue v)).erase (τ.state (v + 1)).holder :=
        fun i hi => by
          refine (List.mem_erase_of_ne fun same => gone ?_).mpr (que.behind v (w (v + 1)) i hi)
          rw [← same]
          exact (ahead_sublist r _).subset hi
      have le := (ahead_nodup que (w (v + 1))).length_le_of_subset sub
      rw [List.length_erase_of_mem there] at le
      have pos : 0 < (ahead r (τ.queue v)).length := List.length_pos_of_mem there
      show (ahead r (τ.queue (v + 1))).length < (ahead r (τ.queue v)).length
      omega
  have grants : ∀ t, ∃ v ≥ t, m (v + 1) < m t := by
    intro t
    obtain ⟨u, tu, fu⟩ := free_later fair w t
    obtain ⟨v, uv, fv, fv1⟩ := grant_later seg fair w elig u fu
    refine ⟨v, Nat.le_trans tu uv, ?_⟩
    have := mono' t (v - t)
    rw [Nat.add_sub_cancel' (Nat.le_trans tu uv)] at this
    exact Nat.lt_of_lt_of_le (drop v fv fv1) this
  have descent : ∀ n t, m t ≤ n → False := by
    intro n
    induction n with
    | zero =>
      intro t le
      obtain ⟨v, _, lt⟩ := grants t
      omega
    | succ n ih =>
      intro t le
      obtain ⟨v, _, lt⟩ := grants t
      exact ih (v + 1) (by omega)
  exact descent (m 0) 0 (Nat.le_refl _)

/-- A request that stays listed and eligible receives the segment, which then holds the
movement of its first listed entry, from that entry's end. -/
theorem served (seg : Segment τ r) (que : Queue τ r) (fair : Fair τ r) (waits : Waits τ r) :
    ∃ t, Served τ r t ∧ ∃ x, entry r (τ.queue t) = some x ∧ (τ.state (t + 1)).side = x.side := by
  obtain ⟨n, sn⟩ := eventually seg que fair waits
  obtain ⟨t, st, first⟩ := first_time (Served τ r) n sn
  exact ⟨t, st, served_entry st (que.distinct t first)⟩

theorem after_state (τ : Trace) (t₀ : Nat) : ∀ t, (τ.after t₀).state t = τ.state (t₀ + t)
  | 0 => rfl
  | t + 1 => by
    rw [state_succ, after_state τ t₀ t]
    rfl

theorem served_after_iff (τ : Trace) (t₀ : Nat) (r : UInt64) (t : Nat) :
    Served (τ.after t₀) r t ↔ Served τ r (t₀ + t) := by
  unfold Served
  rw [after_state, after_state]
  exact .rfl

/-- A request that is listed and eligible from time `t₀` until it is served receives the segment:
`served` applied to the run from `t₀`. -/
theorem served_after (t₀ : Nat) (seg : Segment (τ.after t₀) r) (que : Queue (τ.after t₀) r)
    (fair : Fair (τ.after t₀) r) (waits : Waits (τ.after t₀) r) :
    ∃ t ≥ t₀, Served τ r t ∧
      ∃ x, entry r (τ.queue t) = some x ∧ (τ.state (t + 1)).side = x.side := by
  obtain ⟨t, st, x, found, side⟩ := served seg que fair waits
  refine ⟨t₀ + t, Nat.le_add_right t₀ t, (served_after_iff τ t₀ r t).mp st, x, found, ?_⟩
  rw [← side, after_state]
  rfl

/-- A request whose listed entries never show a free exit is never served. -/
theorem blocked_exit (blocked : ∀ t, ∀ x ∈ τ.queue t, x.id = r → x.exit ≠ .free) :
    ∀ t, ¬ Served τ r t := by
  rintro t ⟨nz, ev, fv, fv1⟩
  rw [state_succ, ev, advance] at fv1
  have chosen : (step (τ.state t) (.propose (τ.clock t) (τ.queue t))).holder =
      (select (τ.clock t) (τ.queue t)).id := by
    rcases (admit_cases (τ.state t) (select (τ.clock t) (τ.queue t))).2.2 with same | new
    · exact absurd (fv1.symm.trans (same.1.trans fv)) nz
    · exact new.1
  rw [chosen] at fv1
  obtain ⟨x, fx, eq⟩ := select_some (fv1 ▸ nz)
  obtain ⟨mem, ex⟩ := first_mem fx
  exact blocked t x mem (by rw [← fv1, eq]; rfl) ex.exit

/-- Without the holder's verified exit at its far end, the holder keeps the segment and no
request is served. -/
theorem held_forever (t₀ : Nat) (held : (τ.state t₀).holder ≠ 0)
    (never : ∀ t ≥ t₀, τ.event t ≠ some (.exit (τ.state t₀).holder (τ.state t₀).side.other)) :
    ∀ k, (τ.state (t₀ + k)).holder = (τ.state t₀).holder ∧
      (τ.state (t₀ + k)).side = (τ.state t₀).side ∧ ¬ Served τ r (t₀ + k)
  | 0 => ⟨rfl, rfl, fun ⟨_, _, fv, _⟩ => held fv⟩
  | k + 1 => by
    obtain ⟨hk, sk, _⟩ := held_forever t₀ held never k
    have keep : (τ.state (t₀ + k + 1)).holder = (τ.state t₀).holder ∧
        (τ.state (t₀ + k + 1)).side = (τ.state t₀).side := by
      rw [state_succ]
      cases ev : τ.event (t₀ + k) with
      | none => exact ⟨hk, sk⟩
      | some e =>
        have other : e ≠ .exit (τ.state (t₀ + k)).holder (τ.state (t₀ + k)).side.other := by
          rw [hk, sk]
          intro same
          exact never (t₀ + k) (Nat.le_add_right _ _) (by rw [ev, same])
        obtain ⟨h', s'⟩ := step_keeps _ e (hk ▸ held) other
        exact ⟨h'.trans hk, s'.trans sk⟩
    rw [← Nat.add_assoc]
    exact ⟨keep.1, keep.2, fun ⟨_, _, fv, _⟩ => held (keep.1 ▸ fv)⟩

end Trace

end Demos.ATC.Lane
