module

public import Demos.ATC.TaxiCheck

@[expose] public section

/-! The monitor of `Demos.ATC.TaxiCheck` against the specification of `Demos.ATC.Taxi`.  `run_iff`
equates the monitor's status after any list of records with the status that the records
establish, in both directions, so it holds for every prefix of a stream.  The remaining theorems
derive what a status implies: the first deviation is final and located at a sighting, a gap
establishes no deviation, a complete leg traverses exactly its validated route under the grant of
each crossing visit, no grant key serves two crossings, and a completion report separates two
crossings. -/

namespace Demos.ATC.Routing

variable {a : Airport} {g : Graph}

theorem Step.segment_source (v : Vertex) (s : Step) : (s.segment v).source = v := by
  cases s <;> rfl

theorem Step.segment_target (v : Vertex) (s : Step) : (s.segment v).target = s.target := by
  cases s <;> rfl

theorem Step.segment_crosses (v : Vertex) (s : Step) :
    (s.segment v).crosses = s.crossing.map RunwayCrossing.point := by
  cases s <;> rfl

theorem endpoint_append (v : Vertex) (p q : List Step) :
    endpoint v (p ++ q) = endpoint (endpoint v p) q := by
  induction p generalizing v with
  | nil => rfl
  | cons s p ih => exact ih s.target

theorem segments_append (v : Vertex) (p q : List Step) :
    segments v (p ++ q) = segments v p ++ segments (endpoint v p) q := by
  induction p generalizing v with
  | nil => rfl
  | cons s p ih => exact congrArg (_ :: ·) (ih s.target)

theorem length_segments (v : Vertex) (steps : List Step) :
    (segments v steps).length = steps.length := by
  induction steps generalizing v with
  | nil => rfl
  | cons s rest ih => exact congrArg (· + 1) (ih s.target)

theorem getElem?_segments (v : Vertex) (steps : List Step) (n : Nat) :
    (segments v steps)[n]? = steps[n]?.map (Step.segment (endpoint v (steps.take n))) := by
  induction steps generalizing v n with
  | nil => rfl
  | cons s rest ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih s.target n

theorem Walk.append {u v w : Vertex} {es fs : List Segment} (h : Walk g u es v)
    (k : Walk g v fs w) : Walk g u (es ++ fs) w := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

theorem Walk.mem {u w : Vertex} {es : List Segment} (h : Walk g u es w) :
    ∀ e ∈ es, e ∈ g.segments := by
  induction h with
  | nil => nofun
  | cons he _ ih =>
    intro e mem
    cases mem with
    | head => exact he
    | tail _ mem => exact ih e mem

/-- The segments of a route form a walk of the graph from its start to its end. -/
theorem route_walk {v w : Vertex} {steps : List Step} {reqs : List Requirement}
    (h : Route a g v steps w reqs) : Walk g v (segments v steps) w := by
  induction h with
  | arrive => exact .nil
  | taxi hs _ ih => exact .cons hs ih
  | cross hs _ _ _ _ ih => exact .cons hs ih

theorem route_endpoint {v w : Vertex} {steps : List Step} {reqs : List Requirement}
    (h : Route a g v steps w reqs) : endpoint v steps = w := by
  induction h with
  | arrive => rfl
  | taxi _ _ ih => exact ih
  | cross _ _ _ _ _ ih => exact ih

end Demos.ATC.Routing

namespace Demos.ATC.Taxi

open Routing

theorem Leg.vertexAt_zero (l : Leg) : l.vertexAt 0 = l.start := by
  simp [Leg.vertexAt, endpoint]

theorem Leg.crossings_zero (l : Leg) : l.crossings 0 = 0 := by
  simp [Leg.crossings]

theorem Leg.getElem?_segments (l : Leg) (n : Nat) :
    l.segments[n]? = l.steps[n]?.map (Step.segment (l.vertexAt n)) :=
  Routing.getElem?_segments _ _ _

theorem Leg.vertexAt_succ {l : Leg} {n : Nat} {st : Step} (h : l.steps[n]? = some st) :
    l.vertexAt (n + 1) = st.target := by
  simp [Leg.vertexAt, List.take_add_one, h, endpoint_append, endpoint]

theorem Leg.crossings_succ {l : Leg} {n : Nat} {st : Step} (h : l.steps[n]? = some st) :
    l.crossings (n + 1) = l.crossings n + (st.crossing.map fun _ => 1).getD 0 := by
  cases st <;> simp [Leg.crossings, List.take_add_one, h, Step.crossing]

theorem judge_eq_none {e : Option Segment} {key : Key} {due : Option Key} {s : Sighting}
    (hs : ∀ x, e = some x → x.source = s.edge.source) :
    judge e key due.isSome s.edge s.closed s.grant = none ↔ Continues e key due s := by
  rcases s with ⟨ac, ⟨a, b, x⟩, closed, grant, src, time⟩
  cases e with
  | none => simp [judge, Continues]
  | some e =>
    rcases e with ⟨a', b', y⟩
    obtain rfl : a' = a := hs _ rfl
    by_cases hb : b = b'
    · subst hb
      cases x with
      | none => cases y <;> cases closed <;> simp [judge, Continues]
      | some p =>
        cases y with
        | none => simp [judge, Continues]
        | some q =>
          by_cases hp : p = q
          · subst hp
            cases closed <;> cases due <;> by_cases hg : grant = .crossing key p <;>
              simp [judge, Continues, hg]
          · have : ¬ (p.runway = q.runway ∧ p.intersection = q.intersection) := by
              rcases p with ⟨r, i⟩
              rcases q with ⟨r', i'⟩
              simpa using hp
            by_cases hr : p.runway = q.runway <;> simp_all [judge, Continues, Ne.symm hp]
    · simp [judge, Continues, hb, Ne.symm hb]

theorem judge_eq_some {e : Option Segment} {key : Key} {due : Option Key} {s : Sighting}
    {r : Reason} (hs : ∀ x, e = some x → x.source = s.edge.source) :
    judge e key due.isSome s.edge s.closed s.grant = some r ↔ Departs e key due s r := by
  rcases s with ⟨ac, ⟨a, b, x⟩, closed, grant, src, time⟩
  cases e with
  | none => cases r <;> simp [judge, Departs]
  | some e =>
    rcases e with ⟨a', b', y⟩
    obtain rfl : a' = a := hs _ rfl
    by_cases hb : b = b'
    · subst hb
      cases x with
      | none => cases y <;> cases closed <;> cases r <;> simp [judge, Departs]
      | some p =>
        cases y with
        | none => cases r <;> simp [judge, Departs]
        | some q =>
          by_cases hp : p = q
          · subst hp
            cases closed <;> cases due <;> by_cases hg : grant = .crossing key p <;>
              cases r <;> simp [judge, Departs, hg]
          · have : ¬ (p.runway = q.runway ∧ p.intersection = q.intersection) := by
              rcases p with ⟨r, i⟩
              rcases q with ⟨r', i'⟩
              simpa using hp
            by_cases hr : p.runway = q.runway <;> cases r <;>
              simp_all [judge, Departs, Ne.symm hp]
    · cases r <;> simp [judge, Departs, hb, Ne.symm hb]

/-- The monitor that tracks after `n` steps of `l`. -/
def Leg.monitor (l : Leg) (n : Nat) (due : Option Key) (t count : Nat) : Monitor :=
  ⟨l, n, l.vertexAt n, l.crossings n, due, t, count, .tracking⟩

variable {c : Config} {l l' : Leg} {n n' : Nat} {due due' : Option Key} {t t' k : Nat}
  {x : Record}

theorem expected_monitor : (l.monitor n due t k).expected = l.segments[n]? := by
  simp [Monitor.expected, Leg.monitor, Leg.getElem?_segments]

/-- The expected segment leaves the present vertex. -/
theorem Leg.source_at {e : Segment} (h : l.segments[n]? = some e) : e.source = l.vertexAt n := by
  rw [Leg.getElem?_segments] at h
  obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Step.segment_source _ _

theorem issued_iff {r : Revision} : issued (l.monitor n due t k) r = true ↔ Issued l r := by
  simp only [issued, Bool.and_eq_true, decide_eq_true_eq]
  rfl

theorem fits_iff {r : Revision} :
    fits c (l.monitor n due t k) r = true ↔ Fits c (l.vertexAt n) r := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
    validate_iff, exists_and_left]
  rfl

theorem fault_eq_none {aircraft : Aircraft} {time : Nat} :
    fault c t aircraft time = none ↔ aircraft = c.aircraft ∧ t ≤ time := by
  unfold fault
  by_cases ha : aircraft = c.aircraft <;> by_cases ht : time < t <;> simp [ha, ht] <;> omega

/-- A step of the leg: the expected segment, its target, and the crossing count after it. -/
theorem Leg.advance {s : Segment} (h : l.segments[n]? = s) :
    l.vertexAt (n + 1) = s.target ∧
      l.crossings (n + 1) = if s.crosses = none then l.crossings n else l.crossings n + 1 := by
  rw [Leg.getElem?_segments] at h
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨by rw [Leg.vertexAt_succ hst, Step.segment_target], ?_⟩
  rw [Leg.crossings_succ hst, Step.segment_crosses]
  cases st <;> simp [Step.crossing]

theorem step_monitor :
    step c (l.monitor n due t k) x = { advance c (l.monitor n due t k) x with count := k + 1 } :=
  rfl

theorem next_advance (h : Next c l n due t x l' n' due' t') :
    advance c (l.monitor n due t k) x = l'.monitor n' due' t' k := by
  cases h with
  | moved s ha ht hc =>
    have hsrc : s.edge.source = l.vertexAt n := Leg.source_at hc.1
    have hj : judge (l.monitor n due t k).expected ((l.monitor n due t k).key c)
        (l.monitor n due t k).due.isSome s.edge s.closed s.grant = none := by
      rw [expected_monitor]
      exact (judge_eq_none fun e he => by rw [Leg.source_at he, hsrc]).mpr hc
    obtain ⟨hv, hk⟩ := Leg.advance hc.1
    have hf : fault c (l.monitor n due t k).clock s.aircraft s.time = none :=
      fault_eq_none.mpr ⟨ha, ht⟩
    have hp : ¬ s.edge.source ≠ (l.monitor n due t k).present := fun h => h hsrc
    simp only [advance, hf, hp, ite_false, observe, hj]
    by_cases hx : s.edge.crosses = none <;>
      simp [hx, hv, hk, Leg.monitor, Monitor.key, Leg.key]
  | revised r ha ht hr =>
    have hf : fault c (l.monitor n due t k).clock r.aircraft r.time = none :=
      fault_eq_none.mpr ⟨ha, ht⟩
    have hi := issued_iff (n := n) (k := k) (due := due) (t := t) |>.mpr hr.1
    have hy := fits_iff (c := c) (k := k) (due := due) (t := t) |>.mpr hr.2
    simp only [advance, hf, hi, hy, ite_true]
    simp [Leg.monitor, Revision.leg, Leg.vertexAt_zero, Leg.crossings_zero, hr.2.1]
  | ignored r ha ht hr =>
    have hf : fault c (l.monitor n due t k).clock r.aircraft r.time = none :=
      fault_eq_none.mpr ⟨ha, ht⟩
    have hi : issued (l.monitor n due t k) r = false := by
      cases hb : issued (l.monitor n due t k) r
      · rfl
      · exact absurd (issued_iff.mp hb) hr
    simp only [advance, hf, hi]
    rfl
  | reported key time ha ht =>
    have hf : fault c (l.monitor n due t k).clock key.aircraft t' = none :=
      fault_eq_none.mpr ⟨ha, ht⟩
    simp only [advance, hf]
    rfl

theorem next_step (h : Next c l n due t x l' n' due' t') (k : Nat) :
    step c (l.monitor n due t k) x = l'.monitor n' due' t' (k + 1) := by
  rw [step_monitor, next_advance h]
  rfl

/-- The status after one record from a tracking monitor, by the cases of the record. -/
theorem status_step :
    (step c (l.monitor n due t k) x).status =
      match x with
      | .moved s =>
        match fault c t s.aircraft s.time with
        | some y => .unknown k y
        | none =>
          if s.edge.source ≠ l.vertexAt n then .unknown k .discontinuity
          else
            match judge l.segments[n]? (l.key c n) due.isSome s.edge s.closed s.grant with
            | some r => .deviated k r
            | none => .tracking
      | .revised r =>
        match fault c t r.aircraft r.time with
        | some y => .unknown k y
        | none =>
          if issued (l.monitor n due t k) r then
            if fits c (l.monitor n due t k) r then .tracking else .unknown k .unvalidated
          else .tracking
      | .reported key time =>
        match fault c t key.aircraft time with
        | some y => .unknown k y
        | none => .tracking
      | .gap _ _ => .unknown k .gap := by
  rw [step_monitor]
  have clock : (l.monitor n due t k).clock = t := rfl
  have present : (l.monitor n due t k).present = l.vertexAt n := rfl
  cases x with
  | moved s =>
    simp only [advance, clock, present]
    cases fault c t s.aircraft s.time with
    | some y => rfl
    | none =>
      simp only
      split
      · rfl
      · simp only [observe]
        rw [expected_monitor]
        cases hj : judge l.segments[n]? (l.key c n) due.isSome s.edge s.closed s.grant with
        | some r => simp only [Leg.monitor, Monitor.key, Leg.key] at hj ⊢; simp [hj]
        | none =>
          simp only [Leg.monitor, Monitor.key, Leg.key] at hj ⊢
          simp only [hj]
          split <;> rfl
  | revised r =>
    simp only [advance, clock]
    cases fault c t r.aircraft r.time with
    | some y => rfl
    | none =>
      simp only
      split
      · split <;> rfl
      · rfl
  | reported key time =>
    simp only [advance, clock]
    cases fault c t key.aircraft time with
    | some y => rfl
    | none => rfl
  | gap => rfl

theorem step_tracking (h : (step c (l.monitor n due t k) x).status = .tracking) :
    ∃ l' n' due' t', Next c l n due t x l' n' due' t' := by
  rw [status_step] at h
  cases x with
  | moved s =>
    cases hf : fault c t s.aircraft s.time with
    | some y => simp [hf] at h
    | none =>
      obtain ⟨ha, ht⟩ := fault_eq_none.mp hf
      by_cases hs : s.edge.source = l.vertexAt n
      · cases hj : judge l.segments[n]? (l.key c n) due.isSome s.edge s.closed s.grant with
        | some r => simp [hf, hs, hj] at h
        | none =>
          refine ⟨_, _, _, _, .moved s ha ht ((judge_eq_none ?_).mp hj)⟩
          intro e he
          rw [Leg.source_at he, hs]
      · simp [hf, hs] at h
  | revised r =>
    cases hf : fault c t r.aircraft r.time with
    | some y => simp [hf] at h
    | none =>
      obtain ⟨ha, ht⟩ := fault_eq_none.mp hf
      by_cases hi : Issued l r
      · by_cases hy : Fits c (l.vertexAt n) r
        · exact ⟨_, _, _, _, .revised r ha ht ⟨hi, hy⟩⟩
        · have hi' := issued_iff (n := n) (k := k) (due := due) (t := t) |>.mpr hi
          have hy' : fits c (l.monitor n due t k) r = false := by
            cases hb : fits c (l.monitor n due t k) r
            · rfl
            · exact absurd (fits_iff.mp hb) hy
          simp [hf, hi', hy'] at h
      · exact ⟨_, _, _, _, .ignored r ha ht hi⟩
  | reported key time =>
    cases hf : fault c t key.aircraft time with
    | some y => simp [hf] at h
    | none =>
      obtain ⟨ha, ht⟩ := fault_eq_none.mp hf
      exact ⟨_, _, _, _, .reported key time ha ht⟩
  | gap => simp at h

theorem step_deviated {j : Nat} {r : Reason} :
    (step c (l.monitor n due t k) x).status = .deviated j r ↔
      j = k ∧ ∃ s, x = .moved s ∧ s.aircraft = c.aircraft ∧ t ≤ s.time ∧
        s.edge.source = l.vertexAt n ∧ Departs l.segments[n]? (l.key c n) due s r := by
  rw [status_step]
  cases x with
  | moved s =>
    cases hf : fault c t s.aircraft s.time with
    | some y =>
      simp only [hf, reduceCtorEq, false_iff]
      rintro ⟨_, s', hs, ha, ht, _⟩
      cases hs
      rw [fault_eq_none.mpr ⟨ha, ht⟩] at hf
      cases hf
    | none =>
      obtain ⟨ha, ht⟩ := fault_eq_none.mp hf
      by_cases hsrc : s.edge.source = l.vertexAt n
      · have hs : ∀ e, l.segments[n]? = some e → e.source = s.edge.source := fun e he => by
          rw [Leg.source_at he, hsrc]
        cases hj : judge l.segments[n]? (l.key c n) due.isSome s.edge s.closed s.grant with
        | some r' =>
          simp only [hf, hsrc, hj, ne_eq, not_true_eq_false, ite_false, Status.deviated.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨rfl, s, rfl, ha, ht, hsrc, (judge_eq_some hs).mp hj⟩
          · rintro ⟨rfl, s', hs', -, -, -, hd⟩
            cases hs'
            have := (judge_eq_some hs).mpr hd
            rw [hj] at this
            exact ⟨rfl, Option.some.inj this⟩
        | none =>
          simp only [hf, hsrc, hj, ne_eq, not_true_eq_false, ite_false, reduceCtorEq, false_iff]
          rintro ⟨-, s', hs', -, -, -, hd⟩
          cases hs'
          have := (judge_eq_some hs).mpr hd
          rw [hj] at this
          cases this
      · simp only [hf, hsrc, ne_eq, not_false_eq_true, ite_true, reduceCtorEq, false_iff]
        rintro ⟨-, s', hs', -, -, h, -⟩
        cases hs'
        exact hsrc h
  | revised r =>
    constructor
    · cases hf : fault c t r.aircraft r.time
      · simp only [hf]
        split
        · split <;> simp
        · simp
      · simp [hf]
    · rintro ⟨_, s, hs, _⟩
      cases hs
  | reported key time =>
    constructor
    · cases hf : fault c t key.aircraft time <;> simp [hf]
    · rintro ⟨_, s, hs, _⟩
      cases hs
  | gap =>
    constructor
    · simp
    · rintro ⟨_, s, hs, _⟩
      cases hs

theorem step_unknown {j : Nat} {y : Cause} :
    (step c (l.monitor n due t k) x).status = .unknown j y ↔ j = k ∧ Faulty c l n t x y := by
  rw [status_step]
  cases x with
  | moved s =>
    unfold fault
    by_cases ha : s.aircraft = c.aircraft
    · by_cases ht : s.time < t
      · cases y <;> simp [ha, ht, Faulty, eq_comm] <;> intros <;> omega
      · by_cases hs : s.edge.source = l.vertexAt n
        · simp only [ha, ht, hs, ne_eq, not_true_eq_false, ite_false]
          cases judge l.segments[n]? (l.key c n) due.isSome s.edge s.closed s.grant <;>
            cases y <;> simp [Faulty, ha, ht, hs]
        · cases y <;> simp [Faulty, ha, ht, hs, eq_comm] <;> omega
    · cases y <;> simp [ha, Faulty, eq_comm]
  | revised r =>
    unfold fault
    by_cases ha : r.aircraft = c.aircraft
    · by_cases ht : r.time < t
      · cases y <;> simp [ha, ht, Faulty, eq_comm] <;> intros <;> omega
      · simp only [ha, ht, ne_eq, not_true_eq_false, ite_false]
        by_cases hi : Issued l r
        · have hi' := issued_iff (n := n) (k := k) (due := due) (t := t) |>.mpr hi
          by_cases hy : Fits c (l.vertexAt n) r
          · have hy' := fits_iff (c := c) (k := k) (due := due) (t := t) |>.mpr hy
            cases y <;> simp [Faulty, hi', hy', ha, hy] <;> omega
          · have hy' : fits c (l.monitor n due t k) r = false := by
              cases hb : fits c (l.monitor n due t k) r
              · rfl
              · exact absurd (fits_iff.mp hb) hy
            cases y <;> simp [Faulty, hi', hy', ha, hi, hy, eq_comm] <;> omega
        · have hi' : issued (l.monitor n due t k) r = false := by
            cases hb : issued (l.monitor n due t k) r
            · rfl
            · exact absurd (issued_iff.mp hb) hi
          cases y <;> simp [Faulty, hi', ha, hi] <;> omega
    · cases y <;> simp [ha, Faulty, eq_comm]
  | reported key time =>
    unfold fault
    by_cases ha : key.aircraft = c.aircraft <;> by_cases ht : time < t <;>
      cases y <;> simp [ha, ht, Faulty, eq_comm]
  | gap => cases y <;> simp [Faulty, eq_comm]

private theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) (xs : List α) : motive xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons x ys ih => rw [List.reverse_cons]; exact snoc _ _ ih

variable {rs : List Record}

theorem run_append (c : Config) (rs : List Record) (x : Record) :
    run c (rs ++ [x]) = step c (run c rs) x :=
  List.foldl_append

theorem step_settled {m : Monitor} (h : m.status ≠ .tracking) (x : Record) :
    (step c m x).status = m.status := by
  unfold step
  split
  · contradiction
  · rfl

theorem run_settled (h : (run c rs).status ≠ .tracking) (more : List Record) :
    (run c (rs ++ more)).status = (run c rs).status := by
  induction more using snoc_induction with
  | nil => rw [List.append_nil]
  | snoc xs x ih =>
    rw [← List.append_assoc, run_append, step_settled (ih ▸ h), ih]

theorem tracks_run (h : Tracks c rs l n due t) : run c rs = l.monitor n due t rs.length := by
  induction h with
  | start => rfl
  | next _ hn ih => rw [run_append, ih, next_step hn, List.length_append, List.length_singleton]

theorem run_tracks (h : (run c rs).status = .tracking) :
    ∃ l n due t, Tracks c rs l n due t := by
  induction rs using snoc_induction with
  | nil => exact ⟨_, _, _, _, .start⟩
  | snoc xs x ih =>
    rw [run_append] at h
    by_cases hx : (run c xs).status = .tracking
    · obtain ⟨l, n, due, t, hl⟩ := ih hx
      rw [tracks_run hl] at h
      obtain ⟨l', n', due', t', hn⟩ := step_tracking h
      exact ⟨l', n', due', t', .next hl hn⟩
    · rw [step_settled hx] at h
      contradiction

theorem tracks_iff : Tracks c rs l n due t ↔ run c rs = l.monitor n due t rs.length := by
  refine ⟨tracks_run, fun h => ?_⟩
  obtain ⟨l', n', due', t', hl⟩ := run_tracks (h ▸ rfl : (run c rs).status = .tracking)
  rw [tracks_run hl] at h
  simp only [Leg.monitor, Monitor.mk.injEq] at h
  obtain ⟨rfl, rfl, -, -, rfl, rfl, -⟩ := h
  exact hl

/-- `Tracks` determines the leg, the steps, the due report, and the time. -/
theorem tracks_unique {l' : Leg} {n' : Nat} {due' : Option Key} {t' : Nat}
    (h : Tracks c rs l n due t) (h' : Tracks c rs l' n' due' t') :
    l = l' ∧ n = n' ∧ due = due' ∧ t = t' := by
  have := (tracks_run h).symm.trans (tracks_run h')
  simp only [Leg.monitor, Monitor.mk.injEq] at this
  obtain ⟨hl, hn, -, -, hd, ht, -⟩ := this
  exact ⟨hl, hn, hd, ht⟩

theorem lt_of_getElem? {k : Nat} {y : Record} (h : rs[k]? = some y) : k < rs.length := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
  exact hk

theorem length_take_of_getElem? {k : Nat} {y : Record} (h : rs[k]? = some y) :
    (rs.take k).length = k := by
  have := lt_of_getElem? h
  simp [List.length_take]; omega

theorem take_succ_of_getElem? {k : Nat} {y : Record} (h : rs[k]? = some y) :
    rs.take (k + 1) = rs.take k ++ [y] := by
  rw [List.take_add_one, h]
  rfl

/-- A status other than `tracking` comes from the first record that the monitor does not accept
as progress. -/
theorem run_first {st : Status} (hst : st ≠ .tracking) :
    (run c rs).status = st ↔ ∃ k y, rs[k]? = some y ∧ (run c (rs.take k)).status = .tracking ∧
      (step c (run c (rs.take k)) y).status = st := by
  constructor
  · intro h
    induction rs using snoc_induction with
    | nil => exact absurd h.symm hst
    | snoc xs x ih =>
      rw [run_append] at h
      by_cases hx : (run c xs).status = .tracking
      · refine ⟨xs.length, x, by simp, ?_, ?_⟩ <;>
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        · exact hx
        · exact h
      · rw [step_settled hx] at h
        obtain ⟨k, y, hk, ht, hs⟩ := ih h
        have hlt : k < xs.length := lt_of_getElem? hk
        refine ⟨k, y, by rw [List.getElem?_append_left hlt]; exact hk, ?_, ?_⟩ <;>
          rw [List.take_append_of_le_length (by omega)]
        · exact ht
        · exact hs
  · rintro ⟨k, y, hk, ht, hs⟩
    have split : rs = rs.take (k + 1) ++ rs.drop (k + 1) := (List.take_append_drop _ _).symm
    rw [split, run_settled, take_succ_of_getElem? hk, run_append, hs]
    rw [take_succ_of_getElem? hk, run_append, hs]
    exact hst

/-- The monitor's status is the status that the records establish, for every list of records and
therefore for every prefix of one. -/
theorem run_iff (c : Config) (rs : List Record) (st : Status) :
    (run c rs).status = st ↔ Judged c rs st := by
  cases st with
  | tracking =>
    constructor
    · exact run_tracks
    · rintro ⟨l, n, due, t, h⟩
      rw [tracks_run h]
      rfl
  | deviated k r =>
    rw [run_first (by nofun)]
    constructor
    · rintro ⟨j, y, hj, ht, hs⟩
      obtain ⟨l, n, due, t, hl⟩ := run_tracks ht
      rw [tracks_run hl, step_deviated, length_take_of_getElem? hj] at hs
      obtain ⟨rfl, s, rfl, ha, hti, hd⟩ := hs
      exact ⟨l, n, due, t, s, hl, hj, ha, hti, hd⟩
    · rintro ⟨l, n, due, t, s, hl, hk, ha, hti, hd⟩
      refine ⟨k, _, hk, by rw [tracks_run hl]; rfl, ?_⟩
      rw [tracks_run hl, step_deviated, length_take_of_getElem? hk]
      exact ⟨rfl, s, rfl, ha, hti, hd⟩
  | unknown k y =>
    rw [run_first (by nofun)]
    constructor
    · rintro ⟨j, x, hj, ht, hs⟩
      obtain ⟨l, n, due, t, hl⟩ := run_tracks ht
      rw [tracks_run hl, step_unknown, length_take_of_getElem? hj] at hs
      obtain ⟨rfl, hf⟩ := hs
      exact ⟨l, n, due, t, x, hl, hj, hf⟩
    · rintro ⟨l, n, due, t, x, hl, hk, hf⟩
      refine ⟨k, x, hk, by rw [tracks_run hl]; rfl, ?_⟩
      rw [tracks_run hl, step_unknown, length_take_of_getElem? hk]
      exact ⟨rfl, hf⟩

theorem prefix_iff (c : Config) (rs : List Record) (k : Nat) (st : Status) :
    (run c (rs.take k)).status = st ↔ Judged c (rs.take k) st :=
  run_iff c _ st

/-- The result after a prefix depends on that prefix alone, since `run` is a left fold: records
appended later, a revision among them, leave it unchanged.  The theorem holds by the construction
of `run`; `deviated_append` and `sighting_continues` state what appended records cannot change. -/
theorem prefix_results (more : List Record) {k : Nat} (hk : k ≤ rs.length) :
    run c ((rs ++ more).take k) = run c (rs.take k) := by
  rw [List.take_append_of_le_length hk]

/-- A status other than `tracking` at a prefix is the status of every longer prefix. -/
theorem prefix_stable {j k : Nat} (hjk : j ≤ k) (h : (run c (rs.take j)).status ≠ .tracking) :
    (run c (rs.take k)).status = (run c (rs.take j)).status := by
  have split : rs.take k = rs.take j ++ (rs.take k).drop j := by
    conv => lhs; rw [← List.take_append_drop j (rs.take k)]
    rw [List.take_take, Nat.min_eq_left hjk]
  rw [split, run_settled h]

/-- Records appended after a deviation leave it in place. -/
theorem deviated_append {k : Nat} {r : Reason} (h : (run c rs).status = .deviated k r)
    (more : List Record) : (run c (rs ++ more)).status = .deviated k r := by
  rw [run_settled (by rw [h]; nofun), h]

theorem judged_append {k : Nat} {r : Reason} (h : Judged c rs (.deviated k r))
    (more : List Record) : Judged c (rs ++ more) (.deviated k r) :=
  (run_iff c _ _).mp (deviated_append ((run_iff c rs _).mpr h) more)

/-- The records establish one status. -/
theorem judged_unique {st st' : Status} (h : Judged c rs st) (h' : Judged c rs st') : st = st' :=
  ((run_iff c rs st).mpr h).symm.trans ((run_iff c rs st').mpr h')

/-- Before a deviation, every prefix tracks. -/
theorem deviated_first {k : Nat} {r : Reason} (h : Judged c rs (.deviated k r)) {j : Nat}
    (hj : j ≤ k) : (run c (rs.take j)).status = .tracking := by
  obtain ⟨l, n, due, t, s, hl, -⟩ := h
  have hk : (run c (rs.take k)).status = .tracking := by rw [tracks_run hl]; rfl
  refine Decidable.byContradiction fun hn => hn ?_
  rw [prefix_stable hj hn] at hk
  exact hk

/-- A gap establishes no deviation: a deviation after a gap is a deviation of the records before
it. -/
theorem gap_not_deviated {p q : List Record} {src : Source} {time k : Nat} {r : Reason}
    (h : (run c (p ++ .gap src time :: q)).status = .deviated k r) :
    (run c p).status = .deviated k r := by
  by_cases hp : (run c p).status = .tracking
  · obtain ⟨l, n, due, t, hl⟩ := run_tracks hp
    have hg : (run c (p ++ [.gap src time])).status = .unknown p.length .gap := by
      rw [run_append, tracks_run hl, step_unknown]
      exact ⟨rfl, rfl⟩
    rw [show p ++ .gap src time :: q = p ++ [.gap src time] ++ q by simp,
      run_settled (by rw [hg]; nofun), hg] at h
    cases h
  · rw [← List.singleton_append, ← List.append_assoc, run_settled, run_settled hp] at h
    · exact h
    · rw [run_settled hp]; exact hp


theorem edges_append (rs xs : List Record) : edges (rs ++ xs) = edges rs ++ edges xs :=
  List.filterMap_append

theorem crossingGrants_append (rs xs : List Record) :
    crossingGrants (rs ++ xs) = crossingGrants rs ++ crossingGrants xs :=
  List.filterMap_append

theorem filterMap_at {α β : Type} {f : α → Option β} {xs : List α} {n : Nat} {a : α} {b : β}
    (h : xs[n]? = some a) (hf : f a = some b) :
    (xs.filterMap f)[((xs.take n).filterMap f).length]? = some b := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have split : xs = xs.take n ++ xs[n] :: xs.drop (n + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  calc (xs.filterMap f)[((xs.take n).filterMap f).length]?
      = ((xs.take n ++ xs[n] :: xs.drop (n + 1)).filterMap f)[
          ((xs.take n).filterMap f).length]? := by rw [← split]
    _ = some b := by
      rw [List.filterMap_append, List.filterMap_cons, hf]
      simp

/-- The crossing at step `n` of a route is its requirement at the position of the crossings
before it. -/
theorem Leg.requirement {a : Airport} {g : Graph} {reqs : List Requirement} {w : Vertex}
    {cr : RunwayCrossing} (hr : Route a g l.start l.steps l.goal reqs)
    (h : l.steps[n]? = some (.cross w cr)) :
    ∃ q, reqs[l.crossings n]? = some q ∧ q.crossing = cr := by
  have := congrArg (·[l.crossings n]?) (crossings_eq hr)
  simp only [List.getElem?_map] at this
  rw [Leg.crossings, filterMap_at (f := Step.crossing) h rfl] at this
  obtain ⟨q, hq, hc⟩ := Option.map_eq_some_iff.mp this
  exact ⟨q, hq, hc⟩

theorem Leg.length_grants (reqs : List Requirement) : (l.grants c reqs).length = reqs.length :=
  List.length_mapIdx

theorem Leg.grants_take_succ {reqs : List Requirement} {k : Nat} {q : Requirement}
    (h : reqs[k]? = some q) :
    (l.grants c reqs).take (k + 1) =
      (l.grants c reqs).take k ++ [.crossing ⟨c.aircraft, l.number, k⟩ q.crossing.point] := by
  rw [List.take_add_one, Leg.grants, List.getElem?_mapIdx, h]
  rfl

theorem Leg.mem_segments {a : Airport} {g : Graph} {reqs : List Requirement} {e : Segment}
    (hr : Route a g l.start l.steps l.goal reqs) (h : l.segments[n]? = some e) :
    e ∈ g.segments :=
  (route_walk hr).mem e (List.mem_of_getElem? h)

theorem Leg.segment_at {e : Segment} (h : l.segments[n]? = some e) :
    ∃ st, l.steps[n]? = some st ∧ st.segment (l.vertexAt n) = e := by
  rw [Leg.getElem?_segments] at h
  exact Option.map_eq_some_iff.mp h

theorem Leg.take_segments_succ {e : Segment} (h : l.segments[n]? = some e) :
    l.segments.take (n + 1) = l.segments.take n ++ [e] := by
  rw [List.take_add_one, h]
  rfl

theorem Leg.lt_length {e : Segment} (h : l.segments[n]? = some e) : n < l.steps.length := by
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.mp h
  simpa [Leg.segments, length_segments] using hn

/-- What the records establish about the route: the steps taken lie within the leg, the sightings
of the stream form a walk of the graph from the origin to the present vertex, and either no route
has taken effect and no sighting has occurred, or the leg comes from an admitted, authorized
revision of the aircraft whose route is validated, and the sightings after that revision
traverse the first `n` segments of the route, the crossings among them under the grants of their
visits in order. -/
theorem tracks_leg (h : Tracks c rs l n due t) :
    n ≤ l.steps.length ∧ Walk c.graph c.origin (edges rs) (l.vertexAt n) ∧
      (l = .hold c.origin ∧ n = 0 ∧ edges rs = [] ∨
        ∃ pre r post reqs, rs = pre ++ .revised r :: post ∧ r.leg = l ∧ r.aircraft = c.aircraft ∧
          r.authorized = true ∧ c.graph.airport = c.airport.name ∧
          Route c.airport c.graph l.start l.steps l.goal reqs ∧
          edges post = l.segments.take n ∧
          crossingGrants post = (l.grants c reqs).take (l.crossings n)) := by
  induction h with
  | start => exact ⟨Nat.le_refl _, .nil, .inl ⟨rfl, rfl, rfl⟩⟩
  | @next rs l l' n n' due due' t t' x _ hn ih =>
    obtain ⟨hle, walk, leg⟩ := ih
    cases hn with
    | moved s ha ht hc =>
      obtain ⟨he, hcl, hg⟩ := hc
      obtain ⟨hv, hk⟩ := Leg.advance he
      obtain ⟨st, hst, hseg⟩ := Leg.segment_at he
      have hsrc : s.edge.source = l.vertexAt n := by rw [← hseg, Step.segment_source]
      have hlt := Leg.lt_length he
      rcases leg with
        ⟨rfl, -, -⟩ | ⟨pre, r, post, reqs, rfl, hr, hra, hau, hair, route, hedges, hgr⟩
      · simp [Leg.hold, Leg.segments, segments] at he
      · refine ⟨hlt, ?_,
          .inr ⟨pre, r, post ++ [.moved s], reqs, by simp, hr, hra, hau, hair, route, ?_, ?_⟩⟩
        · rw [edges_append, hv]
          refine walk.append ?_
          rw [← hsrc]
          exact .cons (Leg.mem_segments route he) .nil
        · rw [edges_append, hedges, Leg.take_segments_succ he]
          rfl
        · rw [crossingGrants_append, hgr, hk]
          by_cases hx : s.edge.crosses = none
          · simp [crossingGrants, hx]
          · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hx
            obtain ⟨-, hgrant⟩ := hg p hp
            cases st with
            | taxi w => rw [← hseg] at hp; cases hp
            | cross w cr =>
              obtain ⟨q, hq, hqc⟩ := Leg.requirement route hst
              rw [← hseg] at hp
              simp only [Step.segment, Option.some.injEq] at hp
              rw [ite_eq_right hx, Leg.grants_take_succ hq, hqc, hp]
              simp [crossingGrants, hx, hgrant, Leg.key]
    | revised r ha ht hr =>
      obtain ⟨⟨hau, -⟩, hstart, hair, reqs, route⟩ := hr
      refine ⟨Nat.zero_le _, ?_, .inr ⟨rs, r, [], reqs, rfl, rfl, ha, hau, hair, route, rfl, ?_⟩⟩
      · rw [edges_append]
        simpa [edges, Revision.leg, Leg.vertexAt_zero, hstart] using walk
      · simp [crossingGrants, Leg.crossings_zero]
    | ignored r ha ht hr =>
      refine ⟨hle, by rw [edges_append]; simpa [edges] using walk, ?_⟩
      rcases leg with
        ⟨rfl, rfl, he⟩ | ⟨pre, r', post, reqs, rfl, hr', hra, hau, hair, route, hedges, hgr⟩
      · exact .inl ⟨rfl, rfl, by rw [edges_append, he]; rfl⟩
      · refine .inr
          ⟨pre, r', post ++ [.revised r], reqs, by simp, hr', hra, hau, hair, route, ?_, ?_⟩
        · rw [edges_append, hedges]; simp [edges]
        · rw [crossingGrants_append, hgr]; simp [crossingGrants]
    | reported key time hk ht =>
      refine ⟨hle, by rw [edges_append]; simpa [edges] using walk, ?_⟩
      rcases leg with
        ⟨rfl, rfl, he⟩ | ⟨pre, r', post, reqs, rfl, hr', hra, hau, hair, route, hedges, hgr⟩
      · exact .inl ⟨rfl, rfl, by rw [edges_append, he]; rfl⟩
      · refine .inr
          ⟨pre, r', post ++ [.reported key t'], reqs, by simp, hr', hra, hau, hair, route, ?_, ?_⟩
        · rw [edges_append, hedges]; simp [edges]
        · rw [crossingGrants_append, hgr]; simp [crossingGrants]

theorem Leg.crossings_length {a : Airport} {g : Graph} {reqs : List Requirement}
    (hr : Route a g l.start l.steps l.goal reqs) : l.crossings l.steps.length = reqs.length := by
  have := congrArg List.length (crossings_eq hr)
  rw [List.length_map] at this
  rw [Leg.crossings, List.take_length, ← this]

theorem Leg.vertexAt_length {a : Airport} {g : Graph} {reqs : List Requirement}
    (hr : Route a g l.start l.steps l.goal reqs) : l.vertexAt l.steps.length = l.goal := by
  rw [Leg.vertexAt, List.take_length, route_endpoint hr]

theorem complete_iff : (run c rs).complete = true ↔
    ∃ l due t, l.number ≠ 0 ∧ Tracks c rs l l.steps.length due t := by
  constructor
  · intro h
    simp only [Monitor.complete, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hs, hn⟩, hk⟩ := h
    obtain ⟨l, n, due, t, hl⟩ := run_tracks hs
    rw [tracks_run hl] at hn hk
    simp only [Leg.monitor] at hn hk
    subst hk
    exact ⟨l, due, t, hn, hl⟩
  · rintro ⟨l, due, t, hn, hl⟩
    rw [tracks_run hl]
    simp [Monitor.complete, Leg.monitor, hn]

/-- A complete leg traverses exactly its validated route.  The revision that started it is an
authorized record of the stream for the aircraft, the route from its start to its goal is a
route of the graph, the sightings after the revision traverse its segments in order, each
crossing under the grant of its visit at the point of its requirement, and the aircraft is at the
goal.  The sightings of the whole stream form a walk of the graph from the origin to the goal. -/
theorem complete_trip (h : (run c rs).complete = true) :
    ∃ pre r post reqs, rs = pre ++ .revised r :: post ∧ r.leg = (run c rs).leg ∧
      r.aircraft = c.aircraft ∧ r.authorized = true ∧ c.graph.airport = c.airport.name ∧
      Route c.airport c.graph r.start r.steps r.goal reqs ∧
      edges post = segments r.start r.steps ∧ crossingGrants post = r.leg.grants c reqs ∧
      (run c rs).present = r.goal ∧ Walk c.graph c.origin (edges rs) r.goal := by
  obtain ⟨l, due, t, hn, hl⟩ := complete_iff.mp h
  obtain ⟨-, walk, leg⟩ := tracks_leg hl
  rcases leg with ⟨rfl, -, -⟩ | ⟨pre, r, post, reqs, hrs, rfl, hra, hau, hair, route, hedges, hgr⟩
  · exact absurd rfl hn
  · have hlen : (Revision.leg r).segments.length = r.steps.length := length_segments _ _
    rw [tracks_run hl]
    refine ⟨pre, r, post, reqs, hrs, rfl, hra, hau, hair, route, ?_, ?_, ?_, ?_⟩
    · rw [hedges, List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _)]
      rfl
    · rw [hgr, Leg.crossings_length route, ← Leg.length_grants (c := c), List.take_length]
    · exact Leg.vertexAt_length route
    · have : r.leg.vertexAt r.leg.steps.length = r.goal := Leg.vertexAt_length route
      rw [this] at walk
      exact walk

def Grant.key? : Grant → Option Key
  | .crossing k _ => some k
  | _ => none

/-- The keys of the grants of the crossing sightings, in order. -/
def grantKeys (rs : List Record) : List Key := (crossingGrants rs).filterMap Grant.key?

theorem grantKeys_append (rs xs : List Record) :
    grantKeys (rs ++ xs) = grantKeys rs ++ grantKeys xs := by
  simp [grantKeys, crossingGrants_append, List.filterMap_append]

/-- The keys that crossings have used are distinct, belong to the aircraft, and precede the key of
the next crossing visit: an earlier revision, or an earlier visit of the leg in force. -/
theorem tracks_keys (h : Tracks c rs l n due t) :
    (grantKeys rs).Nodup ∧ ∀ k ∈ grantKeys rs, k.aircraft = c.aircraft ∧
      (k.revision < l.number ∨ k.revision = l.number ∧ k.ordinal < l.crossings n) := by
  induction h with
  | start => exact ⟨.nil, nofun⟩
  | @next rs l l' n n' due due' t t' x _ hn ih =>
    obtain ⟨nodup, bound⟩ := ih
    cases hn with
    | moved s ha ht hc =>
      obtain ⟨he, -, hg⟩ := hc
      obtain ⟨-, hk⟩ := Leg.advance he
      rw [grantKeys_append, hk]
      by_cases hx : s.edge.crosses = none
      · simp only [hx, ite_true]
        have : grantKeys [.moved s] = [] := by simp [grantKeys, crossingGrants, hx]
        rw [this, List.append_nil]
        exact ⟨nodup, bound⟩
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hx
        obtain ⟨-, hgrant⟩ := hg p hp
        have : grantKeys [.moved s] = [l.key c n] := by
          simp [grantKeys, crossingGrants, hx, hgrant, Grant.key?]
        simp only [this, hx, ite_false]
        refine ⟨List.nodup_append.mpr ⟨nodup, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, ?_⟩, ?_⟩
        · intro k hk k' hk' heq
          rw [List.mem_singleton] at hk'
          subst hk' heq
          rcases (bound _ hk).2 with h | ⟨-, h⟩ <;> simp [Leg.key] at h
        · intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨hac, hb⟩ := bound k hk
            exact ⟨hac, by omega⟩
          · rw [List.mem_singleton] at hk
            subst hk
            exact ⟨rfl, .inr ⟨rfl, Nat.lt_succ_self _⟩⟩
    | revised r ha ht hr =>
      have : grantKeys [.revised r] = [] := rfl
      rw [grantKeys_append, this, List.append_nil]
      refine ⟨nodup, fun k hk => ⟨(bound k hk).1, .inl ?_⟩⟩
      have := hr.1.2
      rcases (bound k hk).2 with h | ⟨h, -⟩ <;> simp [Revision.leg] <;> omega
    | ignored r ha ht hr =>
      have : grantKeys [.revised r] = [] := rfl
      rw [grantKeys_append, this, List.append_nil]
      exact ⟨nodup, bound⟩
    | reported key time hk ht =>
      have : grantKeys [.reported key t'] = [] := rfl
      rw [grantKeys_append, this, List.append_nil]
      exact ⟨nodup, bound⟩

theorem tracking_of_append {more : List Record}
    (h : (run c (rs ++ more)).status = .tracking) : (run c rs).status = .tracking :=
  Decidable.byContradiction fun hn => hn (run_settled hn more ▸ h)

/-- The last record of a tracking stream is one step of `Next` from the state before it. -/
theorem tracks_last {x : Record} (h : (run c (rs ++ [x])).status = .tracking) :
    ∃ l n due t, Tracks c rs l n due t ∧ ∃ l' n' due' t', Next c l n due t x l' n' due' t' := by
  obtain ⟨l, n, due, t, hl⟩ := run_tracks (tracking_of_append h)
  rw [run_append, tracks_run hl] at h
  exact ⟨l, n, due, t, hl, step_tracking h⟩

/-- A crossing that continues the route is under the grant of the current visit at the crossing's
point, with no completion report due, and no earlier crossing of the stream used that key.  A
reservation, a grant of an earlier revision or visit, a grant at another point, and a grant to
another aircraft all differ from this grant. -/
theorem crossing_grant {s : Sighting} {p : Point}
    (h : (run c (rs ++ [.moved s])).status = .tracking) (hp : s.edge.crosses = some p) :
    s.grant = .crossing ((run c rs).key c) p ∧ (run c rs).due = none ∧
      (run c rs).key c ∉ grantKeys rs := by
  obtain ⟨l, n, due, t, hl, l', n', due', t', hn⟩ := tracks_last h
  rw [tracks_run hl]
  cases hn with
  | moved _ _ _ hc =>
    obtain ⟨hd, hg⟩ := hc.2.2 p hp
    refine ⟨hg, hd, fun hk => ?_⟩
    rcases ((tracks_keys hl).2 _ hk).2 with h | ⟨-, h⟩ <;>
      simp [Monitor.key, Leg.monitor] at h

theorem step_revised_due (m : Monitor) (r : Revision) : (step c m (.revised r)).due = m.due := by
  unfold step
  split
  · show (advance c m (.revised r)).due = m.due
    simp only [advance]
    cases fault c m.clock r.aircraft r.time with
    | some y => rfl
    | none =>
      simp only
      split
      · split <;> rfl
      · rfl
  · rfl

/-- A revision leaves the outstanding completion report in place. -/
theorem revised_due (r : Revision) : (run c (rs ++ [.revised r])).due = (run c rs).due := by
  rw [run_append, step_revised_due]

theorem due_kept {A mid : List Record} {key : Key}
    (h : (run c (A ++ mid)).status = .tracking) (hA : (run c A).due = some key)
    (hm : ∀ time, .reported key time ∉ mid) : (run c (A ++ mid)).due = some key := by
  induction mid using snoc_induction with
  | nil => rw [List.append_nil]; exact hA
  | snoc ys y ih =>
    rw [← List.append_assoc] at h ⊢
    have hys := ih (tracking_of_append h) fun time hy => hm time (List.mem_append_left _ hy)
    obtain ⟨l, n, due, t, hl, l', n', due', t', hn⟩ := tracks_last h
    obtain ⟨l₂, n₂, due₂, t₂, hl₂⟩ := run_tracks h
    have := (tracks_unique hl₂ (.next hl hn))
    rw [tracks_run hl₂, this.2.2.1]
    rw [tracks_run hl] at hys
    simp only [Leg.monitor] at hys
    subst hys
    cases hn with
    | moved s _ _ hc =>
      by_cases hx : s.edge.crosses = none
      · simp [Leg.monitor, hx]
      · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hx
        cases (hc.2.2 p hp).1
    | revised => rfl
    | ignored => rfl
    | reported k _ _ _ =>
      have : k ≠ key := fun hk => hm t' (by simp [hk])
      simp [Leg.monitor, Ne.symm this]

/-- Every sighting of a tracking stream continued the leg in force when it occurred: it traversed
the leg's next segment, which was open, and a crossing had no completion report due and the
grant of its visit at its point.  This holds under earlier revisions as under the last. -/
theorem sighting_continues (h : (run c rs).status = .tracking) {i : Nat} {s : Sighting}
    (hi : rs[i]? = some (.moved s)) :
    ∃ l n due t, Tracks c (rs.take i) l n due t ∧ Continues l.segments[n]? (l.key c n) due s := by
  have split : rs = rs.take i ++ [.moved s] ++ rs.drop (i + 1) := by
    rw [← take_succ_of_getElem? hi, List.take_append_drop]
  rw [split] at h
  obtain ⟨l, n, due, t, hl, l', n', due', t', hn⟩ := tracks_last (tracking_of_append h)
  cases hn with
  | moved _ _ _ hc => exact ⟨l, n, due, t, hl, hc⟩

/-- Between two crossings that continue the route, the stream holds the completion report of the
first crossing's visit. -/
theorem report_between {pre mid : List Record} {s₁ s₂ : Sighting}
    (h : (run c (pre ++ .moved s₁ :: mid ++ [.moved s₂])).status = .tracking)
    (h₁ : s₁.edge.crosses ≠ none) (h₂ : s₂.edge.crosses ≠ none) :
    ∃ key p time, s₁.grant = .crossing key p ∧ .reported key time ∈ mid := by
  have split : pre ++ .moved s₁ :: mid ++ [.moved s₂] = pre ++ [.moved s₁] ++ mid ++ [.moved s₂] :=
    by simp
  rw [split] at h
  have hmid := tracking_of_append h
  have hA := tracking_of_append hmid
  obtain ⟨p₁, hp₁⟩ := Option.ne_none_iff_exists'.mp h₁
  obtain ⟨p₂, hp₂⟩ := Option.ne_none_iff_exists'.mp h₂
  obtain ⟨hg₁, -, -⟩ := crossing_grant hA hp₁
  have hdue : (run c (pre ++ [.moved s₁])).due = some ((run c pre).key c) := by
    obtain ⟨l, n, due, t, hl, l', n', due', t', hn⟩ := tracks_last hA
    rw [run_append, tracks_run hl]
    cases hn with
    | moved _ _ _ hc =>
      rw [next_step (.moved s₁ ‹_› ‹_› hc)]
      simp [Leg.monitor, hp₁, Monitor.key, Leg.key]
  refine Classical.byContradiction fun hn => ?_
  have hm : ∀ time, .reported ((run c pre).key c) time ∉ mid :=
    fun time hr => hn ⟨_, p₁, time, hg₁, hr⟩
  have := due_kept hmid hdue hm
  rw [(crossing_grant h hp₂).2.1] at this
  cases this

/-- Sightings of the steps from `v` at `time`, from `src`, on open segments.  The `k`-th crossing
of the leg `l` from here on has the grant of its visit, and its completion report follows it. -/
def trace (c : Config) (l : Leg) (src : Source) (time : Nat) : Nat → Vertex → List Step →
    List Record
  | _, _, [] => []
  | k, v, .taxi w :: rest =>
    .moved ⟨c.aircraft, ⟨v, w, none⟩, false, .vacant, src, time⟩ :: trace c l src time k w rest
  | k, v, .cross w cr :: rest =>
    .moved ⟨c.aircraft, ⟨v, w, some cr.point⟩, false, .crossing ⟨c.aircraft, l.number, k⟩ cr.point,
        src, time⟩ ::
      .reported ⟨c.aircraft, l.number, k⟩ time :: trace c l src time (k + 1) w rest

theorem tracks_trace (src : Source) {time : Nat} (h : Tracks c rs l n none t) (ht : t ≤ time)
    {rest : List Step} (hr : l.steps.drop n = rest) :
    ∃ t', Tracks c (rs ++ trace c l src time (l.crossings n) (l.vertexAt n) rest)
      l l.steps.length none t' := by
  induction rest generalizing rs n t with
  | nil =>
    have hle := (tracks_leg h).1
    have : l.steps.length ≤ n := by
      have := congrArg List.length hr
      simp at this
      omega
    rw [show n = l.steps.length by omega] at h
    exact ⟨t, by simpa [trace] using h⟩
  | cons st rest ih =>
    have hst : l.steps[n]? = some st := by
      have := congrArg (·[0]?) hr
      simpa [List.getElem?_drop] using this
    have hdrop : l.steps.drop (n + 1) = rest := by
      rw [List.drop_add_one_eq_tail_drop, hr]
      rfl
    have hseg : l.segments[n]? = some (st.segment (l.vertexAt n)) := by
      rw [Leg.getElem?_segments, hst]
      rfl
    obtain ⟨hv, hk⟩ := Leg.advance hseg
    cases st with
    | taxi w =>
      let s : Sighting := ⟨c.aircraft, ⟨l.vertexAt n, w, none⟩, false, .vacant, src, time⟩
      have hc : Continues l.segments[n]? (l.key c n) none s := ⟨hseg, rfl, nofun⟩
      have h₁ := Tracks.next h (.moved s rfl ht hc)
      simp only [s, ite_true] at h₁
      obtain ⟨t', h'⟩ := ih h₁ (Nat.le_refl _) hdrop
      simp only [Step.segment] at hv hk
      simp only [ite_true] at hk
      rw [hv, hk] at h'
      exact ⟨t', by simpa [trace] using h'⟩
    | cross w cr =>
      let key : Key := ⟨c.aircraft, l.number, l.crossings n⟩
      let s : Sighting :=
        ⟨c.aircraft, ⟨l.vertexAt n, w, some cr.point⟩, false, .crossing key cr.point, src, time⟩
      have hc : Continues l.segments[n]? (l.key c n) none s := by
        refine ⟨hseg, rfl, fun p hp => ?_⟩
        simp only [s, Option.some.injEq] at hp
        subst hp
        exact ⟨rfl, rfl⟩
      have h₁ := Tracks.next h (.moved s rfl ht hc)
      have h₂ := Tracks.next h₁ (.reported (l.key c n) time rfl (Nat.le_refl _))
      simp only [s, reduceCtorEq, ite_false, ite_true] at h₂
      obtain ⟨t', h'⟩ := ih h₂ (Nat.le_refl _) hdrop
      simp only [Step.segment, reduceCtorEq, ite_false] at hv hk
      rw [hv, hk] at h'
      exact ⟨t', by simpa [trace, key, Leg.key] using h'⟩

/-- Every authorized route from the origin that the validator accepts has a stream of records
that completes it: the revision, then a sighting of each segment in order with the grant of each
crossing visit and its completion report. -/
theorem complete_possible (src : Source) {r : Revision} (ha : r.aircraft = c.aircraft)
    (hr : Admits c (.hold c.origin) c.origin r) :
    (run c (.revised r :: trace c r.leg src r.time 0 r.start r.steps)).complete = true := by
  have hv : (Leg.hold c.origin).vertexAt 0 = c.origin := Leg.vertexAt_zero _
  have h₀ : Tracks c [.revised r] r.leg 0 none r.time :=
    Tracks.next .start (.revised r ha (Nat.zero_le _) (hv ▸ hr))
  obtain ⟨t', h'⟩ := tracks_trace src h₀ (Nat.le_refl _) (List.drop_zero (l := r.leg.steps))
  rw [Leg.crossings_zero, Leg.vertexAt_zero] at h'
  have hn : r.leg.number ≠ 0 := by
    have := hr.1.2
    simp only [Leg.hold] at this
    simp only [Revision.leg]
    omega
  exact complete_iff.mpr ⟨r.leg, none, t', hn, h'⟩

end Demos.ATC.Taxi
