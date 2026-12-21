module

public import Demos.ATC.TaxiWords
public import Demos.ATC.TaxiIssue

@[expose] public section

/-! The host's side of the taxi calls.  `taxi_raw` states what a call returns on arbitrary words.
A reference host keeps a binding of revision numbers to routes and computes each lookup from the
words that the previous call returned; `host_faithful` proves its lookups faithful, and
`history_words` carries every history of the independent specification, through its words and
the host's calls, to the status that `Judged` assigns to it. -/

namespace Demos.ATC.Taxi

open Routing

/-! ## Properties of the calls on arbitrary words -/

/-- A counter of the state at the largest word. -/
def Words.full (w : Words) : Prop := w.count = top ∨ w.taken = top ∨ w.crossed = top

/-- The state after a call on canonical words with no counter at the largest word. -/
def Words.after (w : Words) (k : Lookup) (e : Entry) : Words :=
  { (if w.verdict = 0 then (if e.wellFormed then advanceWords w k e else w.fail 9) else w) with
    count := w.count + 1 }

theorem taxi_bad {w : Words} {k : Lookup} (e : Entry)
    (h : ¬ (w.canonical = true ∧ k.inRange = true)) : taxi w k e = (w, 2) := by
  unfold taxi
  rw [ite_eq_right (by simpa using h)]

theorem taxi_full {w : Words} {k : Lookup} (e : Entry) (hc : w.canonical = true)
    (hk : k.inRange = true) (hf : w.full) : taxi w k e = (w, 3) := by
  unfold taxi
  rw [ite_eq_left (by simp [hc, hk]), ite_eq_left (show w.count = top ∨ w.taken = top ∨ w.crossed = top from hf)]

theorem taxi_good {w : Words} {k : Lookup} (e : Entry) (hc : w.canonical = true)
    (hk : k.inRange = true) (hf : ¬ w.full) :
    taxi w k e = (w.after k e, if e.wellFormed then 0 else 1) := by
  unfold taxi
  rw [ite_eq_left (by simp [hc, hk]),
    ite_eq_right (show ¬ (w.count = top ∨ w.taken = top ∨ w.crossed = top) from hf)]
  rfl

/-- The reply of `taxi` on any words: 2 exactly for noncanonical state words or lookup words
outside their range, 3 exactly for a counter at the largest word, 1 exactly for a malformed record,
and 0 otherwise.  Replies 2 and 3 return the state words as received.  Otherwise the record count
rises by one and the state words stay canonical; a state that is no longer tracking keeps every
other word, so an unknown or deviated prefix stays as it is; and a malformed record while
tracking records a gap at the record's position. -/
theorem taxi_raw (w : Words) (k : Lookup) (e : Entry) :
    ((taxi w k e).2 = 2 ↔ ¬ (w.canonical = true ∧ k.inRange = true)) ∧
    ((taxi w k e).2 = 3 ↔ w.canonical = true ∧ k.inRange = true ∧ w.full) ∧
    ((taxi w k e).2 = 1 ↔ w.canonical = true ∧ k.inRange = true ∧ ¬ w.full ∧
      e.wellFormed = false) ∧
    ((taxi w k e).2 = 0 ↔ w.canonical = true ∧ k.inRange = true ∧ ¬ w.full ∧
      e.wellFormed = true) ∧
    (2 ≤ (taxi w k e).2 → (taxi w k e).1 = w) ∧
    ((taxi w k e).2 ≤ 1 → (taxi w k e).1.count = w.count + 1 ∧ (taxi w k e).1.canonical = true) ∧
    ((taxi w k e).2 ≤ 1 → w.verdict ≠ 0 → (taxi w k e).1 = { w with count := w.count + 1 }) ∧
    ((taxi w k e).2 = 1 → w.verdict = 0 →
      (taxi w k e).1 = { w with verdict := 9, index := w.count, count := w.count + 1 }) := by
  by_cases hok : w.canonical = true ∧ k.inRange = true
  · obtain ⟨hc, hk⟩ := hok
    by_cases hf : w.full
    · rw [taxi_full e hc hk hf]
      refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩ <;> simp [hc, hk, hf]
    · have hcan := canonical_taxi hc k e
      rw [taxi_good e hc hk hf] at hcan ⊢
      have hcount : (w.after k e).count = w.count + 1 := rfl
      cases hwf : e.wellFormed
      · refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ⟨hcount, hcan⟩, fun _ hv => ?_, fun _ hv => ?_⟩
        all_goals simp [hc, hk, hf]
        · simp [Words.after, hv]
        · simp [Words.after, hv, hwf, Words.fail]
      · refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ⟨hcount, hcan⟩, fun _ hv => ?_, ?_⟩
        all_goals simp [hc, hk, hf]
        simp [Words.after, hv]
  · rw [taxi_bad e hok]
    refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩ <;> simp [hok]
    all_goals intro hc hk; exact absurd ⟨hc, hk⟩ hok

theorem issue_le (x : Issue) : issue x ≤ 9 := by
  unfold issue
  repeat' split
  all_goals decide

/-! ## A faithful host -/

/-- The steps of the route that the host binds to a revision number; number 0 is the hold before
the first revision. -/
def boundSteps (routes : Nat → List Step × Vertex) (n : Nat) : List Step :=
  if n = 0 then [] else (routes n).1

/-- The lookup words of a next step: kind, target, and crossing point. -/
def stepWords : Option Step → UInt64 × UInt64 × UInt64 × UInt64 × UInt64
  | none => (0, 0, 0, 0, 0)
  | some (.taxi w) => (1, w.key.toUInt64, 0, 0, 0)
  | some (.cross w cr) => (2, w.key.toUInt64, cr.point.runway.airport.key.toUInt64,
      cr.point.runway.strip.key.toUInt64, cr.point.intersection.key.toUInt64)

/-- The reference host's lookup after the words `w`: the configuration's aircraft, the step of the
bound route at the steps taken, and the validator's answer for a revision's bound route. -/
def hostLookup (c : Config) (routes : Nat → List Step × Vertex) (w : Words) (e : Entry) :
    Lookup :=
  let s := stepWords (boundSteps routes w.number.toNat)[w.taken.toNat]?
  ⟨c.aircraft.key.toUInt64, s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2,
    if validOf c (e.decode routes) then 1 else 0⟩

/-- The reference host's calls from the words `w`: each lookup comes from the words that the
previous call returned. -/
def hostCalls (c : Config) (routes : Nat → List Step × Vertex) : Words → List Entry →
    List (Entry × Lookup)
  | _, [] => []
  | w, e :: es => (e, hostLookup c routes w e) :: hostCalls c routes (taxi w (hostLookup c routes w e) e).1 es

/-- The configuration's aircraft and the keys of the bound routes fit in words. -/
structure Bound (c : Config) (routes : Nat → List Step × Vertex) : Prop where
  aircraft : c.aircraft.key < 2 ^ 64
  steps : ∀ n, ∀ st ∈ (routes n).1,
    st.target.key < 2 ^ 64 ∧ ∀ cr, st.crossing = some cr → Fitted cr.point

theorem stepWords_ahead (a v : UInt64) (o : Option Step)
    (fit : ∀ st, o = some st → st.target.key < 2 ^ 64 ∧ ∀ cr, st.crossing = some cr →
      Fitted cr.point) :
    Lookup.ahead ⟨a, (stepWords o).1, (stepWords o).2.1, (stepWords o).2.2.1,
      (stepWords o).2.2.2.1, (stepWords o).2.2.2.2, v⟩ = o.map Step.ahead := by
  cases o with
  | none => rfl
  | some st =>
    obtain ⟨ht, hc⟩ := fit st rfl
    cases st with
    | taxi w =>
      simp only [Step.target] at ht
      simp [stepWords, Lookup.ahead, Step.ahead, Step.target, Step.crossing, word_toNat ht]
    | cross w cr =>
      simp only [Step.target] at ht
      obtain ⟨h1, h2, h3⟩ := hc cr rfl
      simp [stepWords, Lookup.ahead, Step.ahead, Step.target, Step.crossing, word_toNat ht,
        word_toNat h1, word_toNat h2, word_toNat h3]

theorem step_leg (c : Config) (m : Monitor) (x : Record) :
    (step c m x).leg = m.leg ∨
      ∃ r, x = .revised r ∧ m.leg.number < r.number ∧ (step c m x).leg = r.leg := by
  unfold step
  split
  · cases x with
    | revised r =>
      simp only [advance]
      cases fault c m.clock r.aircraft r.time with
      | some y => exact .inl rfl
      | none =>
        simp only
        by_cases hi : issued m r = true
        · rw [ite_eq_left hi]
          by_cases hf : fits c m r = true
          · rw [ite_eq_left hf]
            simp only [issued, Bool.and_eq_true, decide_eq_true_eq] at hi
            exact .inr ⟨r, rfl, hi.2, rfl⟩
          · rw [ite_eq_right hf]; exact .inl rfl
        · rw [ite_eq_right hi]; exact .inl rfl
    | moved s =>
      left
      simp only [advance]
      cases fault c m.clock s.aircraft s.time with
      | some y => rfl
      | none =>
        simp only
        split
        · rfl
        · unfold observe; split
          · rfl
          · split <;> rfl
    | reported k t =>
      left
      simp only [advance]
      cases fault c m.clock k.aircraft t <;> rfl
    | gap => exact .inl rfl
  · exact .inl rfl

/-- The leg in force is the bound route of its number. -/
theorem run_bound (c : Config) (routes : Nat → List Step × Vertex) (es : List Entry) :
    (run c (es.map (Entry.decode routes))).leg.steps =
      boundSteps routes (run c (es.map (Entry.decode routes))).leg.number := by
  induction es using snoc_induction with
  | nil => rfl
  | snoc es e ih =>
    rw [List.map_append, List.map_singleton, run_append]
    rcases step_leg c (run c (es.map (Entry.decode routes))) (e.decode routes) with h | ⟨r, hr, hn, h⟩
    · rw [h]; exact ih
    · rw [h]
      have hsteps : r.steps = (routes r.number).1 := by
        unfold Entry.decode at hr
        repeat' split at hr
        all_goals cases hr
        rfl
      simp [boundSteps, Revision.leg, hsteps]
      omega

theorem hostCalls_snoc (c : Config) (routes : Nat → List Step × Vertex) (w : Words)
    (es : List Entry) (e : Entry) :
    hostCalls c routes w (es ++ [e]) =
      hostCalls c routes w es ++ [(e, hostLookup c routes (w.feed (hostCalls c routes w es)) e)] := by
  induction es generalizing w with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, hostCalls, Words.feed, ih]

theorem hostCalls_records (c : Config) (routes : Nat → List Step × Vertex) (w : Words)
    (es : List Entry) : records routes (hostCalls c routes w es) = es.map (Entry.decode routes) := by
  induction es generalizing w with
  | nil => rfl
  | cons x xs ih => simp only [hostCalls, records, List.map_cons] at ih ⊢; rw [ih]

/-- The reference host is faithful for every list of entries below `2 ^ 64`. -/
theorem host_faithful (c : Config) (routes : Nat → List Step × Vertex) {origin : UInt64}
    (ho : c.origin = ⟨origin.toNat⟩) (bound : Bound c routes) (es : List Entry)
    (small : es.length < 2 ^ 64) :
    Faithfully c routes (hostCalls c routes (initialWords origin) es) := by
  induction es using snoc_induction with
  | nil => intro i x h; simp [hostCalls] at h
  | snoc es e ih =>
    have hlen : es.length + 1 < 2 ^ 64 := by simpa using small
    have prev := ih (by omega)
    rw [hostCalls_snoc]
    have hcalls : (hostCalls c routes (initialWords origin) es).length = es.length := by
      have := congrArg List.length (hostCalls_records c routes (initialWords origin) es)
      simpa [records] using this
    intro i x hx
    by_cases hi : i < es.length
    · rw [List.getElem?_append_left (by omega)] at hx
      have := prev i x hx
      rwa [List.take_append_of_le_length (by omega)]
    · have hi' : i = es.length := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        simp at this
        omega
      subst hi'
      rw [List.getElem?_append_right (by omega), hcalls, Nat.sub_self] at hx
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      rw [List.take_append_of_le_length (by omega), ← hcalls, List.take_length]
      obtain ⟨hw, hv⟩ := feed_run c routes ho _ (by omega) prev
      generalize (initialWords origin).feed (hostCalls c routes (initialWords origin) es) = W
        at hw hv
      have hnum : W.number.toNat = (run c (records routes (hostCalls c routes (initialWords origin) es))).leg.number :=
        congrArg View.number hv
      have htak : W.taken.toNat = (run c (records routes (hostCalls c routes (initialWords origin) es))).taken :=
        congrArg View.taken hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hk : ∀ o : Option Step, (stepWords o).1 ≤ 2 := by
          intro o; rcases o with _ | (_ | _) <;> simp [stepWords]
        have hv : ∀ b : Bool, (if b then (1 : UInt64) else 0) ≤ 1 := by
          intro b; cases b <;> decide
        simp only [hostLookup, Lookup.inRange]
        exact decide_eq_true ⟨hk _, hv _⟩
      · simp [hostLookup, word_toNat bound.aircraft]
      · simp only [hostLookup]
        rw [stepWords_ahead, hnum, htak, hostCalls_records, run_bound]
        intro st hst
        have hmem := List.mem_of_getElem? hst
        unfold boundSteps at hmem
        split at hmem
        · simp at hmem
        · exact bound.steps _ st hmem
      · intro r _
        simp only [hostLookup]
        split <;> simp_all

/-! ## Histories as words -/

/-- The words of a grant: tag, holder, revision, ordinal, and the airport, strip, and intersection
of its point.  A reservation stores its aircraft as the holder, its operation as the ordinal, and
its runway as the point's airport and strip. -/
def Grant.words : Grant → UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64
  | .vacant => (0, 0, 0, 0, 0, 0, 0)
  | .reservation d => (1, d.aircraft.key.toUInt64, 0, d.operation.key.toUInt64,
      d.runway.airport.key.toUInt64, d.runway.strip.key.toUInt64, 0)
  | .crossing k p => (2, k.aircraft.key.toUInt64, k.revision.toUInt64, k.ordinal.toUInt64,
      p.runway.airport.key.toUInt64, p.runway.strip.key.toUInt64, p.intersection.key.toUInt64)

/-- The entry of a record.  A revision's steps and goal stay with the host's binding. -/
def Record.entry : Record → Entry
  | .moved s =>
    let p := s.edge.crosses.getD nowhere
    let g := s.grant.words
    ⟨0, s.aircraft.key.toUInt64, s.time.toUInt64, s.edge.source.key.toUInt64,
      s.edge.target.key.toUInt64, if s.edge.crosses = none then 0 else 1,
      p.runway.airport.key.toUInt64, p.runway.strip.key.toUInt64, p.intersection.key.toUInt64,
      if s.closed then 1 else 0, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1,
      g.2.2.2.2.2.2, s.source.key.toUInt64⟩
  | .revised r =>
    ⟨1, r.aircraft.key.toUInt64, r.time.toUInt64, r.number.toUInt64, r.start.key.toUInt64,
      if r.authorized then 1 else 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .reported k t =>
    ⟨2, k.aircraft.key.toUInt64, t.toUInt64, k.revision.toUInt64, k.ordinal.toUInt64,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .gap src t => ⟨3, 0, t.toUInt64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, src.key.toUInt64⟩

/-- The values of a grant fit in words. -/
def Grant.Fits : Grant → Prop
  | .vacant => True
  | .reservation d => d.runway.airport.key < 2 ^ 64 ∧ d.runway.strip.key < 2 ^ 64 ∧
      d.aircraft.key < 2 ^ 64 ∧ d.operation.key < 2 ^ 64
  | .crossing k p => k.aircraft.key < 2 ^ 64 ∧ k.revision < 2 ^ 64 ∧ k.ordinal < 2 ^ 64 ∧ Fitted p

/-- The values of a record fit in words, and a revision's steps and goal are those that the host
binds to its number. -/
def Record.Fits (routes : Nat → List Step × Vertex) : Record → Prop
  | .moved s => s.aircraft.key < 2 ^ 64 ∧ s.time < 2 ^ 64 ∧ s.edge.source.key < 2 ^ 64 ∧
      s.edge.target.key < 2 ^ 64 ∧ (∀ p, s.edge.crosses = some p → Fitted p) ∧ s.grant.Fits ∧
      s.source.key < 2 ^ 64
  | .revised r => r.aircraft.key < 2 ^ 64 ∧ r.number < 2 ^ 64 ∧ r.start.key < 2 ^ 64 ∧
      r.time < 2 ^ 64 ∧ routes r.number = (r.steps, r.goal)
  | .reported k t => k.aircraft.key < 2 ^ 64 ∧ k.revision < 2 ^ 64 ∧ k.ordinal < 2 ^ 64 ∧
      t < 2 ^ 64
  | .gap src t => src.key < 2 ^ 64 ∧ t < 2 ^ 64

theorem grant_decode {g : Grant} (h : g.Fits) {e : Entry}
    (he : (e.grant, e.holder, e.revision, e.ordinal, e.grantAirport, e.grantStrip, e.grantPoint) =
      g.words) : e.grantOf = g := by
  cases g with
  | vacant =>
    simp only [Grant.words, Prod.mk.injEq] at he
    simp [Entry.grantOf, he.1]
  | reservation d =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Grant.words, Prod.mk.injEq] at he
    obtain ⟨hg, hh, -, ho, ha, hs, -⟩ := he
    simp [Entry.grantOf, hg, hh, ho, ha, hs, word_toNat h1, word_toNat h2, word_toNat h3,
      word_toNat h4]
  | crossing k p =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [Grant.words, Prod.mk.injEq] at he
    obtain ⟨hg, hh, hr, ho, ha, hs, hp⟩ := he
    simp [Entry.grantOf, hg, hh, hr, ho, ha, hs, hp, word_toNat h1, word_toNat h2,
      word_toNat h3, word_toNat h4, word_toNat h5, word_toNat h6]

theorem grant_tag (g : Grant) : g.words.1 ≤ 2 := by cases g <;> simp [Grant.words]

theorem flag_le (b : Bool) : (if b then (1 : UInt64) else 0) ≤ 1 := by cases b <;> decide

/-- The entry of a record whose values fit denotes the record. -/
theorem decode_entry {routes : Nat → List Step × Vertex} {x : Record} (h : x.Fits routes) :
    x.entry.decode routes = x := by
  cases x with
  | moved s =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have hf : (if s.edge.crosses = none then (0 : UInt64) else 1) ≤ 1 := by split <;> decide
    have hwf : (Record.moved s).entry.wellFormed = true := by
      have := grant_tag s.grant
      have := flag_le s.closed
      simp [Record.entry, Entry.wellFormed, *]
    simp only [Entry.decode, hwf, ite_true]
    rw [ite_eq_left (show (Record.moved s).entry.tag = 0 from rfl)]
    have hg : (Record.moved s).entry.grantOf = s.grant := grant_decode h6 rfl
    have hl : (Record.moved s).entry.label = s.edge.crosses := by
      cases hc : s.edge.crosses with
      | none => simp [Entry.label, Record.entry, hc]
      | some p =>
        obtain ⟨p1, p2, p3⟩ := h5 p hc
        simp [Entry.label, Record.entry, hc, word_toNat p1, word_toNat p2, word_toNat p3]
    have hcl : decide ((Record.moved s).entry.closed = 1) = s.closed := by
      cases hs : s.closed <;> simp [Record.entry, hs]
    rw [hg, hl, hcl]
    simp [Record.entry, word_toNat h1, word_toNat h2, word_toNat h3, word_toNat h4,
      word_toNat h7]
  | revised r =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hwf : (Record.revised r).entry.wellFormed = true := by
      have := flag_le r.authorized
      simp [Record.entry, Entry.wellFormed, *]
    simp only [Entry.decode, hwf, ite_true]
    simp [Record.entry, word_toNat h1, word_toNat h2, word_toNat h3, word_toNat h4, h5]
  | reported k t =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hwf : (Record.reported k t).entry.wellFormed = true := by
      simp [Record.entry, Entry.wellFormed]
    simp only [Entry.decode, hwf, ite_true]
    simp [Record.entry, word_toNat h1, word_toNat h2, word_toNat h3, word_toNat h4]
  | gap src t =>
    obtain ⟨h1, h2⟩ := h
    have hwf : (Record.gap src t).entry.wellFormed = true := by
      simp [Record.entry, Entry.wellFormed]
    simp only [Entry.decode, hwf, ite_true]
    simp [Record.entry, word_toNat h1, word_toNat h2]

theorem decode_entries {routes : Nat → List Step × Vertex} {rs : List Record}
    (fits : ∀ x ∈ rs, x.Fits routes) : (rs.map Record.entry).map (Entry.decode routes) = rs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id rs]
  exact List.map_congr_left fun x hx => decode_entry (fits x hx)

/-- End to end over histories of the independent specification.  For a history of records whose
values fit in words, with revisions that agree with the host's binding of numbers to routes, the
reference host's calls from the initial words return canonical words that denote the monitor of
the history, and their verdict and index give the status that `Judged` assigns to the history.
Applied to each prefix, it covers every prefix. -/
theorem history_words (c : Config) (routes : Nat → List Step × Vertex) {origin : UInt64}
    (ho : c.origin = ⟨origin.toNat⟩) (bound : Bound c routes) (rs : List Record)
    (small : rs.length < 2 ^ 64) (fits : ∀ x ∈ rs, x.Fits routes) :
    let out := (initialWords origin).feed
      (hostCalls c routes (initialWords origin) (rs.map Record.entry))
    out.canonical = true ∧ out.view c = (run c rs).view ∧
      Judged c rs (statusOf out.verdict out.index) := by
  intro out
  have hlen : (rs.map Record.entry).length < 2 ^ 64 := by simpa using small
  have faithful := host_faithful c routes ho bound _ hlen
  have hrec : records routes (hostCalls c routes (initialWords origin) (rs.map Record.entry)) = rs := by
    rw [hostCalls_records, decode_entries fits]
  have hcalls : (hostCalls c routes (initialWords origin) (rs.map Record.entry)).length < 2 ^ 64 := by
    have := congrArg List.length hrec
    simp only [records, List.length_map] at this
    omega
  obtain ⟨h1, h2⟩ := feed_run c routes ho _ hcalls faithful
  have h3 := feed_judged c routes ho _ hcalls faithful
  rw [hrec] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Completion as the host reads it from the words: after faithful calls, the monitor of the
records is complete exactly when the verdict is 0, the number of the route in force is not 0, and
a faithful lookup for the next record reports no step left. -/
theorem complete_words (c : Config) (routes : Nat → List Step × Vertex) {origin : UInt64}
    (ho : c.origin = ⟨origin.toNat⟩) (xs : List (Entry × Lookup)) (small : xs.length < 2 ^ 64)
    (faithful : Faithfully c routes xs) {k : Lookup} {e : Entry}
    (hk : Faithful c (run c (records routes xs)) k (e.decode routes)) :
    (run c (records routes xs)).complete = true ↔
      ((initialWords origin).feed xs).verdict = 0 ∧ ((initialWords origin).feed xs).number ≠ 0 ∧
        k.kind = 0 := by
  obtain ⟨hw, hv⟩ := feed_run c routes ho xs small faithful
  generalize (initialWords origin).feed xs = out at hw hv
  have hs : (out.view c).status = (run c (records routes xs)).status := congrArg View.status hv
  have hnum : out.number.toNat = (run c (records routes xs)).leg.number :=
    congrArg View.number hv
  have hkind : k.kind = 0 ↔
      (run c (records routes xs)).leg.steps[(run c (records routes xs)).taken]? = none := by
    have := hk.ahead
    constructor
    · intro h0
      simp only [Lookup.ahead, h0, ite_true] at this
      exact Option.map_eq_none_iff.mp this.symm
    · intro hn
      rw [hn, Option.map_none] at this
      refine Decidable.byContradiction fun h0 => ?_
      simp [Lookup.ahead, h0] at this
  have hnum' : out.number ≠ 0 ↔ (run c (records routes xs)).leg.number ≠ 0 := by
    rw [← hnum]
    constructor
    · intro h h'; exact h (UInt64.toNat_inj.mp (by simpa using h'))
    · intro h h'; exact h (by simp [h'])
  have hst : out.verdict = 0 ↔ (run c (records routes xs)).status = .tracking := by
    rw [← hs]; exact (tracking_iff hw).symm
  rw [hkind, hnum', hst]
  simp only [Monitor.complete, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨htr, hn⟩, ht⟩
    exact ⟨htr, hn, List.getElem?_eq_none (by omega)⟩
  · rintro ⟨htr, hn, hnone⟩
    obtain ⟨l, n, due, t, hl⟩ := run_tracks htr
    have hle := (tracks_leg hl).1
    have hrun := tracks_run hl
    rw [hrun] at hnone hn ⊢
    simp only [Leg.monitor] at hnone hn ⊢
    refine ⟨⟨trivial, hn⟩, ?_⟩
    have := List.getElem?_eq_none_iff.mp hnone
    omega

/-- The outstanding completion report as the host reads it from the words: after faithful calls,
the monitor's due report is the visit of the aircraft at `dueRevision` and `dueOrdinal` when `due`
is 1, and none otherwise, in any status.  An admitted revision keeps the monitor's due report
(`Demos.ATC.Taxi.revised_due`), so these words survive a reroute.  The monitor's due report is the
one that `Demos.ATC.Taxi.Tracks` states (`Demos.ATC.Taxi.tracks_iff`). -/
theorem due_words (c : Config) (routes : Nat → List Step × Vertex) {origin : UInt64}
    (ho : c.origin = ⟨origin.toNat⟩) (xs : List (Entry × Lookup)) (small : xs.length < 2 ^ 64)
    (faithful : Faithfully c routes xs) :
    (run c (records routes xs)).due =
      if ((initialWords origin).feed xs).due = 1 then
        some ⟨c.aircraft, ((initialWords origin).feed xs).dueRevision.toNat,
          ((initialWords origin).feed xs).dueOrdinal.toNat⟩
      else none :=
  (congrArg View.due (feed_run c routes ho xs small faithful).2).symm

end Demos.ATC.Taxi
