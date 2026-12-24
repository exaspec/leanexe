module

public import Demos.ATC.ConvoyRefine

@[expose] public section

/-! The word functions against the specification.  After the calls of a visit for any stream, the
findings and the remaining flags are the specification's predicates of that visit's facts
(`findings_trace`, `details_trace`), and each reply is the one `reply` specifies
(`reply_trace`).  The roster's calls over the states of any
finite list of visits give the specification's verdicts (`roster_spec`).  Whatever words a caller
passes to the roster's functions, a free runway or an allowed grant requires a complete roster
and valid states of every listed visit of the runway that show no occupancy or no outstanding
condition (`free_sound`, `allowed_sound`). -/

namespace Demos.ATC.Convoy.Words

open Demos.ATC.Convoy

/-- 1 when `P` holds and 0 otherwise. -/
def flag (P : Prop) [Decidable P] : UInt64 := if P then 1 else 0

abbrev Report := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- The findings that the specification gives for the facts `fs` of the visit with binding `b`, in
the order of `findings`. -/
def specFindings (b : Binding UInt64) (fs : List Fact) : Report :=
  (1, flag (Occupied fs), flag (Site fs), flag (Unresolved b fs), flag (Working b.runway fs),
    flag (Covered fs), flag (Authorized b.runway b.predecessor fs),
    flag (Premature b.runway b.predecessor fs), flag (Conflict b.runway b.predecessor fs),
    flag (InSafetyArea fs), flag (AreaUnpermitted b.runway fs), flag (AreaConflict b.runway fs),
    flag (Crossed fs), flag (Malformed fs), flag (Outstanding b fs))

/-- The reply that a call for the input `i` should give for the visit with key `k` after its
facts `fs`. -/
def reply (k : UInt64) (fs : List Fact) (i : Input) : UInt64 :=
  if i.subject ≠ k then 2 else if Malformed (fs ++ [i.event.fact]) then 3 else 1

theorem bit_flag {x : Bool} {P : Prop} [Decidable P] (h : x = true ↔ P) : bit x = flag P := by
  cases x <;> by_cases p : P <;> simp_all [bit, flag]

theorem authorized_run (b : Binding UInt64) (fs : List Fact) :
    (run b fs).authorized = true ↔ Authorized b.runway b.predecessor fs := by
  have h := holds_run b fs
  simp only [Member.authorized, Authorized, Bool.or_eq_true, Bool.and_eq_true, h.transit,
    h.working, h.closed, h.agreement, h.covered, or_assoc]

theorem findings_state {w : State} (c : w.Canon) :
    findings (packDuty w.duty) (packAuthority w.authority) w.coverAirport w.coverStrip =
      (1, bit w.duty.occupied, bit w.duty.site, bit (unresolved w.duty), bit w.authority.working,
        bit w.authority.covered, bit (authorized w.authority), bit w.authority.premature,
        bit w.authority.conflict, bit w.authority.inArea, bit (unpermitted w),
        bit w.authority.areaConflict, bit w.duty.crossed, bit w.duty.malformed,
        bit (outstanding w)) := by
  simp [findings, valid_words c, unpack_words]

/-- The findings after the calls of a visit for any stream are the specification's predicates of
the visit's facts. -/
theorem findings_trace (v : Visit) (hp : v.previous ≤ 1) (b : Binding UInt64) (m : Matches b v)
    (h : List Input) :
    let w := wordTrace v h
    findings w.1 w.2.1 w.2.2.1 w.2.2.2 = specFindings b (facts v.key (h.map Input.typed)) := by
  obtain ⟨w, c, eq, tm⟩ := wordTrace_spec v hp b m h
  rw [trace_eq, m.1] at tm
  simp only [eq, State.words]
  rw [findings_state c]
  generalize facts v.key (h.map Input.typed) = fs at tm ⊢
  have hr := holds_run b fs
  have u := unresolved_run b fs
  have a := authorized_run b fs
  have sm := summary_spec b fs
  rw [← tm] at hr u a sm
  have o : w.duty.occupied = true ↔ Occupied fs := hr.occupied
  have st : w.duty.site = true ↔ Site fs := hr.site
  have u' : unresolved w.duty = true ↔ Unresolved b fs := u
  have wk : w.authority.working = true ↔ Working b.runway fs := hr.working
  have cv : w.authority.covered = true ↔ Covered fs := hr.covered
  have a' : authorized w.authority = true ↔ Authorized b.runway b.predecessor fs := a
  have pm : w.authority.premature = true ↔ Premature b.runway b.predecessor fs := hr.premature
  have cf : w.authority.conflict = true ↔ Conflict b.runway b.predecessor fs := hr.conflict
  have ia : w.authority.inArea = true ↔ InSafetyArea fs := hr.inArea
  have aa : w.authority.areaAgreement = true ↔ AreaAgreement b.runway fs := hr.areaAgreement
  have rd : w.authority.radio = true ↔ Radio fs := hr.radio
  have ac : w.authority.areaConflict = true ↔ AreaConflict b.runway fs := hr.areaConflict
  have cr : w.duty.crossed = true ↔ Crossed fs := hr.crossed
  have ml : w.duty.malformed = true ↔ Malformed fs := hr.malformed
  have out : outstanding w = true ↔ Outstanding b fs := sm.2.2.2
  have area : unpermitted w = true ↔ AreaUnpermitted b.runway fs := by
    rw [show AreaUnpermitted b.runway fs = (InSafetyArea fs ∧ ¬(AreaAgreement b.runway fs ∧
      Radio fs)) from rfl, ← ia, ← aa, ← rd]
    simp only [unpermitted]
    cases w.authority.inArea <;> cases w.authority.areaAgreement <;> cases w.authority.radio <;>
      simp
  rw [bit_flag o, bit_flag st, bit_flag u', bit_flag wk, bit_flag cv, bit_flag a', bit_flag pm,
    bit_flag cf, bit_flag ia, bit_flag area, bit_flag ac, bit_flag cr, bit_flag ml, bit_flag out]
  rfl

/-- The reply of each call after the calls of a visit for any stream. -/
theorem reply_trace (v : Visit) (hp : v.previous ≤ 1) (b : Binding UInt64) (m : Matches b v)
    (h : List Input) (i : Input) :
    (call v (wordTrace v h) i).2.2.2.2 = reply v.key (facts v.key (h.map Input.typed)) i := by
  obtain ⟨w, c, eq, tm⟩ := wordTrace_spec v hp b m h
  rw [trace_eq, m.1] at tm
  rw [eq, call_event c v hp]
  unfold reply
  by_cases same : i.subject = v.key
  · simp only [same, ite_true, ne_eq, not_true_eq_false, ite_false]
    have adv := advance_event b m.2.1 w i.event
    rw [m.2.2, tm, ← run_snoc] at adv
    have mal := (holds_run b (facts v.key (h.map Input.typed) ++ [i.event.fact])).malformed
    rw [← adv] at mal
    simp only [State.toMember] at mal
    by_cases bad : Malformed (facts v.key (h.map Input.typed) ++ [i.event.fact])
    · simp [mal.mpr bad, bad]
    · have : (advance v.airport v.strip (v.previous == 1) w i.event.tag i.event.runway.1
          i.event.runway.2).duty.malformed = false := Bool.eq_false_iff.mpr fun x => bad (mal.mp x)
      simp [this, bad]
  · simp [same]

/-! ## The remaining flags -/

abbrev Details := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- The words of the runway whose coverage is in force for the facts `fs`, and two zeros when
none is. -/
def coverWords (fs : List Fact) : UInt64 × UInt64 :=
  match (coverRunways fs).find? (fun r => decide (CoveredBy r fs)) with
  | some r => (r.airport.key.toUInt64, r.strip.key.toUInt64)
  | none => (0, 0)

/-- The remaining flags that the specification gives for the facts `fs` of the visit with binding
`b`, in the order of `details`. -/
def specDetails (b : Binding UInt64) (fs : List Fact) : Details :=
  (1, flag (Transit b.runway b.predecessor fs), flag (Closed b.runway fs),
    flag (Agreement b.runway fs), flag (AreaAgreement b.runway fs), flag (Radio fs),
    flag (Fact.prior ∈ fs), (coverWords fs).1, (coverWords fs).2)

theorem details_state {w : State} (c : w.Canon) :
    details (packDuty w.duty) (packAuthority w.authority) w.coverAirport w.coverStrip =
      (1, bit w.authority.transit, bit w.authority.closed, bit w.authority.agreement,
        bit w.authority.areaAgreement, bit w.authority.radio, bit w.authority.prior,
        w.coverAirport, w.coverStrip) := by
  simp [details, valid_words c, unpack_words]

theorem cover_mem {r : Runway} {fs : List Fact} (h : CoveredBy r fs) : r ∈ coverRunways fs := by
  obtain ⟨u, x, v, hfs, hx, -⟩ := h
  subst hx
  subst hfs
  simp [coverRunways, List.filterMap_append]

/-- The covering runway words of a canonical state whose coverage flag and runway follow the
coverage of the facts `fs`. -/
theorem coverWords_eq {w : State} (c : w.Canon) {fs : List Fact}
    (hcov : ∀ r, CoveredBy r fs ↔
      w.authority.covered = true ∧ runwayOf w.coverAirport w.coverStrip = r) :
    coverWords fs = (w.coverAirport, w.coverStrip) := by
  unfold coverWords
  cases hc : w.authority.covered
  · have none : ∀ r ∈ coverRunways fs, ¬decide (CoveredBy r fs) = true := fun r _ h => by
      have := (hcov r).mp (of_decide_eq_true h)
      simp [hc] at this
    rw [List.find?_eq_none.mpr none]
    obtain ⟨a0, s0⟩ := c hc
    simp [a0, s0]
  · have self : CoveredBy (runwayOf w.coverAirport w.coverStrip) fs := (hcov _).mpr ⟨hc, rfl⟩
    cases h : (coverRunways fs).find? (fun r => decide (CoveredBy r fs)) with
    | none =>
      exact absurd (decide_eq_true self) (List.find?_eq_none.mp h _ (cover_mem self))
    | some r =>
      have pr := List.find?_some h
      have eq := ((hcov r).mp (by simpa using pr)).2
      subst eq
      simp [runwayOf]

/-- The remaining flags after the calls of a visit for any stream are the specification's
predicates of the visit's facts and the words of the runway whose coverage is in force. -/
theorem details_trace (v : Visit) (hp : v.previous ≤ 1) (b : Binding UInt64) (m : Matches b v)
    (h : List Input) :
    details (wordTrace v h).1 (wordTrace v h).2.1 (wordTrace v h).2.2.1 (wordTrace v h).2.2.2 =
      specDetails b (facts v.key (h.map Input.typed)) := by
  obtain ⟨w, c, eq, tm⟩ := wordTrace_spec v hp b m h
  rw [trace_eq, m.1] at tm
  simp only [eq, State.words]
  rw [details_state c]
  generalize facts v.key (h.map Input.typed) = fs at tm ⊢
  have hr := holds_run b fs
  rw [← tm] at hr
  have tr : w.authority.transit = true ↔ Transit b.runway b.predecessor fs := hr.transit
  have cl : w.authority.closed = true ↔ Closed b.runway fs := hr.closed
  have ag : w.authority.agreement = true ↔ Agreement b.runway fs := hr.agreement
  have aa : w.authority.areaAgreement = true ↔ AreaAgreement b.runway fs := hr.areaAgreement
  have rd : w.authority.radio = true ↔ Radio fs := hr.radio
  have pr : w.authority.prior = true ↔ Fact.prior ∈ fs := hr.prior
  have cw := coverWords_eq c hr.cover
  simp only [specDetails, cw, bit_flag tr, bit_flag cl, bit_flag ag, bit_flag aa, bit_flag rd,
    bit_flag pr]

/-- The summary of the typed member of a state, read from its words. -/
theorem summary_state (w : State) (b : Binding UInt64) :
    w.toMember.summary b =
      ⟨b.runway, w.duty.malformed, w.duty.occupied || w.duty.site, outstanding w⟩ := by
  simp [Member.summary, State.toMember, outstanding, unpermitted, unresolved,
    Issued.Flags.unresolved]

/-! ## Rosters -/

/-- A listed visit: the words of its binding and of its state. -/
structure Listed where
  visit : Visit
  words : Words

/-- The `tally` call for one listed visit. -/
def tallyCall (ra rs : UInt64) (acc : UInt64 × UInt64 × UInt64) (m : Listed) :
    UInt64 × UInt64 × UInt64 :=
  tally ra rs acc.1 acc.2.1 acc.2.2 m.visit.airport m.visit.strip m.words.1 m.words.2.1
    m.words.2.2.1 m.words.2.2.2

/-- The tally words after `start` and the `tally` calls of a list. -/
def tallyWords (ra rs complete : UInt64) (ms : List Listed) : UInt64 × UInt64 × UInt64 :=
  ms.foldl (tallyCall ra rs) (start complete)

/-- The three words of a typed tally. -/
def bits (t : Tally) : UInt64 × UInt64 × UInt64 := (bit t.occupied, bit t.blocked, bit t.doubtful)

def verdictCode : Verdict → UInt64
  | .free => 1 | .occupied => 2 | .unknown => 3

def grantCode : Grant → UInt64
  | .allowed => 1 | .blocked => 2 | .unknown => 3

theorem start_words (complete : UInt64) :
    start complete = bits (Tally.start (complete == 1)) := by
  by_cases c : complete = 1 <;> simp [start, Tally.start, bits, bit, c]

theorem verdict_words (t : Tally) :
    verdict (bits t).1 (bits t).2.1 (bits t).2.2 = (verdictCode t.verdict, grantCode t.grant) := by
  obtain ⟨o, b, d⟩ := t
  cases o <;> cases b <;> cases d <;> rfl

theorem tally_words (ra rs : UInt64) (t : Tally) {w : State} (c : w.Canon) (v : Visit)
    (b : Binding UInt64) (m : Matches b v) :
    tallyCall ra rs (bits t) ⟨v, w.words⟩ =
      bits (Convoy.tally (runwayOf ra rs) t (w.toMember.summary b)) := by
  obtain ⟨o, bl, d⟩ := t
  by_cases e : b.runway = runwayOf ra rs
  · have e' : v.airport = ra ∧ v.strip = rs := by
      rw [m.2.1, runwayOf_inj] at e
      exact e
    cases o <;> cases bl <;> cases d <;>
      simp [tallyCall, bits, State.words, tally, Convoy.tally, valid_words c, unpack_words,
        Member.summary, e, e', bit, State.toMember, outstanding, unpermitted, unresolved,
        Issued.Flags.unresolved]
  · have e' : ¬(v.airport = ra ∧ v.strip = rs) := by
      rw [m.2.1, runwayOf_inj] at e
      exact e
    cases o <;> cases bl <;> cases d <;>
      simp_all [tallyCall, bits, State.words, tally, Convoy.tally, Member.summary, bit]

/-- The roster's calls over the states that the calls of each listed visit reach for a stream
give the specification's verdicts: known occupancy and the unresolved-member criterion, for any
finite list of visits, complete or not, with visits of other runways and repeated visits. -/
theorem roster_spec (ra rs complete : UInt64) (h : List Input) (ms : List (Binding UInt64 × Visit))
    (hm : ∀ m ∈ ms, Matches m.1 m.2 ∧ m.2.previous ≤ 1) :
    let ro : Roster UInt64 :=
      ⟨ms.map fun m => (m.1, facts m.2.key (h.map Input.typed)), complete == 1⟩
    let t := tallyWords ra rs complete (ms.map fun m => ⟨m.2, wordTrace m.2 h⟩)
    verdict t.1 t.2.1 t.2.2 =
      (verdictCode (occupancy (runwayOf ra rs) ro), grantCode (permits (runwayOf ra rs) ro)) := by
  intro ro t
  have fold : ∀ (ns : List (Binding UInt64 × Visit)),
      (∀ m ∈ ns, Matches m.1 m.2 ∧ m.2.previous ≤ 1) →
      ∀ t0 : Tally, (ns.map fun m => (⟨m.2, wordTrace m.2 h⟩ : Listed)).foldl (tallyCall ra rs)
          (bits t0) =
        bits ((ns.map fun m => (m.1, facts m.2.key (h.map Input.typed))).foldl
          (fun t m => Convoy.tally (runwayOf ra rs) t ((run m.1 m.2).summary m.1)) t0) := by
    intro ns hns
    induction ns with
    | nil => intro t0; rfl
    | cons n ns ih =>
      intro t0
      obtain ⟨mn, pn⟩ := hns n (by simp)
      obtain ⟨w, c, eq, tm⟩ := wordTrace_spec n.2 pn n.1 mn h
      rw [trace_eq, mn.1] at tm
      simp only [List.map_cons, List.foldl_cons]
      rw [eq, tally_words ra rs t0 c n.2 n.1 mn, tm]
      exact ih (fun m hm => hns m (by simp [hm])) _
  have tw : t = bits (assess (runwayOf ra rs) ro) := by
    simp only [t, tallyWords, start_words, assess, ro]
    rw [fold ms hm, List.foldl_map]
  rw [tw, verdict_words, verdict_eq, grant_eq]

/-! ## Words that a caller chooses -/

/-- The roster's calls on arbitrary words, from arbitrary tally words. -/
def rawTally (ra rs : UInt64) (acc : UInt64 × UInt64 × UInt64) (ms : List Listed) :
    UInt64 × UInt64 × UInt64 :=
  ms.foldl (tallyCall ra rs) acc

def Listed.onRunway (m : Listed) (ra rs : UInt64) : Prop :=
  m.visit.airport = ra ∧ m.visit.strip = rs

def Listed.ok (m : Listed) : Prop :=
  valid m.words.1 m.words.2.1 m.words.2.2.1 m.words.2.2.2 = true

def Listed.state (m : Listed) : State :=
  unpack m.words.1 m.words.2.1 m.words.2.2.1 m.words.2.2.2

theorem zero_of_le {x : UInt64} (h1 : ¬x > 1) (h2 : ¬x = 1) : x = 0 := by
  have a := UInt64.not_lt.mp h1
  rw [UInt64.le_iff_toNat_le] at a
  apply UInt64.toNat_inj.mp
  have b : x.toNat ≠ 1 := fun e => h2 (UInt64.toNat_inj.mp (by simpa using e))
  simp at a ⊢
  omega

theorem bit_zero {x : Bool} : bit x = 0 ↔ x = false := by cases x <;> simp [bit]

theorem verdict_free {o b d : UInt64} (h : (verdict o b d).1 = 1) : o = 0 ∧ d = 0 := by
  simp only [verdict] at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    obtain ⟨⟨ho, _⟩, hd⟩ := hc
    have no : ¬o = 1 := fun e => by simp [e] at h
    have nd : ¬d = 1 := fun e => by simp [e, no] at h
    exact ⟨zero_of_le ho no, zero_of_le hd nd⟩

theorem verdict_allowed {o b d : UInt64} (h : (verdict o b d).2 = 1) : b = 0 ∧ d = 0 := by
  simp only [verdict] at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    obtain ⟨⟨_, hb⟩, hd⟩ := hc
    have nb : ¬b = 1 := fun e => by simp [e] at h
    have nd : ¬d = 1 := fun e => by simp [e, nb] at h
    exact ⟨zero_of_le hb nb, zero_of_le hd nd⟩

/-- A tally call that leaves the occupancy and doubt words 0 started from 0 in both, and a listed
visit of the runway had valid state words that show no occupancy and no malformed record. -/
theorem tally_clear (ra rs : UInt64) (acc : UInt64 × UInt64 × UInt64) (m : Listed)
    (o : (tallyCall ra rs acc m).1 = 0) (d : (tallyCall ra rs acc m).2.2 = 0) :
    acc.1 = 0 ∧ acc.2.2 = 0 ∧ (m.onRunway ra rs → m.ok ∧ m.state.duty.occupied = false ∧
      m.state.duty.site = false ∧ m.state.duty.malformed = false) := by
  simp only [tallyCall, tally] at o d
  have base : acc.1 = 0 ∧ acc.2.2 = 0 := by
    split at o <;> (try split at o) <;> split at d <;> (try split at d) <;>
      simp_all [bit_zero, Bool.or_eq_false_iff]
  refine ⟨base.1, base.2, fun on => ?_⟩
  simp only [Listed.onRunway] at on
  simp only [on, beq_self_eq_true, Bool.and_self, ite_true] at o d
  split at d
  · rename_i hv
    simp_all [bit_zero, Bool.or_eq_false_iff, Listed.ok, Listed.state]
  · simp at d

/-- A tally call that leaves the block and doubt words 0 started from 0 in both, and a listed
visit of the runway had valid state words that show no outstanding condition and no malformed
record. -/
theorem tally_unblocked (ra rs : UInt64) (acc : UInt64 × UInt64 × UInt64) (m : Listed)
    (b : (tallyCall ra rs acc m).2.1 = 0) (d : (tallyCall ra rs acc m).2.2 = 0) :
    acc.2.1 = 0 ∧ acc.2.2 = 0 ∧ (m.onRunway ra rs → m.ok ∧ outstanding m.state = false ∧
      m.state.duty.malformed = false) := by
  simp only [tallyCall, tally] at b d
  have base : acc.2.1 = 0 ∧ acc.2.2 = 0 := by
    split at b <;> (try split at b) <;> split at d <;> (try split at d) <;>
      simp_all [bit_zero, Bool.or_eq_false_iff]
  refine ⟨base.1, base.2, fun on => ?_⟩
  simp only [Listed.onRunway] at on
  simp only [on, beq_self_eq_true, Bool.and_self, ite_true] at b d
  split at d
  · rename_i hv
    simp_all [bit_zero, Bool.or_eq_false_iff, Listed.ok, Listed.state]
  · simp at d

/-- A free verdict, from any tally words and any listed words: the tally words started with no
occupancy and no doubt, and every listed visit of the runway had valid state words that show no
occupancy and no malformed record. -/
theorem free_sound (ra rs : UInt64) (acc : UInt64 × UInt64 × UInt64) (ms : List Listed)
    (free : (verdict (rawTally ra rs acc ms).1 (rawTally ra rs acc ms).2.1
      (rawTally ra rs acc ms).2.2).1 = 1) :
    acc.1 = 0 ∧ acc.2.2 = 0 ∧ ∀ m ∈ ms, m.onRunway ra rs → m.ok ∧
      m.state.duty.occupied = false ∧ m.state.duty.site = false ∧
      m.state.duty.malformed = false := by
  obtain ⟨o, d⟩ := verdict_free free
  clear free
  induction ms generalizing acc with
  | nil => exact ⟨o, d, by simp⟩
  | cons m ms ih =>
    simp only [rawTally, List.foldl_cons] at o d
    obtain ⟨o1, d1, rest⟩ := ih (tallyCall ra rs acc m) o d
    obtain ⟨o0, d0, here⟩ := tally_clear ra rs acc m o1 d1
    refine ⟨o0, d0, fun n mem on => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact here on
    · exact rest n mem on

/-- An allowed grant, from any tally words and any listed words: the tally words started with no
block and no doubt, and every listed visit of the runway had valid state words that show no
outstanding condition and no malformed record. -/
theorem allowed_sound (ra rs : UInt64) (acc : UInt64 × UInt64 × UInt64) (ms : List Listed)
    (allowed : (verdict (rawTally ra rs acc ms).1 (rawTally ra rs acc ms).2.1
      (rawTally ra rs acc ms).2.2).2 = 1) :
    acc.2.1 = 0 ∧ acc.2.2 = 0 ∧ ∀ m ∈ ms, m.onRunway ra rs → m.ok ∧
      outstanding m.state = false ∧ m.state.duty.malformed = false := by
  obtain ⟨b, d⟩ := verdict_allowed allowed
  clear allowed
  induction ms generalizing acc with
  | nil => exact ⟨b, d, by simp⟩
  | cons m ms ih =>
    simp only [rawTally, List.foldl_cons] at b d
    obtain ⟨b1, d1, rest⟩ := ih (tallyCall ra rs acc m) b d
    obtain ⟨b0, d0, here⟩ := tally_unblocked ra rs acc m b1 d1
    refine ⟨b0, d0, fun n mem on => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact here on
    · exact rest n mem on

/-- From `start`, a free verdict or an allowed grant needs the complete word 1. -/
theorem start_complete {complete ra rs : UInt64} {ms : List Listed}
    (h : (verdict (tallyWords ra rs complete ms).1 (tallyWords ra rs complete ms).2.1
      (tallyWords ra rs complete ms).2.2).1 = 1 ∨
      (verdict (tallyWords ra rs complete ms).1 (tallyWords ra rs complete ms).2.1
      (tallyWords ra rs complete ms).2.2).2 = 1) : complete = 1 := by
  apply Classical.byContradiction
  intro nc
  have d : (start complete).2.2 = 1 := by simp [start, nc]
  rcases h with h | h
  · have := (free_sound ra rs (start complete) ms h).2.1
    rw [d] at this
    exact absurd this (by decide)
  · have := (allowed_sound ra rs (start complete) ms h).2.1
    rw [d] at this
    exact absurd this (by decide)

end Demos.ATC.Convoy.Words
