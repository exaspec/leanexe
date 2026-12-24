module

public import Demos.ATC.IssuedProof
public import Demos.ATC.AuthorityProof

@[expose] public section

/-! The shared authority with a guard for issued movements.  Requests and evidence arrive
interleaved in one stream.  A request goes to `Authority.answer`, and a new grant also
needs every visit on its physical strip resolved.  Evidence updates the slot table and
never the authority's owners, so an issue or an entry is no grant.  The authority keeps
its single owner per strip.

Every unresolved visit on the strip blocks a new grant, including a visit of the movement
that the request proposes.  The guard sees only the evidence before a request, so the host
lists evidence in the order in which it occurred and requests in the order in which it
decides them.  Every issue or entry that occurred before a decision precedes that request,
and no evidence that occurred after a decision precedes it.
An endorsed crossing that the controller then transmits needs its own `issued` evidence.
The authority's completion report releases its owner, and the evidence `completionReport`
resolves the visit, so the host supplies both. -/

namespace Demos.ATC.Issued

inductive Input (ι κ : Type) where
  | request (q : Authority.Request ι)
  | evidence (e : Event κ)

inductive Reply where
  | ok
  | refused (reason : Decision)
  | conflict
  | outstanding
  deriving DecidableEq, Repr

structure Joint (ι κ : Type) where
  book : Authority.Book ι
  table : Table κ

def start {ι κ : Type} : Joint ι κ := ⟨Authority.empty, []⟩

/-- The evidence of a stream, oldest first, apart from the authority's ledger. -/
def events {ι κ : Type} : List (Input ι κ) → List (Event κ) :=
  List.filterMap fun
    | .request _ => none
    | .evidence e => some e

/-- A new grant on a strip where some visit has an open duty. -/
def Blocks {ι κ : Type} (h : List (Event κ)) : Authority.Change ι → Prop
  | .grant r _ => Occupied h r
  | _ => False

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

instance (h : List (Event κ)) (d : Authority.Change ι) : Decidable (Blocks h d) := by
  cases d <;> unfold Blocks <;> infer_instance

/-- A new grant whose strip holds an unresolved slot. -/
def blocked (c : Authority.Setup ι) (t : Table κ) (q : Authority.Request ι) : Bool :=
  match q.change c with
  | .grant r _ => !t.free r
  | _ => false

def answer (c : Authority.Setup ι) (s : Joint ι κ) (q : Authority.Request ι) : Reply :=
  match Authority.answer c s.book q with
  | .refused d => .refused d
  | .conflict => .conflict
  | .ok => if blocked c s.table q then .outstanding else .ok

def advance (c : Authority.Setup ι) (s : Joint ι κ) : Input ι κ → Joint ι κ
  | .request q => if answer c s q = .ok then ⟨Authority.commit c s.book q, s.table⟩ else s
  | .evidence e => ⟨s.book, s.table.record e⟩

def execute (c : Authority.Setup ι) (xs : List (Input ι κ)) : Joint ι κ :=
  xs.foldl (advance c) start

/-- The reference passes a request to the authority unless the evidence before it holds
the strip of its new grant. -/
def pass (c : Authority.Setup ι) (acc : List (Authority.Request ι) × List (Event κ)) :
    Input ι κ → List (Authority.Request ι) × List (Event κ)
  | .request q => if Blocks acc.2 (q.change c) then acc else (acc.1 ++ [q], acc.2)
  | .evidence e => (acc.1, acc.2 ++ [e])

def forwarded (c : Authority.Setup ι) (xs : List (Input ι κ)) : List (Authority.Request ι) :=
  (xs.foldl (pass c) ([], [])).1

omit [DecidableEq ι] [DecidableEq κ] in
theorem events_concat (xs : List (Input ι κ)) (x : Input ι κ) :
    events (xs ++ [x]) = events xs ++ match x with
      | .request _ => []
      | .evidence e => [e] := by
  cases x <;> simp [events, List.filterMap_append]

omit [DecidableEq ι] in
theorem fold_pass (c : Authority.Setup ι) (xs : List (Input ι κ)) :
    xs.foldl (pass c) ([], []) = (forwarded c xs, events xs) := by
  induction xs using concat_induction with
  | nil => rfl
  | concat xs x ih =>
    rw [forwarded, List.foldl_append, ih, events_concat]
    cases x with
    | request q =>
      simp only [List.foldl_cons, List.foldl_nil, pass, List.append_nil]
      split <;> rfl
    | evidence e => rfl

omit [DecidableEq ι] in
theorem forwarded_concat (c : Authority.Setup ι) (xs : List (Input ι κ)) (x : Input ι κ) :
    forwarded c (xs ++ [x]) = match x with
      | .request q => if Blocks (events xs) (q.change c) then forwarded c xs
        else forwarded c xs ++ [q]
      | .evidence _ => forwarded c xs := by
  rw [forwarded, List.foldl_append, fold_pass]
  cases x with
  | request q =>
    simp only [List.foldl_cons, List.foldl_nil, pass]
    split <;> rfl
  | evidence e => rfl

omit [DecidableEq κ] in
theorem answer_ok_iff (c : Authority.Setup ι) (s : Joint ι κ) (q : Authority.Request ι) :
    answer c s q = .ok ↔ Authority.answer c s.book q = .ok ∧ blocked c s.table q = false := by
  unfold answer
  cases Authority.answer c s.book q <;> simp

omit [DecidableEq ι] in
theorem blocked_iff (c : Authority.Setup ι) (h : List (Event κ)) (q : Authority.Request ι) :
    blocked c (run h) q = true ↔ Blocks h (q.change c) := by
  unfold blocked Blocks
  cases q.change c with
  | grant r u =>
    rw [Bool.not_eq_true', ← Bool.not_eq_true, free_run_iff, Decidable.not_not]
  | _ => simp

theorem execute_concat (c : Authority.Setup ι) (xs : List (Input ι κ)) (x : Input ι κ) :
    execute c (xs ++ [x]) = advance c (execute c xs) x := by
  simp [execute, List.foldl_append]

/-- The table is the slot table of all evidence, and the book is the authority's own run
over the forwarded requests. -/
theorem execute_state (c : Authority.Setup ι) (xs : List (Input ι κ)) :
    (execute c xs).table = run (events xs) ∧
      (execute c xs).book = Authority.execute c (forwarded c xs) := by
  induction xs using concat_induction with
  | nil => exact ⟨rfl, rfl⟩
  | concat xs x ih =>
    rw [execute_concat, forwarded_concat, events_concat]
    obtain ⟨table, book⟩ := ih
    cases x with
    | evidence e =>
      refine ⟨?_, book⟩
      simp only [advance, table, run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    | request q =>
      simp only [List.append_nil]
      have rule : answer c (execute c xs) q = .ok ↔
          Authority.answer c (execute c xs).book q = .ok ∧ ¬ Blocks (events xs) (q.change c) := by
        rw [answer_ok_iff, table, ← blocked_iff c]
        simp
      by_cases holds : Blocks (events xs) (q.change c)
      · simp only [holds, ↓reduceIte]
        have no : answer c (execute c xs) q ≠ .ok := fun yes => (rule.mp yes).2 holds
        simp only [advance, no, ite_false]
        exact ⟨table, book⟩
      · simp only [holds, ↓reduceIte]
        rw [Authority.execute, List.foldl_append, ← Authority.execute, ← book]
        simp only [advance, List.foldl_cons, List.foldl_nil, Authority.advance]
        by_cases yes : Authority.answer c (execute c xs).book q = .ok
        · simp [yes, rule.mpr ⟨yes, holds⟩, table]
        · have no : answer c (execute c xs) q ≠ .ok := fun ok => yes (rule.mp ok).1
          simp [yes, no, table]

theorem execute_table (c : Authority.Setup ι) (xs : List (Input ι κ)) :
    (execute c xs).table = run (events xs) :=
  (execute_state c xs).1

theorem execute_book (c : Authority.Setup ι) (xs : List (Input ι κ)) :
    (execute c xs).book = Authority.execute c (forwarded c xs) :=
  (execute_state c xs).2

/-- A request succeeds exactly when the authority's policy allows it on the forwarded
history and, for a new grant, no visit on its strip has an open duty in the evidence. -/
theorem answer_iff (c : Authority.Setup ι) (xs : List (Input ι κ)) (q : Authority.Request ι) :
    answer c (execute c xs) q = .ok ↔
      Authority.Allows c (Authority.ledger c (forwarded c xs)) q ∧
        ¬ Blocks (events xs) (q.change c) := by
  rw [answer_ok_iff, execute_book, execute_table, Authority.next_iff, ← blocked_iff c]
  simp

/-- The same equivalence after every prefix of a stream. -/
theorem prefix_answer_iff (c : Authority.Setup ι) (xs : List (Input ι κ)) (n : Nat)
    (q : Authority.Request ι) :
    answer c (execute c (xs.take n)) q = .ok ↔
      Authority.Allows c (Authority.ledger c (forwarded c (xs.take n))) q ∧
        ¬ Blocks (events (xs.take n)) (q.change c) :=
  answer_iff c _ q

/-- A new grant on a strip succeeds exactly when the authority allows it and every visit
on that strip is resolved. -/
theorem grant_iff (c : Authority.Setup ι) (xs : List (Input ι κ)) {q : Authority.Request ι}
    {r : Runway} {u : Authority.Owner ι} (grant : q.change c = .grant r u) :
    answer c (execute c xs) q = .ok ↔
      Authority.Allows c (Authority.ledger c (forwarded c xs)) q ∧
        ∀ v : Visit κ, v.runway = r → ¬ Open (events xs) v := by
  rw [answer_iff, grant]
  simp [Blocks, Occupied]

/-- The guard answers `outstanding` exactly for an allowed grant on a held strip. -/
theorem outstanding_iff (c : Authority.Setup ι) (xs : List (Input ι κ)) {q : Authority.Request ι}
    {r : Runway} {u : Authority.Owner ι} (grant : q.change c = .grant r u) :
    answer c (execute c xs) q = .outstanding ↔
      Authority.Allows c (Authority.ledger c (forwarded c xs)) q ∧ Occupied (events xs) r := by
  have held : blocked c (execute c xs).table q = true ↔ Occupied (events xs) r := by
    rw [execute_table, blocked_iff, grant]
    rfl
  rw [← Authority.next_iff, ← execute_book, ← held]
  unfold answer
  cases Authority.answer c (execute c xs).book q <;> simp

/-- An open duty refuses every new grant on its strip, from any episode and position. -/
theorem open_refuses (c : Authority.Setup ι) (xs : List (Input ι κ)) {v : Visit κ}
    (o : Open (events xs) v) {q : Authority.Request ι} {u : Authority.Owner ι}
    (grant : q.change c = .grant v.runway u) : answer c (execute c xs) q ≠ .ok := by
  intro yes
  exact ((grant_iff c xs grant).mp yes).2 v rfl o

theorem crossing_refused (c : Authority.Setup ι) (xs : List (Input ι κ)) {v : Visit κ}
    (o : Open (events xs) v) (e : ι) (x : Crossing) (b : Bool)
    (strip : x.point.runway = v.runway) :
    answer c (execute c xs) ⟨e, .propose (.cross x b)⟩ ≠ .ok :=
  open_refuses c xs o (u := .crossing e) (by simp [Authority.Request.change, strip])

theorem reservation_refused (c : Authority.Setup ι) (xs : List (Input ι κ)) {v : Visit κ}
    (o : Open (events xs) v) (e : ι) (d : Departure) (strip : d.runway = v.runway) :
    answer c (execute c xs) ⟨e, .propose (.reserveDeparture d)⟩ ≠ .ok :=
  open_refuses c xs o (u := .departure e d.aircraft d.operation)
    (by simp [Authority.Request.change, strip])

omit [DecidableEq κ] in
/-- A request other than a new grant, such as a completion report or a departure release,
gets the authority's answer. -/
theorem nongrant_iff (c : Authority.Setup ι) (s : Joint ι κ) {q : Authority.Request ι}
    (none : ∀ r u, q.change c ≠ .grant r u) :
    answer c s q = .ok ↔ Authority.answer c s.book q = .ok := by
  rw [answer_ok_iff]
  have : blocked c s.table q = false := by
    unfold blocked
    cases eq : q.change c with
    | grant r u => exact absurd eq (none r u)
    | _ => rfl
  simp [this]

/-- Evidence leaves the book and its owners unchanged and always reaches the table. -/
theorem evidence_step (c : Authority.Setup ι) (xs : List (Input ι κ)) (e : Event κ) :
    (execute c (xs ++ [.evidence e])).book = (execute c xs).book ∧
      events (xs ++ [.evidence e]) = events xs ++ [e] := by
  rw [execute_concat, events_concat]
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- A request adds no evidence, whatever its answer. -/
theorem request_events (xs : List (Input ι κ)) (q : Authority.Request ι) :
    events (xs ++ [.request q]) = events xs := by
  simp [events_concat]

/-- Evidence about a visit on another strip leaves the answer to a grant unchanged. -/
theorem other_strip (c : Authority.Setup ι) (xs : List (Input ι κ)) {e : Event κ}
    {q : Authority.Request ι} {r : Runway} {u : Authority.Owner ι}
    (grant : q.change c = .grant r u) (other : e.visit.runway ≠ r) :
    answer c (execute c (xs ++ [.evidence e])) q = answer c (execute c xs) q := by
  have same : blocked c (execute c (xs ++ [.evidence e])).table q =
      blocked c (execute c xs).table q := by
    apply Bool.eq_iff_iff.mpr
    rw [execute_table, execute_table, blocked_iff, blocked_iff, grant, (evidence_step c xs e).2]
    exact occupied_other _ other
  unfold answer
  rw [(evidence_step c xs e).1, same]

/-- The authority's invariants hold for the joint book: every recorded request was allowed
when it arrived, and one owner holds each strip. -/
theorem joint_sound (c : Authority.Setup ι) (xs : List (Input ι κ)) :
    Authority.Represents c (execute c xs).book (Authority.ledger c (forwarded c xs)) ∧
      Authority.Authorized c (Authority.ledger c (forwarded c xs)) := by
  rw [execute_book]
  exact Authority.execute_sound c _

theorem joint_exclusive (c : Authority.Setup ι) (xs : List (Input ι κ)) {r : Runway}
    {u v : Authority.Owner ι}
    (one : Authority.Active c (Authority.ledger c (forwarded c xs)) r u)
    (two : Authority.Active c (Authority.ledger c (forwarded c xs)) r v) : u = v :=
  Authority.exclusive c _ one two

omit [DecidableEq ι] in
theorem forwarded_evidence (c : Authority.Setup ι) (xs : List (Input ι κ)) (es : List (Event κ)) :
    forwarded c (xs ++ es.map .evidence) = forwarded c xs := by
  induction es using concat_induction with
  | nil => simp
  | concat es e ih =>
    rw [List.map_append, ← List.append_assoc, List.map_cons, List.map_nil, forwarded_concat, ih]

omit [DecidableEq ι] [DecidableEq κ] in
theorem events_evidence (xs : List (Input ι κ)) (es : List (Event κ)) :
    events (xs ++ es.map .evidence) = events xs ++ es := by
  induction es using concat_induction with
  | nil => simp
  | concat es e ih =>
    rw [List.map_append, ← List.append_assoc, List.map_cons, List.map_nil, events_concat, ih,
      List.append_assoc]

theorem not_occupied {h t : List (Event κ)} {v : Visit κ}
    (others : ∀ w : Visit κ, w ≠ v → w.runway = v.runway → ¬ Open h w)
    (own : ∀ e ∈ t, e.visit = v) (closed : ¬ Open (h ++ t) v) :
    ¬ Occupied (h ++ t) v.runway := by
  rintro ⟨w, strip, o⟩
  by_cases same : w = v
  · exact closed (same ▸ o)
  · have : (h ++ t).filter (fun e => e.visit = w) = h.filter fun e => e.visit = w := by
      rw [List.filter_append]
      have : t.filter (fun e => e.visit = w) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e mem
        simp [own e mem, Ne.symm same]
      simp [this]
    exact others w same strip ((interleaving w this).mp o)

/-- After an issue, an allowed grant on the strip of the visit gets `outstanding`.  After
the issue, an observed clear, and a completion report, the same grant succeeds when no
other visit holds the strip. -/
theorem completion_restores (c : Authority.Setup ι) (xs : List (Input ι κ)) {v : Visit κ}
    {q : Authority.Request ι} {u : Authority.Owner ι}
    (grant : q.change c = .grant v.runway u)
    (allowed : Authority.Allows c (Authority.ledger c (forwarded c xs)) q)
    (others : ∀ w : Visit κ, w ≠ v → w.runway = v.runway → ¬ Open (events xs) w) :
    answer c (execute c (xs ++ [⟨v, .issued⟩].map .evidence)) q = .outstanding ∧
      answer c (execute c (xs ++ [⟨v, .issued⟩, ⟨v, .clear⟩, ⟨v, .completionReport⟩].map
        .evidence)) q = .ok := by
  constructor
  · rw [outstanding_iff c _ grant, forwarded_evidence, events_evidence]
    exact ⟨allowed, v, rfl, opening_opens _ (.inl rfl)⟩
  · rw [answer_iff, forwarded_evidence, events_evidence, grant]
    refine ⟨allowed, not_occupied others (by simp) ?_⟩
    rw [← unresolved_iff, replay_append]
    simp [next, Flags.unresolved]

/-- The stop-short sequence also restores the grant when no entry of the visit was
observed. -/
theorem stop_restores (c : Authority.Setup ι) (xs : List (Input ι κ)) {v : Visit κ}
    {q : Authority.Request ι} {u : Authority.Owner ι}
    (grant : q.change c = .grant v.runway u)
    (allowed : Authority.Allows c (Authority.ledger c (forwarded c xs)) q)
    (others : ∀ w : Visit κ, w ≠ v → w.runway = v.runway → ¬ Open (events xs) w)
    (noEntry : Event.mk v .entered ∉ events xs) :
    answer c (execute c (xs ++ [⟨v, .issued⟩, ⟨v, .cancel⟩, ⟨v, .acknowledge⟩, ⟨v, .stopShort⟩,
      ⟨v, .stopReport⟩].map .evidence)) q = .ok := by
  rw [answer_iff, forwarded_evidence, events_evidence, grant]
  refine ⟨allowed, not_occupied others (by simp) ?_⟩
  have en : (replay v (events xs)).entered = false := by
    simpa using mt (replay_represents v (events xs)).entered.mp noEntry
  rw [← unresolved_iff, replay_append]
  simp [next, Flags.unresolved, en]

end Demos.ATC.Issued
