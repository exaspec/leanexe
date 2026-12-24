module

public import Demos.ATC.WinterSpec
public import Demos.ATC.ConditionsHost

@[expose] public section

/-! The evidence test of `Demos.ATC.Winter.Evidence` computed from the replies of the existing
calls of the conditions module, and its theorems.

The host computes the test from words that it already holds or that the existing exports return:
the stored words of the plan condition, the `status` reply of each required row folded by
`decision` from 1, the reply of `notice` with tag 6 for the version's notice, which applies no
step and returns its code, the notice's words, and its four duties, and the reply of `advisory`
with tag 2 for the version's advisory at the query time.  `check` combines these words and
nothing else.  `evidence_iff` states that the result is `Evidence` for every history that the
host's words represent, `record_iff` does the same for the version's own record, and the
remaining theorems state what a positive answer requires, what blocks it, and which events
cannot change it. -/

namespace Demos.ATC.Winter

open Conditions

/-! The test. -/

/-- The test on words: the version is positive and equals the plan condition's version word, the
plan's `disordered` and `pending` words are 0, the decision word is 1 (eligible), the notice reply's
code is 0, its `received` word is 1, and its four duty words are 0, and the advisory's status
word is 4 (timely). -/
def check (v version pending disordered decision code received copy confirm relay notam
    advisory : UInt64) : Bool :=
  decide (0 < v) && version == v && disordered == 0 && pending == 0 && decision == 1 &&
    code == 0 && received == 1 && copy == 0 && confirm == 0 && relay == 0 && notam == 0 &&
    advisory == 4

/-- The decision word of an authorization at time `t`: `status` on the position row and on each
listed row, folded by `decision` from 1. -/
def decisionWord (H : Host) (a : Authorization UInt64) (t : UInt64) : UInt64 :=
  (a.required.map fun ρ => (status 0 (H.cond ρ.condition) (H.row ρ) t).status).foldl
    (fun acc st => (decision 0 acc st).2) 1

/-- The reply of `notice` with tag 6 for the notice of version `v`, which applies no step. -/
def noticeQuery (H : Host) (v : UInt64) : NoticeReply :=
  notice 0 (H.notice (noticeOf v)) (bit (noticeOf v).authoritative) (bit (noticeOf v).military) 6

/-- The reply of `advisory` with tag 2 for the advisory of version `v` at time `t`. -/
def advisoryQuery (H : Host) (s : Scenario) (v t : UInt64) : AdvisoryReply :=
  advisory 0 (H.advisory (s.advisory v)) (s.advisory v).deadline 2 t

/-- The test of the current review for version `v`, the authorization `a`, and time `t`. -/
def review (H : Host) (s : Scenario) (v : UInt64) (a : Authorization UInt64)
    (t : UInt64) : Bool :=
  let c := H.cond s.plan
  let n := noticeQuery H v
  check v c.version c.pending c.disordered (decisionWord H a t) n.code n.words.received n.copy
    n.confirm n.relay n.notam (advisoryQuery H s v t).status

/-- The record of version `v` at time `t`, current or not: the notice's `received` word, its
four duty words, and the advisory's status word. -/
def record (H : Host) (s : Scenario) (v t : UInt64) : List UInt64 :=
  let n := noticeQuery H v
  [n.words.received, n.copy, n.confirm, n.relay, n.notam, (advisoryQuery H s v t).status]

/-- The record that the specification gives version `v`, with the advisory status `st`. -/
def recordWords (h : List (Conditions.Event UInt64)) (v : UInt64) (st : AdvisoryStatus) :
    List UInt64 :=
  [ind (Received h (noticeOf v)), ind (CopyDue h (noticeOf v)), ind (ConfirmDue h (noticeOf v)),
    ind (RelayDue h (noticeOf v)), ind (NotamDue h (noticeOf v)), advisoryCodeOf st]

/-- The test on the checker's book. -/
def bookReview (b : Book UInt64) (s : Scenario) (v : UInt64) (a : Authorization UInt64)
    (t : UInt64) : Bool :=
  let c := b.conditions s.plan
  let n := b.notices (noticeOf v)
  decide (0 < v) && c.version == v && !c.disordered && c.recovered &&
    b.decision a t == .eligible && n.received && !(n.dues (noticeOf v)).copy &&
    !(n.dues (noticeOf v)).confirm && !(n.dues (noticeOf v)).relay &&
    !(n.dues (noticeOf v)).notam &&
    (b.advisories (s.advisory v)).status (s.advisory v).deadline t == .timely

/-! Words and indicators. -/

theorem ind_one {p : Prop} [Decidable p] : ind p = 1 ↔ p := by
  by_cases q : p <;> simp [ind, q]

theorem ind_zero {p : Prop} [Decidable p] : ind p = 0 ↔ ¬ p := by
  by_cases q : p <;> simp [ind, q]

theorem not_iff_bool {b : Bool} {p : Prop} (e : b = true ↔ p) : ((!b) = true ↔ ¬ p) := by
  cases b <;> simp_all

theorem decisionCode_one (d : Decision) : decisionCode d = 1 ↔ d = .eligible := by
  cases d <;> decide

theorem advisoryCode_four (st : AdvisoryStatus) : advisoryCodeOf st = 4 ↔ st = .timely := by
  cases st <;> decide

theorem advisoryCodeOf_inj {a b : AdvisoryStatus} :
    advisoryCodeOf a = advisoryCodeOf b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem flag_ind {w : UInt64} (ok : isFlag w = true) {p : Prop} [Decidable p]
    (e : flag w = true ↔ p) : w = ind p := by
  rcases flag_cases ok with rfl | rfl <;> by_cases q : p <;> simp_all [ind]

/-! The checker's test and the specification. -/

/-- The checker's test after every history is the specification's evidence. -/
theorem book_evidence_iff (s : Scenario) (h : List (Conditions.Event UInt64)) (v : UInt64)
    (a : Authorization UInt64) (t : UInt64) :
    bookReview (run h) s v a t = true ↔ Evidence s h v a t := by
  have rep := run_represents h
  have cr := rep.conditions s.plan
  have received := (rep.notices (noticeOf v)).received
  obtain ⟨dc, df, dr, dn⟩ := dues_spec h (noticeOf v)
  have adv := advisory_spec h (s.advisory v) t .timely
  have dec := decision_spec h a t .eligible
  unfold bookReview Evidence Received
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, cr.version, cr.recovered,
    not_iff_bool cr.disordered, dec, received, not_iff_bool dc, not_iff_bool df,
    not_iff_bool dr, not_iff_bool dn, adv, and_assoc]

/-! The host's test and the specification. -/

theorem decisionWord_spec {H : Host} {h : List (Conditions.Event UInt64)} (rep : H.Represents h)
    (a : Authorization UInt64) (t : UInt64) :
    decisionWord H a t = decisionCode ((run h).decision a t) := by
  have each : ∀ ρ : Row UInt64,
      (status 0 (H.cond ρ.condition) (H.row ρ) t).status = ((run h).status ρ t).code := by
    intro ρ
    rw [status_reply 0 (rep.conds ρ.condition).1 (rep.rows ρ).1 t, (status_holds rep ρ t).1]
  unfold decisionWord
  rw [show (a.required.map fun ρ => (status 0 (H.cond ρ.condition) (H.row ρ) t).status) =
      (a.required.map fun ρ => (run h).status ρ t).map Status.code by
    rw [List.map_map]
    exact List.map_congr_left fun ρ _ => each ρ, List.foldl_map]
  exact (decision_holds h a t).1

theorem noticeQuery_spec {H : Host} {h : List (Conditions.Event UInt64)} (rep : H.Represents h)
    (v : UInt64) :
    (noticeQuery H v).code = 0 ∧ (noticeQuery H v).words.received = ind (Received h (noticeOf v)) ∧
      [(noticeQuery H v).copy, (noticeQuery H v).confirm, (noticeQuery H v).relay,
        (noticeQuery H v).notam] = noticeDuties h (noticeOf v) := by
  have ok := (rep.notices (noticeOf v)).1
  have reply := notice_reply 0 ok (noticeOf v).authoritative (noticeOf v).military
    (tag := 6) (by decide)
  rw [noticeStep_six] at reply
  unfold noticeQuery
  rw [reply]
  refine ⟨rfl, ?_, notice_flags rep (noticeOf v)⟩
  have isf : isFlag (H.notice (noticeOf v)).received = true := by
    simp only [noticeValid, Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1
  refine flag_ind isf ?_
  have r := ((run_represents h).notices (noticeOf v)).received
  rw [← (rep.notices (noticeOf v)).2] at r
  exact r

theorem advisoryQuery_spec {H : Host} {h : List (Conditions.Event UInt64)} (rep : H.Represents h)
    (s : Scenario) (v t : UInt64) (st : AdvisoryStatus) :
    (advisoryQuery H s v t).status = advisoryCodeOf st ↔ AdvisoryHolds h (s.advisory v) t st := by
  unfold advisoryQuery
  rw [advisory_query 0 (rep.advisories (s.advisory v)).1, advisory_holds rep (s.advisory v) t st]
  exact advisoryCodeOf_inj.trans eq_comm

/-- The host's test on words that represent a history is the specification's evidence. -/
theorem evidence_iff {H : Host} {h : List (Conditions.Event UInt64)} (rep : H.Represents h)
    (s : Scenario) (v : UInt64) (a : Authorization UInt64) (t : UInt64) :
    review H s v a t = true ↔ Evidence s h v a t := by
  obtain ⟨cv, cp, cd⟩ := cond_spec rep s.plan
  obtain ⟨nc, nr, nd⟩ := noticeQuery_spec rep v
  simp only [noticeDuties, List.cons.injEq, and_true] at nd
  obtain ⟨dc, df, dr, dn⟩ := nd
  have adv : (advisoryQuery H s v t).status = 4 ↔ AdvisoryHolds h (s.advisory v) t .timely :=
    advisoryQuery_spec rep s v t .timely
  have dec : decisionWord H a t = 1 ↔ Decides h a t .eligible := by
    rw [decisionWord_spec rep, decisionCode_one, decision_spec]
  unfold review check Evidence
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, cv, cp, cd, nc, nr, dc, df, dr, dn,
    ind_zero, ind_one, Decidable.not_not, dec, adv, and_assoc, true_and]

/-- For every history, the test on the words of the host that processed it is the evidence. -/
theorem history_evidence (s : Scenario) (h : List (Conditions.Event UInt64)) (v : UInt64)
    (a : Authorization UInt64) (t : UInt64) :
    review (Host.ofHistory h) s v a t = true ↔ Evidence s h v a t :=
  evidence_iff (represents_history h) s v a t

/-- The host's test and the checker's test agree. -/
theorem host_book {H : Host} {h : List (Conditions.Event UInt64)} (rep : H.Represents h)
    (s : Scenario) (v : UInt64) (a : Authorization UInt64) (t : UInt64) :
    review H s v a t = bookReview (run h) s v a t := by
  rw [Bool.eq_iff_iff, evidence_iff rep, book_evidence_iff]

/-- The record of a version on words that represent a history: its receipt, its four duties, and
the advisory status `st` exactly when `st` is the specification's status. -/
theorem record_iff {H : Host} {h : List (Conditions.Event UInt64)} (rep : H.Represents h)
    (s : Scenario) (v t : UInt64) (st : AdvisoryStatus) :
    record H s v t = recordWords h v st ↔ AdvisoryHolds h (s.advisory v) t st := by
  obtain ⟨-, nr, nd⟩ := noticeQuery_spec rep v
  simp only [noticeDuties, List.cons.injEq, and_true] at nd
  obtain ⟨dc, df, dr, dn⟩ := nd
  unfold record recordWords
  simp only [List.cons.injEq, and_true, nr, dc, df, dr, dn, true_and]
  exact advisoryQuery_spec rep s v t st

/-! What a positive answer requires. -/

/-- A positive answer requires, for every required row that the host binds to the plan
condition, an accepted report made for `v` after the observed recovery of `v`, which followed the
change to `v`: fresh on arrival, positive, received by `t`, and with `t` in its lifetime.  Every
required row is met, the notice of `v` was received and then copied and relayed, an unsuccessful
attempt to reach management after its receipt was followed by a NOTAM, and the advisory of `v`
was opened and then issued at a time no later than `t` and its deadline. -/
theorem evidence_requires {s : Scenario} {h : List (Conditions.Event UInt64)} {v : UInt64}
    {a : Authorization UInt64} {t : UInt64} (e : Evidence s h v a t) :
    (∀ ρ ∈ a.required, ρ.condition = s.plan →
      ∃ b₁ b₂ r after, Accepted h ρ (b₁ ++ .recover s.plan v :: b₂) r after ∧
        Event.change s.plan v ∈ b₁ ∧ r.version = v ∧ r.outcome = .positive ∧
        r.received ≤ t ∧ r.start ≤ t ∧ t ≤ r.stop) ∧
    (∀ ρ ∈ a.required, Met h ρ t) ∧ Received h (noticeOf v) ∧
    List.Sublist [.received, .copied] (noticeSteps (noticeOf v) h) ∧
    List.Sublist [.received, .relayed] (noticeSteps (noticeOf v) h) ∧
    (List.Sublist [.received, .unreachable] (noticeSteps (noticeOf v) h) →
      List.Sublist [.received, .unreachable, .notam] (noticeSteps (noticeOf v) h)) ∧
    ∃ x, IssuedAt h (s.advisory v) x ∧ x ≤ t ∧ x ≤ s.deadline v := by
  obtain ⟨pos, ver, -, -, eligible, received, copy, -, relay, notam, timely⟩ := e
  refine ⟨fun ρ mem dep => ?_, eligible, received, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, before, r, after, acc, -, rec_t, ⟨rv, recovered, vh⟩, start, stop, positive⟩ :=
      eligible ρ mem
    rw [dep] at rv recovered vh
    have rv' : r.version = v := by rw [← vh, ver]
    have bv : version before s.plan = v := by rw [← rv, rv']
    rcases recovered with zero | ⟨b₁, b₂, split, mem₁⟩
    · rw [bv] at zero
      rw [zero] at pos
      exact absurd pos (by decide)
    · rw [bv] at split mem₁
      exact ⟨b₁, b₂, r, after, split ▸ acc, mem₁, rv', positive, rec_t, start, stop⟩
  · exact Classical.byContradiction fun n => copy ⟨received, n⟩
  · exact Classical.byContradiction fun n => relay ⟨received, n⟩
  · exact fun u => Classical.byContradiction fun n => notam ⟨u, n⟩
  · obtain ⟨-, x, at_, le_t, le_d⟩ := timely
    exact ⟨x, at_, le_t, le_d⟩

/-- A positive answer is about the plan's current version. -/
theorem evidence_current {s : Scenario} {h : List (Conditions.Event UInt64)} {v : UInt64}
    {a : Authorization UInt64} {t : UInt64} (e : Evidence s h v a t) :
    0 < v ∧ v = version h s.plan :=
  ⟨e.1, e.2.1.symm⟩

/-! What blocks a positive answer. -/

/-- Without the receipt of its report no duty of the notice is outstanding, and the evidence
still fails. -/
theorem unreceived_blocks {s : Scenario} {h : List (Conditions.Event UInt64)} {v : UInt64}
    (nr : ¬ Received h (noticeOf v)) (a : Authorization UInt64) (t : UInt64) :
    ¬ Evidence s h v a t ∧ ¬ CopyDue h (noticeOf v) ∧ ¬ ConfirmDue h (noticeOf v) ∧
      ¬ RelayDue h (noticeOf v) ∧ ¬ NotamDue h (noticeOf v) := by
  refine ⟨fun e => nr e.2.2.2.2.2.1, fun c => nr c.1, fun c => nr c.1, fun c => nr c.1,
    fun c => nr ?_⟩
  exact c.1.subset (by simp)

/-- A relay that did not follow the receipt blocks the evidence. -/
theorem relay_blocks {s : Scenario} {h : List (Conditions.Event UInt64)} {v : UInt64}
    (nr : ¬ List.Sublist [.received, .relayed] (noticeSteps (noticeOf v) h))
    (a : Authorization UInt64) (t : UInt64) : ¬ Evidence s h v a t :=
  fun e => (evidence_requires e).2.2.2.2.1 |> nr

/-- Without an issue of the version's own advisory after its opening, at or before both the
query time and the deadline, the evidence fails. -/
theorem issue_blocks {s : Scenario} {h : List (Conditions.Event UInt64)} {v : UInt64} {t : UInt64}
    (none : ∀ x, IssuedAt h (s.advisory v) x → t < x ∨ s.deadline v < x)
    (a : Authorization UInt64) : ¬ Evidence s h v a t := fun e => by
  obtain ⟨x, at_, le_t, le_d⟩ := (evidence_requires e).2.2.2.2.2.2
  rcases none x at_ with lt | lt
  · exact absurd le_t (UInt64.not_le.mpr lt)
  · exact absurd le_d (UInt64.not_le.mpr lt)

/-- A disordered plan condition blocks the evidence. -/
theorem disorder_blocks {s : Scenario} {h : List (Conditions.Event UInt64)}
    (d : Disordered h s.plan) (v : UInt64) (a : Authorization UInt64) (t : UInt64) :
    ¬ Evidence s h v a t :=
  fun e => e.2.2.1 d

/-- A plan version without an observed recovery blocks the evidence. -/
theorem unrecovered_blocks {s : Scenario} {h : List (Conditions.Event UInt64)}
    (nr : ¬ Recovered h s.plan) (v : UInt64) (a : Authorization UInt64) (t : UInt64) :
    ¬ Evidence s h v a t :=
  fun e => nr e.2.2.2.1

/-- A plan change to a greater version makes the reports of every row bound to the plan
condition stale: after it, the evidence of every version fails for an authorization that
requires such a row, at every time, until a new report of that row, whatever else follows. -/
theorem stale_blocks {s : Scenario} (h g : List (Conditions.Event UInt64)) {w : UInt64}
    (fresh : version h s.plan < w) {a : Authorization UInt64} {ρ : Row UInt64}
    (mem : ρ ∈ a.required) (dep : ρ.condition = s.plan) (none : ∀ r, Event.report ρ r ∉ g)
    (v t : UInt64) : ¬ Evidence s (h ++ .change s.plan w :: g) v a t := fun e => by
  obtain ⟨-, -, before, r, after, ⟨eq, -⟩, -, -, ⟨rv, -, vh⟩, -⟩ := e.2.2.2.2.1 ρ mem
  rw [dep] at rv vh
  have big : w ≤ version (h ++ .change s.plan w :: g) s.plan := le_version (by simp)
  rcases List.append_eq_append_iff.mp eq.symm with ⟨m, hm, -⟩ | ⟨c, hc, tail⟩
  · have le : version before s.plan ≤ version h s.plan := by
      rw [hm]
      exact version_append before m s.plan
    rw [vh, rv] at big
    exact absurd (UInt64.lt_of_le_of_lt (UInt64.le_trans big le) fresh) (UInt64.lt_irrefl w)
  · cases c with
    | nil => simp at tail
    | cons x c =>
      simp only [List.cons_append, List.cons.injEq] at tail
      exact none r (tail.2 ▸ by simp)

/-- After a change of the plan to version `w`, no smaller version gives evidence, whatever
follows. -/
theorem superseded {s : Scenario} {v w : UInt64} (lt : v < w) (h g : List (Conditions.Event UInt64))
    (a : Authorization UInt64) (t : UInt64) :
    ¬ Evidence s (h ++ .change s.plan w :: g) v a t := fun e => by
  have big : w ≤ version (h ++ .change s.plan w :: g) s.plan := le_version (by simp)
  have eq := (evidence_current e).2
  rw [← eq] at big
  exact absurd lt (UInt64.not_lt.mpr big)

/-! Events that cannot change the answer. -/

/-- Two books agree on everything that the evidence of version `v` reads. -/
structure Agree (s : Scenario) (v : UInt64) (b b' : Book UInt64) : Prop where
  conditions : b.conditions = b'.conditions
  rows : b.rows = b'.rows
  notice : b.notices (noticeOf v) = b'.notices (noticeOf v)
  advisory : b.advisories (s.advisory v) = b'.advisories (s.advisory v)

theorem Agree.step {s : Scenario} {v : UInt64} {b b' : Book UInt64} (ag : Agree s v b b')
    (e : Conditions.Event UInt64) : Agree s v (b.step e) (b'.step e) := by
  obtain ⟨hc, hr, hn, ha⟩ := ag
  cases e with
  | notice m x =>
    refine ⟨hc, hr, ?_, ha⟩
    simp only [Book.step]
    by_cases same : noticeOf v = m
    · subst same
      simp [hn]
    · simp [same, hn]
  | advisory y x =>
    refine ⟨hc, hr, hn, ?_⟩
    simp only [Book.step]
    by_cases same : s.advisory v = y
    · rw [← same]
      simp [ha]
    · simp [same, ha]
  | _ => exact ⟨by simp [Book.step, hc], by simp [Book.step, hc, hr], by simp [Book.step, hn],
      by simp [Book.step, ha]⟩

theorem Agree.trans {s : Scenario} {v : UInt64} {b b' b'' : Book UInt64} (one : Agree s v b b')
    (two : Agree s v b' b'') : Agree s v b b'' :=
  ⟨one.conditions.trans two.conditions, one.rows.trans two.rows, one.notice.trans two.notice,
    one.advisory.trans two.advisory⟩

theorem Agree.foldl {s : Scenario} {v : UInt64} {b b' : Book UInt64} (ag : Agree s v b b')
    (l : List (Conditions.Event UInt64)) :
    Agree s v (l.foldl Book.step b) (l.foldl Book.step b') := by
  induction l generalizing b b' with
  | nil => exact ag
  | cons e l ih => exact ih (ag.step e)

theorem agree_foreign {s : Scenario} {v : UInt64} {e : Conditions.Event UInt64} (f : Foreign s v e)
    (b : Book UInt64) : Agree s v (b.step e) b := by
  cases e with
  | notice m x =>
    have ne : noticeOf v ≠ m := fun eq => f eq.symm
    exact ⟨rfl, rfl, by simp [Book.step, ne], rfl⟩
  | advisory y x =>
    have ne : s.advisory v ≠ y := fun eq => f eq.symm
    exact ⟨rfl, rfl, rfl, by simp [Book.step, ne]⟩
  | query ρ x => exact ⟨rfl, rfl, rfl, rfl⟩
  | pilot p x => exact ⟨rfl, rfl, rfl, rfl⟩
  | change c w => exact f.elim
  | recover c w => exact f.elim
  | report ρ r => exact f.elim

theorem Agree.review {s : Scenario} {v : UInt64} {b b' : Book UInt64} (ag : Agree s v b b')
    (a : Authorization UInt64) (t : UInt64) : bookReview b s v a t = bookReview b' s v a t := by
  have dec : b.decision a t = b'.decision a t := by
    unfold Book.decision Book.status
    rw [ag.rows, ag.conditions]
  simp only [bookReview, ag.conditions, ag.notice, ag.advisory, dec]

theorem foreign_run {s : Scenario} {v : UInt64} (h₁ es h₂ : List (Conditions.Event UInt64))
    (fs : ∀ e ∈ es, Foreign s v e) : Agree s v (run (h₁ ++ es ++ h₂)) (run (h₁ ++ h₂)) := by
  have mid : Agree s v (es.foldl Book.step (run h₁)) (run h₁) := by
    revert fs
    induction es using Issued.concat_induction with
    | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
    | concat es e ih =>
      intro fs
      have fe := fs e (by simp)
      have rest := ih fun x m => fs x (by simp [m])
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (agree_foreign fe _).trans rest
  simp only [run, List.foldl_append]
  exact mid.foldl h₂

/-- Steps of other notices and other advisories, queries, and pilot steps, inserted anywhere in
a history, do not change the evidence of version `v` at any time. -/
theorem foreign_insert (s : Scenario) (v : UInt64) (h₁ es h₂ : List (Conditions.Event UInt64))
    (fs : ∀ e ∈ es, Foreign s v e) (a : Authorization UInt64) (t : UInt64) :
    Evidence s (h₁ ++ es ++ h₂) v a t ↔ Evidence s (h₁ ++ h₂) v a t := by
  rw [← book_evidence_iff, ← book_evidence_iff, (foreign_run h₁ es h₂ fs).review]

theorem steps_insert {s : Scenario} {v : UInt64} (h₁ es h₂ : List (Conditions.Event UInt64))
    (us : ∀ e ∈ es, Unrelated s v e) :
    noticeSteps (noticeOf v) (h₁ ++ es ++ h₂) = noticeSteps (noticeOf v) (h₁ ++ h₂) ∧
      advisorySteps (s.advisory v) (h₁ ++ es ++ h₂) = advisorySteps (s.advisory v) (h₁ ++ h₂) := by
  have n : noticeSteps (noticeOf v) es = [] := by
    unfold noticeSteps
    rw [List.filterMap_eq_nil_iff]
    intro e mem
    cases e with
    | notice m x =>
      have u : m ≠ noticeOf v := us _ mem
      simp [u]
    | _ => rfl
  have d : advisorySteps (s.advisory v) es = [] := by
    unfold advisorySteps
    rw [List.filterMap_eq_nil_iff]
    intro e mem
    cases e with
    | advisory y x =>
      have u : y ≠ s.advisory v := us _ mem
      simp [u]
    | _ => rfl
  unfold noticeSteps advisorySteps at *
  simp only [List.filterMap_append, n, d, List.append_nil, and_self]

/-- Every event but a step of the version's own notice or advisory, inserted anywhere in a
history, leaves the version's record unchanged: its receipt, its four duties, and its advisory's
status at every time, an earlier missed deadline included. -/
theorem record_insert (s : Scenario) (v : UInt64) (h₁ es h₂ : List (Conditions.Event UInt64))
    (us : ∀ e ∈ es, Unrelated s v e) :
    (Received (h₁ ++ es ++ h₂) (noticeOf v) ↔ Received (h₁ ++ h₂) (noticeOf v)) ∧
    (CopyDue (h₁ ++ es ++ h₂) (noticeOf v) ↔ CopyDue (h₁ ++ h₂) (noticeOf v)) ∧
    (ConfirmDue (h₁ ++ es ++ h₂) (noticeOf v) ↔ ConfirmDue (h₁ ++ h₂) (noticeOf v)) ∧
    (RelayDue (h₁ ++ es ++ h₂) (noticeOf v) ↔ RelayDue (h₁ ++ h₂) (noticeOf v)) ∧
    (NotamDue (h₁ ++ es ++ h₂) (noticeOf v) ↔ NotamDue (h₁ ++ h₂) (noticeOf v)) ∧
    ∀ t st, AdvisoryHolds (h₁ ++ es ++ h₂) (s.advisory v) t st ↔
      AdvisoryHolds (h₁ ++ h₂) (s.advisory v) t st := by
  obtain ⟨n, d⟩ := steps_insert h₁ es h₂ us
  refine ⟨by simp only [Received, n], by simp only [CopyDue, Received, n],
    by simp only [ConfirmDue, Received, n], by simp only [RelayDue, Received, n],
    by simp only [NotamDue, n], fun t st => ?_⟩
  cases st <;> simp only [AdvisoryHolds, IssuedAt, d]

/-- The advisory status of version `v` at time `t`, an overdue or late status included, stays
after every later event that is not a step of its notice or advisory: plan changes, reports,
and the actions of other versions. -/
theorem status_kept {s : Scenario} {v : UInt64} {h : List (Conditions.Event UInt64)} {t : UInt64}
    {st : AdvisoryStatus} (holds : AdvisoryHolds h (s.advisory v) t st)
    (g : List (Conditions.Event UInt64)) (us : ∀ e ∈ g, Unrelated s v e) :
    AdvisoryHolds (h ++ g) (s.advisory v) t st := by
  have r := (record_insert s v h g [] us).2.2.2.2.2 t st
  simp only [List.append_nil] at r
  exact r.mpr holds

theorem foreign_actions {s : Scenario} {v w : UInt64} (ne : v ≠ w) (as : List Action) :
    ∀ e ∈ actions s w as, Foreign s v e ∧ Unrelated s v e := by
  have nn : noticeOf w ≠ noticeOf v := fun eq => ne (congrArg Notice.key eq).symm
  have na : s.advisory w ≠ s.advisory v := fun eq => ne (congrArg Advisory.key eq).symm
  intro e mem
  obtain ⟨x, -, mem⟩ := List.mem_flatMap.mp mem
  cases x <;> simp only [Action.events, List.mem_cons, List.not_mem_nil, or_false] at mem
  all_goals first
    | (obtain rfl | rfl := mem
       · exact ⟨nn, nn⟩
       · exact ⟨na, na⟩)
    | (subst mem; first | exact ⟨nn, nn⟩ | exact ⟨na, na⟩)

/-- The actions of another version, inserted anywhere in a history, change neither the evidence
of version `v` nor its record at any time. -/
theorem other_version (s : Scenario) {v w : UInt64} (ne : v ≠ w)
    (h₁ h₂ : List (Conditions.Event UInt64)) (as : List Action) (a : Authorization UInt64)
    (t : UInt64) :
    (Evidence s (h₁ ++ actions s w as ++ h₂) v a t ↔ Evidence s (h₁ ++ h₂) v a t) ∧
    (Received (h₁ ++ actions s w as ++ h₂) (noticeOf v) ↔ Received (h₁ ++ h₂) (noticeOf v)) ∧
    (CopyDue (h₁ ++ actions s w as ++ h₂) (noticeOf v) ↔ CopyDue (h₁ ++ h₂) (noticeOf v)) ∧
    (ConfirmDue (h₁ ++ actions s w as ++ h₂) (noticeOf v) ↔ ConfirmDue (h₁ ++ h₂) (noticeOf v)) ∧
    (RelayDue (h₁ ++ actions s w as ++ h₂) (noticeOf v) ↔ RelayDue (h₁ ++ h₂) (noticeOf v)) ∧
    (NotamDue (h₁ ++ actions s w as ++ h₂) (noticeOf v) ↔ NotamDue (h₁ ++ h₂) (noticeOf v)) ∧
    ∀ st, AdvisoryHolds (h₁ ++ actions s w as ++ h₂) (s.advisory v) t st ↔
      AdvisoryHolds (h₁ ++ h₂) (s.advisory v) t st := by
  have fa := foreign_actions (s := s) ne as
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := record_insert s v h₁ (actions s w as) h₂
    fun e m => (fa e m).2
  exact ⟨foreign_insert s v h₁ _ h₂ (fun e m => (fa e m).1) a t, r1, r2, r3, r4, r5, r6 t⟩

/-- Later actions for another version do not change the response for version `v` at a fixed
query time: neither the evidence nor any part of the record. -/
theorem later_actions (s : Scenario) {v w : UInt64} (ne : v ≠ w)
    (h : List (Conditions.Event UInt64)) (as : List Action) (a : Authorization UInt64)
    (t : UInt64) :
    (Evidence s (h ++ actions s w as) v a t ↔ Evidence s h v a t) ∧
    (Received (h ++ actions s w as) (noticeOf v) ↔ Received h (noticeOf v)) ∧
    (CopyDue (h ++ actions s w as) (noticeOf v) ↔ CopyDue h (noticeOf v)) ∧
    (ConfirmDue (h ++ actions s w as) (noticeOf v) ↔ ConfirmDue h (noticeOf v)) ∧
    (RelayDue (h ++ actions s w as) (noticeOf v) ↔ RelayDue h (noticeOf v)) ∧
    (NotamDue (h ++ actions s w as) (noticeOf v) ↔ NotamDue h (noticeOf v)) ∧
    ∀ st, AdvisoryHolds (h ++ actions s w as) (s.advisory v) t st ↔
      AdvisoryHolds h (s.advisory v) t st := by
  have o := other_version s ne h [] as a t
  simp only [List.append_nil] at o
  exact o

end Demos.ATC.Winter
