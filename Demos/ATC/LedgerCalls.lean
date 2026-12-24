module

public import Demos.ATC.LedgerRefine
public import Demos.ATC.LedgerRoster

@[expose] public section

/-! The host's word tables and calls.  The host keeps, for each runway key `(airport, strip)`, the
two owner words that the last call for that runway returned, and for each visit key the flag word
that the last call for that visit returned, all starting at zero (`Storage`).  For each input of
the history it makes the calls of `Storage.call`: one `observe` call for an observation; for a
proposal, a `start` call, one `tally` call for each listed visit with that visit's bound runway
and stored flag word, one `gather` call for each check's code, and a `propose` call with the stored
owner words of the visit's runway and the visit's flag word; for a reconciliation, the `gather`
calls and a `reconcile` call.  A notice needs no call and is recorded.  The host stores the words
that each call returns under the same keys.

After every history the tables encode the typed machine's state (`storage_run`), and the replies
of the calls are the codes of the specified replies (`storage_replies`).  On arbitrary words, a
granted proposal read a free owner, a fresh flag word, the complete word 1, a duty word 0, and met
checks (`propose_granted`); a tally fold that ends with duty 0 and complete 1 started from the
complete word 1 and listed no visit of the runway with an open duty or a malformed flag word
(`roster_clear`); and a reconciliation changes the stored owner words only when they name its own
visit (`reconcile_owner_words`). -/

namespace Demos.ATC.Ledger.Words

open Demos.ATC.Ledger

/-- A runway key: airport and physical strip words. -/
abbrev Pair := UInt64 × UInt64

structure Storage where
  owner : Pair → Pair
  slot : UInt64 → UInt64

def Storage.empty : Storage := ⟨fun _ => (0, 0), fun _ => 0⟩

/-- The requirement fold of the checks' codes, from 0. -/
def checksWord (cs : List Result) : UInt64 := cs.foldl (fun acc c => gather acc c.code) 0

/-- The tally of a roster for runway `r`, from `start`. -/
def rosterWords (bind : UInt64 → Visit Pair) (m : Storage) (r : Pair) (roster : List UInt64)
    (complete : Bool) : Pair :=
  roster.foldl (fun t j => tally r.1 r.2 t.1 t.2 (bind j).runway.1 (bind j).runway.2 (m.slot j))
    (start (bit complete))

/-- The calls for one input, and the tables after them. -/
def Storage.call (bind : UInt64 → Visit Pair) (m : Storage) :
    Input Pair UInt64 → Storage × UInt64
  | .observe k o =>
    let out := observe (m.slot k) o.tag
    (⟨m.owner, put m.slot k out.1⟩, out.2)
  | .notice .. => (m, 1)
  | .propose k roster complete cs =>
    let r := (bind k).runway
    let t := rosterWords bind m r roster complete
    let out := propose k (m.owner r).1 (m.owner r).2 (m.slot k) t.1 t.2 (checksWord cs)
    (⟨put m.owner r (out.1, out.2.1), put m.slot k out.2.2.1⟩, out.2.2.2)
  | .reconcile k cs =>
    let r := (bind k).runway
    let out := reconcile k (m.owner r).1 (m.owner r).2 (m.slot k) (checksWord cs)
    (⟨put m.owner r (out.1, out.2.1), put m.slot k out.2.2.1⟩, out.2.2.2)

def Storage.run (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64)) : Storage :=
  h.foldl (fun m x => (m.call bind x).1) Storage.empty

def Storage.replies (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64)) : List UInt64 :=
  (h.foldl (fun (acc : Storage × List UInt64) x =>
    ((acc.1.call bind x).1, acc.2 ++ [(acc.1.call bind x).2])) (Storage.empty, [])).2

/-- The tables encode the typed state, whose every slot is reachable. -/
structure Storage.Represents (m : Storage) (st : State Pair UInt64) : Prop where
  owner : ∀ r, m.owner r = ownerWords (st.owner r)
  slot : ∀ k, m.slot k = (st.slot k).word
  reach : ∀ k, (st.slot k).Reach

theorem Storage.empty_represents : Storage.empty.Represents State.empty :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ h => by simp [State.empty] at h⟩

theorem reach_observe {s : Slot} (r : s.Reach) (o : Observation) : (observeSlot s o).Reach := by
  unfold observeSlot
  split
  · exact fun _ => rfl
  · exact r

theorem reach_grant (s : Slot) : (grantSlot s).Reach := fun _ => rfl

theorem reach_release (s : Slot) : (releaseSlot s).Reach := by
  intro h
  simp [releaseSlot] at h

theorem checksWord_eq (cs : List Result) :
    checksWord cs = accWord (cs.foldl Ledger.gather none) :=
  gather_fold cs none

theorem rosterWords_eq {bind : UInt64 → Visit Pair} {m : Storage} {st : State Pair UInt64}
    (rep : m.Represents st) (r : Pair) (roster : List UInt64) (complete : Bool) :
    rosterWords bind m r roster complete =
      (bit (st.tally bind r roster complete).complete,
        bit (st.tally bind r roster complete).duty) := by
  unfold rosterWords State.tally
  rw [start_word]
  generalize Tally.start complete = t0
  induction roster generalizing t0 with
  | nil => rfl
  | cons j roster ih =>
    simp only [List.foldl_cons]
    rw [rep.slot j, tally_word r.1 r.2 _ _ t0 (rep.reach j)]
    exact ih _

theorem summary_eq (cs : List Result) : summary cs = (cs.foldl Ledger.gather none).getD .unknown :=
  rfl

/-- The calls for one input reply with the code of the typed reply and leave tables that encode
the typed state after the input. -/
theorem call_step {bind : UInt64 → Visit Pair} {m : Storage} {st : State Pair UInt64}
    (rep : m.Represents st) (x : Input Pair UInt64) :
    (m.call bind x).2 = (step bind st x).2.code ∧
      (m.call bind x).1.Represents (step bind st x).1 := by
  cases x with
  | observe k o =>
    have w := observe_word (rep.reach k) o
    simp only [Storage.call, step, rep.slot k, w]
    refine ⟨rfl, rep.owner, fun j => ?_, fun j => ?_⟩
    · by_cases e : j = k
      · subst e
        simp [put]
      · simp [put, e, rep.slot j]
    · by_cases e : j = k
      · subst e
        simp only [put, ↓reduceIte]
        exact reach_observe (rep.reach j) o
      · simp only [put, e, ↓reduceIte]
        exact rep.reach j
  | notice r n => exact ⟨rfl, rep⟩
  | propose k roster complete cs =>
    have w := propose_word k (st.owner (bind k).runway) (rep.reach k)
      (st.tally bind (bind k).runway roster complete) (cs.foldl Ledger.gather none)
    simp only [Storage.call, step, rep.owner, rep.slot k, rosterWords_eq rep, checksWord_eq, w,
      ← summary_eq]
    by_cases g : grantReply (st.owner (bind k).runway) (st.slot k)
        (st.tally bind (bind k).runway roster complete) (summary cs) = .granted
    · simp only [g, ↓reduceIte]
      refine ⟨by first | trivial | rfl, fun r => ?_, fun j => ?_, fun j => ?_⟩
      · by_cases e : r = (bind k).runway
        · subst e
          simp [put, ownerWords]
        · simp [put, e, rep.owner r]
      · by_cases e : j = k
        · subst e
          simp [put]
        · simp [put, e, rep.slot j]
      · by_cases e : j = k
        · subst e
          simp only [put, ↓reduceIte]
          exact reach_grant _
        · simp only [put, e, ↓reduceIte]
          exact rep.reach j
    · simp only [g, ↓reduceIte]
      refine ⟨by first | trivial | rfl, fun r => ?_, fun j => ?_, rep.reach⟩
      · by_cases e : r = (bind k).runway
        · subst e
          simp [put]
        · simp [put, e, rep.owner r]
      · by_cases e : j = k
        · subst e
          simp [put]
        · simp [put, e, rep.slot j]
  | reconcile k cs =>
    have w := reconcile_word k (st.owner (bind k).runway) (rep.reach k)
      (cs.foldl Ledger.gather none)
    simp only [Storage.call, step, rep.owner, rep.slot k, checksWord_eq, w, ← summary_eq]
    by_cases g : releaseReply (st.owner (bind k).runway) k (st.slot k) (summary cs) = .reconciled
    · simp only [g, ↓reduceIte]
      refine ⟨by first | trivial | rfl, fun r => ?_, fun j => ?_, fun j => ?_⟩
      · by_cases e : r = (bind k).runway
        · subst e
          simp [put]
        · simp [put, e, rep.owner r]
      · by_cases e : j = k
        · subst e
          simp [put]
        · simp [put, e, rep.slot j]
      · by_cases e : j = k
        · subst e
          simp only [put, ↓reduceIte]
          exact reach_release _
        · simp only [put, e, ↓reduceIte]
          exact rep.reach j
    · simp only [g, ↓reduceIte]
      refine ⟨by first | trivial | rfl, fun r => ?_, fun j => ?_, rep.reach⟩
      · by_cases e : r = (bind k).runway
        · subst e
          simp [put]
        · simp [put, e, rep.owner r]
      · by_cases e : j = k
        · subst e
          simp [put]
        · simp [put, e, rep.slot j]

/-- After every history, the host's tables encode the typed machine's state. -/
theorem storage_run (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64)) :
    (Storage.run bind h).Represents (run bind h) := by
  induction h using concat_induction with
  | nil => exact Storage.empty_represents
  | concat h x ih =>
    have : Storage.run bind (h ++ [x]) = ((Storage.run bind h).call bind x).1 := by
      simp [Storage.run, List.foldl_append]
    rw [this, run_snoc]
    exact (call_step ih x).2

/-- The calls' replies over every history are the codes of the specified replies. -/
theorem storage_replies (bind : UInt64 → Visit Pair) (h : List (Input Pair UInt64)) :
    Storage.replies bind h = (specReplies bind h).map Reply.code := by
  have gen : ∀ h : List (Input Pair UInt64),
      h.foldl (fun (acc : Storage × List UInt64) x =>
          ((acc.1.call bind x).1, acc.2 ++ [(acc.1.call bind x).2])) (Storage.empty, []) =
        (Storage.run bind h, (specReplies bind h).map Reply.code) := by
    intro h
    induction h using concat_induction with
    | nil => rfl
    | concat h x ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih, specReplies_snoc, (call_step (storage_run bind h) x).1, step_reply
        (run_represents bind h) x]
      simp [Storage.run, List.foldl_append]
  rw [Storage.replies, gen h]

/-! ## Words that a host chooses -/

theorem bit_cases {x : UInt64} (h : ¬ x > 1) : x = 0 ∨ x = 1 := by
  have le : x.toNat ≤ 1 := small (UInt64.not_lt.mp h) (by decide)
  have all : ∀ n : Fin 2, let w := UInt64.ofNat n
      w = 0 ∨ w = 1 := by decide
  simpa using all ⟨x.toNat, by omega⟩

theorem bit_of_le {x : UInt64} (h : ¬ x > 1) : ∃ b, bit b = x := by
  rcases bit_cases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- The words on which `propose` and `reconcile` reply 0. -/
def ProposeMalformed (held owner slot complete duty acc : UInt64) : Prop :=
  ownerOk held owner = false ∨ slotOk slot = false ∨ complete > 1 ∨ duty > 1 ∨ acc > 5

def ReconcileMalformed (held owner slot acc : UInt64) : Prop :=
  ownerOk held owner = false ∨ slotOk slot = false ∨ acc > 5

theorem propose_malformed (k : UInt64) {held owner slot complete duty acc : UInt64}
    (bad : ProposeMalformed held owner slot complete duty acc) :
    propose k held owner slot complete duty acc = (held, owner, slot, 0) := by
  unfold propose
  rw [ite_eq_left (by rcases bad with b | b | b | b | b <;> simp [b])]

theorem reconcile_malformed (k : UInt64) {held owner slot acc : UInt64}
    (bad : ReconcileMalformed held owner slot acc) :
    reconcile k held owner slot acc = (held, owner, slot, 0) := by
  unfold reconcile
  rw [ite_eq_left (by rcases bad with b | b | b <;> simp [b])]

/-- Well-formed proposal words encode an owner, a reachable slot, a tally, and a fold, and the
call computes the typed decision on them. -/
theorem propose_valid (k : UInt64) {held owner slot complete duty acc : UInt64}
    (good : ¬ ProposeMalformed held owner slot complete duty acc) :
    ∃ (o : Option UInt64) (s : Slot) (t : Tally) (a : Option Result), s.Reach ∧
      ownerWords o = (held, owner) ∧ s.word = slot ∧ bit t.complete = complete ∧
      bit t.duty = duty ∧ accWord a = acc ∧
      propose k held owner slot complete duty acc =
        if grantReply o s t (a.getD .unknown) = .granted then
          ((ownerWords (some k)).1, (ownerWords (some k)).2, (grantSlot s).word,
            Reply.granted.code)
        else ((ownerWords o).1, (ownerWords o).2, s.word,
          (grantReply o s t (a.getD .unknown)).code) := by
  simp only [ProposeMalformed, not_or, Bool.not_eq_false] at good
  obtain ⟨ho, hs, hc, hd, ha⟩ := good
  obtain ⟨o, eo⟩ := owner_of_ok ho
  obtain ⟨sl, r, es⟩ := slot_of_ok hs
  obtain ⟨c, ec⟩ := bit_of_le hc
  obtain ⟨d, ed⟩ := bit_of_le hd
  obtain ⟨a, ea⟩ := acc_of_le ha
  refine ⟨o, sl, ⟨c, d⟩, a, r, eo, es, ec, ed, ea, ?_⟩
  rw [show held = (ownerWords o).1 by rw [eo], show owner = (ownerWords o).2 by rw [eo], ← es,
    ← ec, ← ed, ← ea]
  exact propose_word k o r ⟨c, d⟩ a

theorem reconcile_valid (k : UInt64) {held owner slot acc : UInt64}
    (good : ¬ ReconcileMalformed held owner slot acc) :
    ∃ (o : Option UInt64) (s : Slot) (a : Option Result), s.Reach ∧
      ownerWords o = (held, owner) ∧ s.word = slot ∧ accWord a = acc ∧
      reconcile k held owner slot acc =
        if releaseReply o k s (a.getD .unknown) = .reconciled then
          ((ownerWords (releaseOwner o k)).1, (ownerWords (releaseOwner o k)).2,
            (releaseSlot s).word, Reply.reconciled.code)
        else ((ownerWords o).1, (ownerWords o).2, s.word,
          (releaseReply o k s (a.getD .unknown)).code) := by
  simp only [ReconcileMalformed, not_or, Bool.not_eq_false] at good
  obtain ⟨ho, hs, ha⟩ := good
  obtain ⟨o, eo⟩ := owner_of_ok ho
  obtain ⟨sl, r, es⟩ := slot_of_ok hs
  obtain ⟨a, ea⟩ := acc_of_le ha
  refine ⟨o, sl, a, r, eo, es, ea, ?_⟩
  rw [show held = (ownerWords o).1 by rw [eo], show owner = (ownerWords o).2 by rw [eo], ← es,
    ← ea]
  exact reconcile_word k o r a

theorem grantReply_granted {o : Option UInt64} {s : Slot} {t : Tally} {w : Result}
    (g : grantReply o s t w = .granted) :
    s.used = false ∧ t.complete = true ∧ w = .met ∧ o = none ∧ t.duty = false := by
  obtain ⟨c, d⟩ := t
  rcases o with _ | x <;> cases hu : s.used <;> cases c <;> cases d <;>
    by_cases hw : w = .met <;> simp_all [grantReply]

/-- A granted proposal, on any words, read a free owner, a fresh flag word, the complete word 1, a
duty word 0, and checks whose worst result is met. -/
theorem propose_granted {k held owner slot complete duty acc : UInt64}
    (g : (propose k held owner slot complete duty acc).2.2.2 = 2) :
    held = 0 ∧ owner = 0 ∧ slot = 0 ∧ complete = 1 ∧ duty = 0 ∧ worstOf acc = 1 := by
  by_cases bad : ProposeMalformed held owner slot complete duty acc
  · rw [propose_malformed k bad] at g
    simp at g
  obtain ⟨o, s, t, a, r, eo, es, ec, ed, ea, w⟩ := propose_valid k bad
  rw [w] at g
  split at g
  · rename_i gr
    obtain ⟨u, c, m, rfl, d⟩ := grantReply_granted gr
    obtain ⟨op, us⟩ := s
    simp only at u
    subst u
    cases op
    · simp only [ownerWords, Prod.mk.injEq] at eo
      obtain ⟨rfl, rfl⟩ := eo
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · rw [← es]; rfl
      · rw [← ec, c]; rfl
      · rw [← ed, d]; rfl
      · rw [← ea]
        rcases a with _ | a
        · simp at m
        · simp only [Option.getD_some] at m
          subst m
          rfl
    · exact absurd r (by simp [Slot.Reach])
  · rename_i ng
    exact absurd (code_inj (b := Reply.granted) g) ng

/-- A reconciliation, on any words, changes the stored owner words only when they name its own
visit: a stale or repeated release of one visit never frees a runway that another visit holds. -/
theorem reconcile_owner_words {k held owner slot acc : UInt64}
    (changed : ((reconcile k held owner slot acc).1, (reconcile k held owner slot acc).2.1) ≠
      (held, owner)) : held = 1 ∧ owner = k := by
  unfold reconcile at changed
  repeat' split at changed
  all_goals simp_all

/-- One tally call that leaves the duty word 0 read a complete word at most 1, a duty word 0, and
a valid flag word, with no open duty when the listed visit is of the runway. -/
theorem tally_clear {ra rs c d va vs s : UInt64} (z : (tally ra rs c d va vs s).2 = 0) :
    ¬ c > 1 ∧ d = 0 ∧ slotOk s = true ∧ (va = ra → vs = rs → s ≠ 3) := by
  unfold tally at z
  split at z
  · simp at z
  rename_i ok
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or,
    Bool.not_eq_false] at ok
  obtain ⟨⟨hc, hd⟩, hs⟩ := ok
  split at z
  · rename_i on
    simp only [Bool.and_eq_true, beq_iff_eq] at on
    split at z
    · simp at z
    · rename_i n
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at n
      refine ⟨hc, ?_, hs, fun _ _ => n.2⟩
      rcases bit_cases hd with rfl | rfl
      · rfl
      · exact absurd rfl n.1
  · rename_i off
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at off
    simp only at z
    exact ⟨hc, z, hs, fun a b => absurd b (off a)⟩

/-- A tally fold over any listed words from `start`: when it ends with the complete word 1 and the
duty word 0, the host's complete word was 1, and every listed flag word was valid and showed no
open duty for a visit of the runway. -/
theorem roster_clear (ra rs complete : UInt64) (listed : List (Pair × UInt64))
    (ends : listed.foldl (fun t v => tally ra rs t.1 t.2 v.1.1 v.1.2 v.2) (start complete) =
      (1, 0)) :
    complete = 1 ∧ ∀ v ∈ listed, slotOk v.2 = true ∧ (v.1 = (ra, rs) → v.2 ≠ 3) := by
  have keep : ∀ (l : List (Pair × UInt64)) (t : Pair),
      (l.foldl (fun t v => tally ra rs t.1 t.2 v.1.1 v.1.2 v.2) t).1 = t.1 := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons v l ih =>
      intro t
      simp only [List.foldl_cons]
      rw [ih]
      unfold tally
      split <;> (try split) <;> rfl
  have zero : ∀ (l : List (Pair × UInt64)) (t : Pair),
      (l.foldl (fun t v => tally ra rs t.1 t.2 v.1.1 v.1.2 v.2) t).2 = 0 →
      t.2 = 0 ∧ ∀ v ∈ l, slotOk v.2 = true ∧ (v.1 = (ra, rs) → v.2 ≠ 3) := by
    intro l
    induction l with
    | nil => exact fun t z => ⟨z, by simp⟩
    | cons v l ih =>
      intro t z
      simp only [List.foldl_cons] at z
      obtain ⟨z1, rest⟩ := ih _ z
      obtain ⟨-, d0, ok, on⟩ := tally_clear z1
      refine ⟨d0, fun w m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨ok, fun e => on (by rw [e]) (by rw [e])⟩
      · exact rest w m
  have c := keep listed (start complete)
  rw [ends] at c
  exact ⟨c.symm, (zero listed _ (by rw [ends])).2⟩

/-! ## The requirement fold on any codes -/

theorem gather_six {acc c : UInt64} (bad : acc > 5 ∨ codeOk c = false) : gather acc c = 6 := by
  unfold gather
  rw [ite_eq_left (by rcases bad with b | b <;> simp [b])]

/-- A check call gives the met word 1 exactly from the empty or met fold and the met code. -/
theorem gather_eq_one (acc c : UInt64) : gather acc c = 1 ↔ (acc = 0 ∨ acc = 1) ∧ c = 1 := by
  by_cases bad : acc > 5 ∨ codeOk c = false
  · rw [gather_six bad]
    constructor
    · intro e
      exact absurd e (by decide)
    · rintro ⟨a, rfl⟩
      rcases bad with b | b
      · rcases a with rfl | rfl <;> exact absurd b (by decide)
      · exact absurd b (by decide)
  · simp only [not_or, Bool.not_eq_false] at bad
    obtain ⟨a, rfl⟩ := acc_of_le bad.1
    obtain ⟨r, rfl⟩ := code_of_ok bad.2
    rw [gather_word]
    rcases a with _ | a <;> (try cases a) <;> cases r <;> decide

theorem gather_ne_zero (acc c : UInt64) : gather acc c ≠ 0 := by
  by_cases bad : acc > 5 ∨ codeOk c = false
  · rw [gather_six bad]
    decide
  · simp only [not_or, Bool.not_eq_false] at bad
    obtain ⟨a, rfl⟩ := acc_of_le bad.1
    obtain ⟨r, rfl⟩ := code_of_ok bad.2
    rw [gather_word]
    rcases a with _ | a <;> (try cases a) <;> cases r <;> decide

theorem fold_ne_zero (codes : List UInt64) {acc : UInt64} (nz : acc ≠ 0) :
    codes.foldl gather acc ≠ 0 := by
  induction codes generalizing acc with
  | nil => exact nz
  | cons c cs ih => exact ih (gather_ne_zero acc c)

theorem fold_eq_one (codes : List UInt64) (acc : UInt64) (some : codes ≠ []) :
    codes.foldl gather acc = 1 ↔ (acc = 0 ∨ acc = 1) ∧ ∀ c ∈ codes, c = 1 := by
  induction codes generalizing acc with
  | nil => exact absurd rfl some
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases empty : cs = []
    · subst empty
      simp [gather_eq_one]
    · rw [ih (gather acc c) empty, gather_eq_one]
      have := gather_ne_zero acc c
      constructor
      · rintro ⟨(z | o), all⟩
        · exact absurd z this
        · exact ⟨o.1, o.2, all⟩
      · rintro ⟨a, rfl, all⟩
        exact ⟨.inr ⟨a, rfl⟩, all⟩

/-- On any codes, the fold from 0 ends with the met result exactly when at least one code was
given and every code was the met code 1. -/
theorem fold_met (codes : List UInt64) :
    worstOf (codes.foldl gather 0) = 1 ↔ codes ≠ [] ∧ ∀ c ∈ codes, c = 1 := by
  cases codes with
  | nil => simp [worstOf]
  | cons c cs =>
    have nz : (c :: cs).foldl gather 0 ≠ 0 := by
      simp only [List.foldl_cons]
      exact fold_ne_zero cs (gather_ne_zero 0 c)
    unfold worstOf
    rw [ite_eq_right (by simpa using nz), fold_eq_one (c :: cs) 0 (by simp)]
    simp

end Demos.ATC.Ledger.Words
