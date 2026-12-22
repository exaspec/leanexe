module

public import Demos.ATC.ShiftTower

@[expose] public section

namespace Demos.ATC.Shift

open Ledger Ledger.Words
open Issued (Binding)
open Composite (Seen)

variable {α : Type}

abbrev Ordinary := { c : Tower.Command // Reserve.ordinary c = true }

structure Assignment (α : Type) where
  binding : UInt64 → Binding
  key : ∀ k, (binding k).key = k
  other : Entry α → Option Ordinary

def Assignment.read (a : Assignment α) : Entry α → Option Reserve.Input
  | .record ⟨.propose k .., pass⟩ => some (.attempt (a.binding k) pass)
  | .record ⟨.reconcile k _, pass⟩ => some (.release (a.binding k) pass)
  | e => (a.other e).map fun c => .command c.1 c.2

def Assignment.Controls (a : Assignment α) (p : Policy α) : Prop :=
  (∀ k, (p.bind k).runway = ((a.binding k).airport, (a.binding k).strip)) ∧
  ∀ op k, positionRule a.read (a.binding k) op ∈ p.rules op k

def Assignment.book (a : Assignment α) (s : State α) :=
  Reserve.record (s.seen.filterMap a.read)

theorem visit_eq (a : Assignment α) (i j : UInt64) :
    (a.binding i).visit = (a.binding j).visit ↔ i = j := by
  refine ⟨fun eq => ?_, by rintro rfl; rfl⟩
  have same := congrArg Issued.Visit.key eq
  simpa [Issued.Binding.visit, a.key] using same

theorem ordinary_keeps (h : List Reserve.Input) (other : Option Ordinary)
    (v : Issued.Visit UInt64) :
    Tower.ActiveGrant (Reserve.record (h ++
      ((other.map fun c => Reserve.Input.command c.1 c.2).toList))) v ↔
      Tower.ActiveGrant (Reserve.record h) v := by
  cases other with
  | none => simp
  | some c =>
    obtain ⟨g, r, -⟩ := Reserve.ordinary_event c.2
    simp [Reserve.record_step, Reserve.Input.expected, Tower.activeGrant_concat, g, r]

theorem grant_keeps (h : List Reserve.Input) (a : Assignment α) (i j : UInt64) (pass : Bool)
    (good : pass = true → Tower.Grant (Reserve.record h) (a.binding i).visit) :
    Tower.ActiveGrant (Reserve.record (h ++ [.attempt (a.binding i) pass])) (a.binding j).visit ↔
      (pass = true ∧ i = j) ∨ Tower.ActiveGrant (Reserve.record h) (a.binding j).visit := by
  rw [Reserve.record_step]
  cases pass
  · simp [Reserve.Input.expected, Tower.Command.event, Tower.activeGrant_concat]
  · rw [show Reserve.Input.expected (Reserve.record h) (.attempt (a.binding i) true) =
        [.request (a.binding i), .grant (a.binding i)] by
          simp [Reserve.Input.expected, good rfl]]
    rw [show List.map Tower.Command.event [.request (a.binding i), .grant (a.binding i)] =
      [.request (a.binding i).visit] ++ [.grant (a.binding i).visit] from rfl, ← List.append_assoc]
    rw [Tower.activeGrant_concat, Tower.activeGrant_concat]
    simp [visit_eq]

theorem release_keeps (h : List Reserve.Input) (a : Assignment α) (i j : UInt64) (pass : Bool)
    (good : pass = true → Tower.Recovered (Reserve.record h) ∧
      ¬ Tower.Obligated (Reserve.record h) (a.binding i).visit) :
    Tower.ActiveGrant (Reserve.record (h ++ [.release (a.binding i) pass])) (a.binding j).visit ↔
      Tower.ActiveGrant (Reserve.record h) (a.binding j).visit ∧ ¬ (pass = true ∧ i = j) := by
  rw [Reserve.record_step]
  cases pass
  · simp [Reserve.Input.expected]
  · obtain ⟨r, d⟩ := good rfl
    simp [Reserve.Input.expected, r, d, Tower.Command.event, Tower.activeGrant_concat, visit_eq]

def Assignment.Checked (a : Assignment α) (s : State α) : Entry α → Prop
  | .record ⟨.propose k .., yes⟩ => yes = true → Tower.Grant (a.book s) (a.binding k).visit
  | .record ⟨.reconcile k _, yes⟩ =>
      yes = true → Tower.Recovered (a.book s) ∧ ¬ Tower.Obligated (a.book s) (a.binding k).visit
  | _ => True

theorem checked_entry (a : Assignment α) (p : Policy α) (ctrl : a.Controls p)
    (es : List (Event α)) (x : Event α) :
    let s := run p es
    ∃ e, (step p s x).1.seen = s.seen ++ [e] ∧ a.Checked s e := by
  intro s
  cases x with
  | evidence _ | observe _ _ | notice _ _ => exact ⟨_, rfl, trivial⟩
  | propose k ext complete inv =>
    refine ⟨_, rfl, ?_⟩
    intro yes
    have code : (step p s (.propose k ext complete inv)).2 = 2 := by
      have ok : Composite.accepted (step p s (.propose k ext complete inv)).2 = true := yes
      dsimp only [s, step, applyRequest, Request.input] at ok ⊢
      rw [(consistent p es).2] at ok ⊢
      exact (Sources.accepted_propose _ _ _ _ _ _).mp ok
    have incl := ctrl.2 .grant k
    have bound := joint_grant p a.read (a.binding k)
    rw [a.key] at bound
    exact (bound incl es ext complete inv code).1
  | reconcile k inv =>
    refine ⟨_, rfl, ?_⟩
    intro yes
    have code := (release_accepted p es k inv).mp yes
    have bound := joint_release p a.read (a.binding k)
    rw [a.key] at bound
    have ok := bound (ctrl.2 .release k) es inv code
    exact ⟨ok.1, ok.2.1⟩

theorem checked_keeps (a : Assignment α) (i : UInt64) (s s' : State α) (e : Entry α)
    (next : s'.seen = s.seen ++ [e]) (ok : a.Checked s e)
    (prev : Tower.ActiveGrant (a.book s) (a.binding i).visit ↔ Holds (records s) i) :
    Tower.ActiveGrant (a.book s') (a.binding i).visit ↔ Holds (records s') i := by
  unfold Assignment.book records at prev ⊢
  rw [next, List.filterMap_append, List.filterMap_append]
  cases e with
  | evidence x =>
    simp only [List.filterMap_cons, List.filterMap_nil, Seen.record?, List.append_nil]
    exact (ordinary_keeps _ (a.other (.evidence x)) _).trans prev
  | record y =>
    rcases y with ⟨input, pass⟩
    simp only [List.filterMap_cons, List.filterMap_nil, Seen.record?, holds_snoc]
    cases input with
    | propose k roster complete cs =>
      have g := grant_keeps (s.seen.filterMap a.read) a k i pass ok
      simp only [Assignment.read, granted_propose, released_propose, not_false_eq_true, and_true]
      exact g.trans (or_congr_right prev)
    | reconcile k cs =>
      have r := release_keeps (s.seen.filterMap a.read) a k i pass ok
      simp only [Assignment.read, granted_reconcile, false_or, released_reconcile]
      exact r.trans (and_congr_left' prev)
    | _ =>
      simp only [granted_observe, granted_notice, released_observe, released_notice,
        false_or, not_false_eq_true, and_true]
      exact (ordinary_keeps _ (a.other (.record ⟨_, pass⟩)) _).trans prev

theorem same_owner (a : Assignment α) (p : Policy α) (ctrl : a.Controls p)
    (es : List (Event α)) (i : UInt64) :
    Tower.ActiveGrant (a.book (run p es)) (a.binding i).visit ↔ Holds (records (run p es)) i := by
  induction es using Ledger.concat_induction with
  | nil =>
    change Tower.ActiveGrant [] _ ↔ Holds ([] : List (Record Pair UInt64)) i
    simp [Tower.ActiveGrant, Holds, Live]
  | concat es x ih =>
    obtain ⟨e, add, ok⟩ := checked_entry a p ctrl es x
    rw [run_snoc]
    exact checked_keeps a i _ _ e add ok ih

/-- After each prefix the tower's grant word and the shared ledger's owner
words identify the same visit on the same physical runway. -/
theorem owner_words (a : Assignment α) (p : Policy α) (ctrl : a.Controls p)
    (es : List (Event α)) (k : UInt64) :
    let s := run p es
    let b := a.binding k
    ((Reserve.console (s.seen.filterMap a.read)).1.slots b).granted = 1 ↔
      s.tables.owner (b.airport, b.strip) = (1, k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, gr⟩ :=
    Tower.slot_means (Reserve.represents ((run p es).seen.filterMap a.read)) (a.binding k)
  have words (x : Option UInt64) : ownerWords x = (1, k) ↔ x = some k := by
    cases x <;> simp [ownerWords]
  have agree := same_owner a p ctrl es k
  unfold Assignment.book at agree
  dsimp only
  rw [gr, agree, (consistent p es).1, (consistent p es).2, (storage_run _ _).owner,
    words, (run_represents _ _).owner, ctrl.1, and_iff_right rfl]

end Demos.ATC.Shift
