module

public import Demos.ATC.VehicleStop
public import Demos.ATC.ConvoyProof

@[expose] public section

/-! The post-stop restriction on records, on evidence, and on the history of all participants.

* On a record: one more item changes the bar and the violation as `barred_snoc` and
  `violation_snoc` state.  Only a fresh instruction for the visit's runway or a crossing
  instruction for it lifts a bar (`lifts_only`, `fresh_lifts`), a crossing instruction only when
  it is not premature (`cross_lifts`), and a violation persists (`violation_append`).  An entry
  fails the combined criterion exactly when it is a conflict of the convoy model or a violation of
  the restriction (`conflict_iff`), for every record, whatever access basis it holds; a stop
  followed by no lifting item makes the next entry both a violation and a combined conflict
  (`entry_after_stop`).  Fresh instructions change no fact of the convoy record (`convoy_fresh`).
* On evidence: the records that evidence may stand for compose by `completions_append`, every
  evidence has exactly one outcome (`judged_exists`, `judged_unique`), complete evidence decides
  each criterion (`judged_known`), and on it the combined criterion is the convoy model's
  authorization with the rule met (`permitted_iff_met`).  An unresolved lifting item after a bar
  leaves the rule unknown (`unclear_lift`), an entry while the rule fails makes the violation fail
  (`entry_records`), and a failed or unknown violation finding never becomes met
  (`breach_persists`).
* On the history: an event that names another visit key, another participant and no visit key, or,
  as an instruction, another runway gives no evidence and changes no finding (`evidence_other`,
  `findings_other`).  When every event concerns the visit or cannot, the evidence is the record of
  the events that concern it, and the combined criterion is the convoy model's authorization of
  that record with `Requirement` met (`permitted_history`).  The last two results on evidence hold
  of `Requirement` and `Breach` (`entry_history`, `breach_history`). -/

namespace Demos.ATC.VehicleStop

open Demos.ATC.Convoy (Fact Binding)

variable {κ : Type}

/-! ## Records with one more item -/

section Records

variable {r0 : Runway} {p : Bool} {fs : List Item} {x : Item}

theorem barred_snoc :
    Barred r0 p (fs ++ [x]) ↔ x = .fact .stopCall ∨ (Barred r0 p fs ∧ ¬Lifts r0 p fs x) := by
  constructor
  · rintro ⟨u, w, eq, none⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inl rfl
    · have eq' : fs ++ [x] = (u ++ .fact .stopCall :: w') ++ [y] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      refine .inr ⟨⟨u, w', rfl, fun v z t e => none v z (t ++ [x]) (by simp [e])⟩, ?_⟩
      exact none w' x [] (by simp)
  · rintro (rfl | ⟨⟨u, w, rfl, none⟩, nl⟩)
    · exact ⟨fs, [], rfl, fun v z t e => by simp at e⟩
    · refine ⟨u, w ++ [x], by simp, fun v z t e => ?_⟩
      rcases List.eq_nil_or_concat t with rfl | ⟨t', y, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp e.symm
        simpa using nl
      · have e' : w ++ [x] = (v ++ z :: t') ++ [y] := by simpa using e
        obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp e'
        exact none v z t' rfl

theorem violation_snoc :
    Violation r0 p (fs ++ [x]) ↔ Violation r0 p fs ∨ (x = .fact .entered ∧ Barred r0 p fs) := by
  constructor
  · rintro ⟨u, w, eq, b⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨rfl, b⟩
    · have eq' : fs ++ [x] = (u ++ .fact .entered :: w') ++ [y] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact .inl ⟨u, w', rfl, b⟩
  · rintro (⟨u, w, rfl, b⟩ | ⟨rfl, b⟩)
    · exact ⟨u, w ++ [x], by simp, b⟩
    · exact ⟨fs, [], rfl, b⟩

theorem conflict_snoc :
    Conflict r0 p (fs ++ [x]) ↔ Conflict r0 p fs ∨ (x = .fact .entered ∧ ¬Permitted r0 p fs) := by
  constructor
  · rintro ⟨u, w, eq, b⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr ⟨rfl, b⟩
    · have eq' : fs ++ [x] = (u ++ .fact .entered :: w') ++ [y] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact .inl ⟨u, w', rfl, b⟩
  · rintro (⟨u, w, rfl, b⟩ | ⟨rfl, b⟩)
    · exact ⟨u, w ++ [x], by simp, b⟩
    · exact ⟨fs, [], rfl, b⟩

theorem not_barred_nil : ¬Barred r0 p [] := by
  rintro ⟨u, w, eq, _⟩
  simp at eq

theorem not_violation_nil : ¬Violation r0 p [] := by
  rintro ⟨u, w, eq, _⟩
  simp at eq

theorem not_conflict_nil : ¬Conflict r0 p [] := by
  rintro ⟨u, w, eq, _⟩
  simp at eq

theorem convoy_snoc (fs : List Item) (x : Item) :
    convoy (fs ++ [x]) = convoy fs ++ (match x with | .fact f => [f] | .fresh _ => []) := by
  cases x <;> simp [convoy]

end Records

/-! ## The restriction on a record -/

section Restriction

variable {r0 : Runway} {p : Bool} {fs : List Item}

/-- A stop transmission bars the next entry. -/
theorem barred_stop (fs : List Item) : Barred r0 p (fs ++ [.fact .stopCall]) :=
  barred_snoc.mpr (.inl rfl)

/-- A fresh instruction for the visit's runway lifts a bar. -/
theorem fresh_lifts (fs : List Item) : ¬Barred r0 p (fs ++ [.fresh r0]) := by
  rw [barred_snoc]
  rintro (e | ⟨_, nl⟩)
  · cases e
  · exact nl (.inl rfl)

/-- A crossing instruction for the visit's runway lifts a bar unless it is premature, and a
premature one leaves the bar in force. -/
theorem cross_lifts (fs : List Item) :
    (Barred r0 p (fs ++ [.fact (.cross r0)]) ↔
      Barred r0 p fs ∧ p = true ∧ .fact .prior ∉ fs) := by
  rw [barred_snoc]
  simp only [Lifts, reduceCtorEq, false_or, true_and, not_or, Bool.not_eq_false]
  constructor
  · rintro (e | ⟨b, nl⟩)
    · cases e
    · exact ⟨b, nl⟩
  · exact fun h => .inr h

/-- Only a fresh instruction for the visit's runway and a crossing instruction for it lift a bar:
every other item, including a readback, an emergency call, work, coverage, an agreement, a
reopening, a report, a verified stop, and an instruction for another runway, leaves it in
force. -/
theorem lifts_only (fs : List Item) (x : Item) (hf : x ≠ .fresh r0)
    (hc : x ≠ .fact (.cross r0)) (b : Barred r0 p fs) : Barred r0 p (fs ++ [x]) := by
  refine barred_snoc.mpr (.inr ⟨b, ?_⟩)
  rintro (e | ⟨e, _⟩)
  · exact hf e
  · exact hc e

/-- A violation stays in the record whatever follows it. -/
theorem violation_append (h : Violation r0 p fs) (t : List Item) : Violation r0 p (fs ++ t) := by
  obtain ⟨u, w, rfl, b⟩ := h
  exact ⟨u, w ++ t, by simp, b⟩

/-- A combined conflict stays in the record whatever follows it. -/
theorem conflict_append (h : Conflict r0 p fs) (t : List Item) : Conflict r0 p (fs ++ t) := by
  obtain ⟨u, w, rfl, b⟩ := h
  exact ⟨u, w ++ t, by simp, b⟩

/-- Fresh instructions are not facts of the convoy record, so they change none of the convoy
model's criteria. -/
theorem convoy_fresh (u w : List Item) (r : Runway) :
    convoy (u ++ .fresh r :: w) = convoy (u ++ w) := by
  simp [convoy]

/-- An entry fails the combined criterion exactly when it is a conflict of the convoy model or a
violation of the restriction, on every record. -/
theorem conflict_iff (fs : List Item) :
    Conflict r0 p fs ↔ Convoy.Conflict r0 p (convoy fs) ∨ Violation r0 p fs := by
  induction fs using Issued.concat_induction with
  | nil =>
    simp only [convoy, List.filterMap_nil]
    exact ⟨fun h => absurd h not_conflict_nil,
      fun h => h.elim (fun c => absurd c Convoy.not_occurs_nil)
        (fun v => absurd v not_violation_nil)⟩
  | concat fs x ih =>
    rw [conflict_snoc, violation_snoc, convoy_snoc, ih]
    cases x with
    | fresh r =>
      simp only [List.append_nil, reduceCtorEq, false_and, or_false]
    | fact f =>
      rw [Convoy.conflict_snoc]
      simp only [Permitted, Item.fact.injEq, not_and, Decidable.not_not]
      by_cases e : f = .entered
      · subst e
        by_cases a : Convoy.Authorized r0 p (convoy fs) <;> by_cases b : Barred r0 p fs <;>
          simp [a, b]
      · simp [e]

/-- After a stop transmission and items of which none lifts the bar, whatever access basis they
give, including work, coverage, and a closure with its agreement, the next entry is a violation and
a combined conflict. -/
theorem entry_after_stop (u w : List Item)
    (none : ∀ v x t, w = v ++ x :: t → ¬Lifts r0 p (u ++ .fact .stopCall :: v) x) :
    Violation r0 p (u ++ .fact .stopCall :: w ++ [.fact .entered]) ∧
      Conflict r0 p (u ++ .fact .stopCall :: w ++ [.fact .entered]) := by
  have b : Barred r0 p (u ++ .fact .stopCall :: w) := ⟨u, w, rfl, none⟩
  exact ⟨violation_snoc.mpr (.inr ⟨rfl, b⟩),
    conflict_snoc.mpr (.inr ⟨rfl, fun h => h.2 b⟩)⟩

end Restriction

/-! ## Evidence -/

section Evidence

theorem completions_append (es es' : List Evidence) :
    completions (es ++ es') =
      (completions es).flatMap fun fs => (completions es').map (fs ++ ·) := by
  induction es with
  | nil => simp [completions]
  | cons e es ih =>
    cases e with
    | known i =>
      simp only [List.cons_append, completions, ih, List.map_flatMap, List.flatMap_map,
        List.map_map]
      rfl
    | unclear i =>
      simp only [List.cons_append, completions, ih, List.map_flatMap, List.flatMap_append,
        List.flatMap_map, List.map_map]
      rfl

theorem mem_completions_append {es es' : List Evidence} {fs : List Item} :
    fs ∈ completions (es ++ es') ↔
      ∃ gs ∈ completions es, ∃ hs ∈ completions es', fs = gs ++ hs := by
  rw [completions_append]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨gs, mg, hs, mh, rfl⟩
    exact ⟨gs, mg, hs, mh, rfl⟩
  · rintro ⟨gs, mg, hs, mh, rfl⟩
    exact ⟨gs, mg, hs, mh, rfl⟩

theorem completions_known (fs : List Item) : completions (fs.map .known) = [fs] := by
  induction fs with
  | nil => rfl
  | cons i fs ih => simp [completions, ih]

/-- The record of the known items is one that the evidence stands for. -/
theorem completions_nonempty (es : List Evidence) : ∃ fs, fs ∈ completions es := by
  induction es with
  | nil => exact ⟨[], by simp [completions]⟩
  | cons e es ih =>
    obtain ⟨fs, m⟩ := ih
    cases e with
    | known i => exact ⟨i :: fs, by simp [completions, m]⟩
    | unclear i => exact ⟨fs, by simp [completions, m]⟩

variable {P : List Item → Prop} {es : List Evidence}

theorem judged_exists (P : List Item → Prop) (es : List Evidence) : ∃ v, Judged P es v := by
  by_cases a : ∃ fs ∈ completions es, P fs
  · by_cases n : ∃ fs ∈ completions es, ¬P fs
    · exact ⟨.unknown, a, n⟩
    · exact ⟨.failed, fun fs m => Classical.byContradiction fun h => n ⟨fs, m, h⟩⟩
  · exact ⟨.met, fun fs m h => a ⟨fs, m, h⟩⟩

theorem judged_unique {v w : Outcome} (hv : Judged P es v) (hw : Judged P es w) : v = w := by
  obtain ⟨fs, m⟩ := completions_nonempty es
  cases v <;> cases w <;> simp only [Judged] at hv hw ⊢
  · exact absurd (hw fs m) (hv fs m)
  · obtain ⟨⟨gs, mg, pg⟩, _⟩ := hw
    exact absurd pg (hv gs mg)
  · exact absurd (hv fs m) (hw fs m)
  · obtain ⟨_, ⟨gs, mg, pg⟩⟩ := hw
    exact absurd (hv gs mg) pg
  · obtain ⟨⟨gs, mg, pg⟩, _⟩ := hv
    exact absurd pg (hw gs mg)
  · obtain ⟨_, ⟨gs, mg, pg⟩⟩ := hv
    exact absurd (hw gs mg) pg

theorem judged_judged [DecidablePred P] (es : List Evidence) : Judged P es (judged P es) := by
  unfold judged
  split
  · assumption
  · split
    · assumption
    · obtain ⟨v, hv⟩ := judged_exists P es
      cases v
      · contradiction
      · contradiction
      · exact hv

theorem judged_iff [DecidablePred P] (es : List Evidence) (v : Outcome) :
    Judged P es v ↔ judged P es = v :=
  ⟨fun h => judged_unique (judged_judged es) h, fun h => h ▸ judged_judged es⟩

/-- Complete evidence decides the criterion: failed when the record satisfies it and met
otherwise. -/
theorem judged_known (P : List Item → Prop) (fs : List Item) :
    (Judged P (fs.map .known) .failed ↔ P fs) ∧ (Judged P (fs.map .known) .met ↔ ¬P fs) ∧
      ¬Judged P (fs.map .known) .unknown := by
  simp [Judged, completions_known]

/-- On complete evidence, an entry satisfies the combined criterion exactly when the convoy model
authorizes it and the post-stop rule for an entry is met. -/
theorem permitted_iff_met (r0 : Runway) (p : Bool) (fs : List Item) :
    Permitted r0 p fs ↔
      Convoy.Authorized r0 p (convoy fs) ∧ Judged (Barred r0 p) (fs.map .known) .met := by
  rw [(judged_known _ fs).2.1]
  rfl

/-- A failed violation finding stays failed, and one that is not met never becomes met, whatever
evidence follows: a later instruction removes no violation. -/
theorem breach_persists {r0 : Runway} {p : Bool} (es es' : List Evidence) :
    (Judged (Violation r0 p) es .failed → Judged (Violation r0 p) (es ++ es') .failed) ∧
      (¬Judged (Violation r0 p) es .met → ¬Judged (Violation r0 p) (es ++ es') .met) := by
  refine ⟨fun h fs m => ?_, fun h n => h fun gs mg vg => ?_⟩
  · obtain ⟨gs, mg, hs, -, rfl⟩ := mem_completions_append.mp m
    exact violation_append (h gs mg) hs
  · obtain ⟨hs, mh⟩ := completions_nonempty es'
    exact n (gs ++ hs) (mem_completions_append.mpr ⟨gs, mg, hs, mh, rfl⟩) (violation_append vg hs)

/-- An observed entry of the visit while the rule for an entry fails makes the violation finding
fail, and while the rule is not met the violation finding is not met. -/
theorem entry_records {r0 : Runway} {p : Bool} (es : List Evidence) :
    (Judged (Barred r0 p) es .failed →
        Judged (Violation r0 p) (es ++ [.known (.fact .entered)]) .failed) ∧
      (¬Judged (Barred r0 p) es .met →
        ¬Judged (Violation r0 p) (es ++ [.known (.fact .entered)]) .met) := by
  refine ⟨fun h fs m => ?_, fun h n => h fun gs mg bg => ?_⟩
  · obtain ⟨gs, mg, hs, mh, rfl⟩ := mem_completions_append.mp m
    simp only [completions, List.map_cons, List.map_nil, List.mem_singleton] at mh
    subst mh
    exact violation_snoc.mpr (.inr ⟨rfl, h gs mg⟩)
  · exact n (gs ++ [.fact .entered])
      (mem_completions_append.mpr ⟨gs, mg, [.fact .entered], by simp [completions], rfl⟩)
      (violation_snoc.mpr (.inr ⟨rfl, bg⟩))

/-- A known stop with no later lifting item fails the rule for an entry on complete evidence, and
an unresolved event that may lift it leaves the rule unknown. -/
theorem unclear_lift {r0 : Runway} {p : Bool} {fs : List Item} {i : Item}
    (b : Barred r0 p fs) (l : Lifts r0 p fs i) :
    Judged (Barred r0 p) (fs.map .known) .failed ∧
      Judged (Barred r0 p) (fs.map .known ++ [.unclear i]) .unknown := by
  refine ⟨(judged_known _ fs).1.mpr b, ?_, ?_⟩
  · exact ⟨fs, mem_completions_append.mpr ⟨fs, by simp [completions_known], [], by
      simp [completions], by simp⟩, b⟩
  · refine ⟨fs ++ [i], mem_completions_append.mpr ⟨fs, by simp [completions_known], [i], by
      simp [completions], rfl⟩, ?_⟩
    rw [barred_snoc]
    rintro (rfl | ⟨_, nl⟩)
    · rcases l with e | ⟨e, _⟩ <;> cases e
    · exact nl l

end Evidence

/-! ## The history of all participants -/

section History

variable [DecidableEq κ] {b : Binding κ} {e : Event κ}

/-- An event that names another visit key, another participant and no visit key, or, as an
instruction, another runway gives no evidence. -/
theorem evidence_other (h : ¬MayConcern b e) : e.evidence b = none := by
  have : ¬Concerns b e := fun c => h ⟨.inr (.inl c.1), .inr c.2.1, fun r m => by
    rw [c.2.2 r m]
    exact ⟨.inr rfl, .inr rfl⟩⟩
  simp [Event.evidence, this, h]

theorem evidence_append (b : Binding κ) (h t : List (Event κ)) :
    evidence b (h ++ t) = evidence b h ++ evidence b t := by
  simp [evidence, List.filterMap_append]

/-- Events that cannot concern the visit change neither finding, wherever they come. -/
theorem findings_other (b : Binding κ) (u x w : List (Event κ)) (other : ∀ e ∈ x, ¬MayConcern b e)
    (v : Outcome) :
    (Requirement b (u ++ x ++ w) v ↔ Requirement b (u ++ w) v) ∧
      (Breach b (u ++ x ++ w) v ↔ Breach b (u ++ w) v) := by
  have : evidence b x = [] :=
    List.filterMap_eq_nil_iff.mpr fun e m => evidence_other (other e m)
  simp [Requirement, Breach, evidence_append, this]

/-- On a history, a failed `Breach` stays failed and one that is not met never becomes met. -/
theorem breach_history (b : Binding κ) (h t : List (Event κ)) :
    (Breach b h .failed → Breach b (h ++ t) .failed) ∧
      (¬Breach b h .met → ¬Breach b (h ++ t) .met) := by
  simp only [Breach, evidence_append]
  exact breach_persists _ _

/-- An observed entry that concerns the visit, after a history whose `Requirement` fails, makes
`Breach` fail, and after one whose `Requirement` is not met, `Breach` is not met. -/
theorem entry_history (b : Binding κ) (h : List (Event κ)) {e : Event κ} (c : Concerns b e)
    (en : e.item = .fact .entered) :
    (Requirement b h .failed → Breach b (h ++ [e]) .failed) ∧
      (¬Requirement b h .met → ¬Breach b (h ++ [e]) .met) := by
  have ev : evidence b (h ++ [e]) = evidence b h ++ [.known (.fact .entered)] := by
    simp [evidence, List.filterMap_append, Event.evidence, c, en]
  simp only [Requirement, Breach, ev]
  exact entry_records _

/-- The record of the visit in a history: the items of the events that concern it. -/
def record (b : Binding κ) (h : List (Event κ)) : List Item :=
  h.filterMap fun e => if Concerns b e then some e.item else none

/-- When every event of the history concerns the visit or cannot concern it, the evidence is the
record of the visit as known items, and an entry after the history satisfies the combined
criterion exactly when the convoy model authorizes it on that record and `Requirement` is met. -/
theorem permitted_history (b : Binding κ) (h : List (Event κ))
    (resolved : ∀ e ∈ h, Concerns b e ∨ ¬MayConcern b e) :
    evidence b h = (record b h).map .known ∧
      (Permitted b.runway b.predecessor (record b h) ↔
        Convoy.Authorized b.runway b.predecessor (convoy (record b h)) ∧
          Requirement b h .met) := by
  have ev : evidence b h = (record b h).map .known := by
    induction h with
    | nil => rfl
    | cons e h ih =>
      have r := resolved e (.head _)
      have rest := ih fun x m => resolved x (.tail _ m)
      rcases r with c | n
      · simp [evidence, record, Event.evidence, c] at rest ⊢
        exact rest
      · have nc : ¬Concerns b e := fun c => n ⟨.inr (.inl c.1), .inr c.2.1, fun r m => by
          rw [c.2.2 r m]
          exact ⟨.inr rfl, .inr rfl⟩⟩
        simp [evidence, record, Event.evidence, nc, n] at rest ⊢
        exact rest
  refine ⟨ev, ?_⟩
  rw [Requirement, ev]
  exact permitted_iff_met _ _ _

end History

end Demos.ATC.VehicleStop
