module

public import Demos.ATC.TerminalProof

@[expose] public section

/-! The meaning of the findings and verdicts of `Demos/ATC/TerminalSpec.lean` in the direct
readings of the specification: necessity and sufficiency of each reported result, the joint
visual condition, and the exchange reducer against chronological histories. -/

namespace Demos.ATC.Terminal

/-! Evidence. -/

theorem ofBool_yes (b : Bool) : Ev.ofBool b = .yes ↔ b = true := by cases b <;> decide
theorem ofBool_no (b : Bool) : Ev.ofBool b = .no ↔ b = false := by cases b <;> decide
theorem and_yes (a b : Ev) : a.and b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide
theorem and_no (a b : Ev) : a.and b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> decide
theorem or_yes (a b : Ev) : a.or b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide
theorem or_no (a b : Ev) : a.or b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> decide
theorem not_yes (a : Ev) : a.not = .yes ↔ a = .no := by cases a <;> decide
theorem not_no (a : Ev) : a.not = .no ↔ a = .yes := by cases a <;> decide
theorem not_missing (a : Ev) : a.not = .missing ↔ a = .missing := by cases a <;> decide
theorem need_met (e : Ev) : e.need = .met ↔ e = .yes := by cases e <;> decide
theorem need_failed (e : Ev) : e.need = .failed ↔ e = .no := by cases e <;> decide
theorem need_na (e : Ev) : e.need = .na ↔ False := by cases e <;> decide
theorem need_outside (e : Ev) : e.need = .outside ↔ False := by cases e <;> decide
theorem gate_met (a : Ev) (f : Finding) : a.gate f = .met ↔ a = .yes ∧ f = .met := by
  cases a <;> simp [Ev.gate]
theorem gate_failed (a : Ev) (f : Finding) : a.gate f = .failed ↔ a = .yes ∧ f = .failed := by
  cases a <;> simp [Ev.gate]
theorem gate_eq_outside (a : Ev) (f : Finding) :
    a.gate f = .outside ↔ a = .yes ∧ f = .outside := by
  cases a <;> simp [Ev.gate]
theorem gate_na (a : Ev) (f : Finding) : a.gate f = .na ↔ a = .yes ∧ f = .na ∨ a = .no := by
  cases a <;> simp [Ev.gate]
theorem forall_cons {P : Finding → Prop} {a : Finding} {fs : List Finding} :
    (∀ f ∈ a :: fs, P f) ↔ P a ∧ ∀ f ∈ fs, P f := List.forall_mem_cons
theorem forall_nil {P : Finding → Prop} : (∀ f ∈ ([] : List Finding), P f) ↔ True := by simp
theorem exists_cons {P : Finding → Prop} {a : Finding} {fs : List Finding} :
    (∃ f ∈ a :: fs, P f) ↔ P a ∨ ∃ f ∈ fs, P f := by simp
theorem exists_nil {P : Finding → Prop} : (∃ f ∈ ([] : List Finding), P f) ↔ False := by simp
theorem busy_yes (a : Airspace) : a.busy = .yes ↔ a = .classB ∨ a = .classC ∨ a = .trsa := by
  cases a <;> decide
theorem busy_no (a : Airspace) : a.busy = .no ↔ a = .other := by cases a <;> decide

/-! Verdicts. -/

theorem join_failed (a b : Finding) : a.join b = .failed ↔ a = .failed ∨ b = .failed := by
  cases a <;> cases b <;> decide

theorem verdict_failed (fs : List Finding) : verdictOf fs = .failed ↔ ∃ f ∈ fs, f = .failed := by
  induction fs with
  | nil => simp [verdictOf]
  | cons a fs ih =>
    simp only [verdictOf, List.foldr_cons] at ih ⊢
    rw [join_failed, ih, exists_cons]

theorem join_met (a b : Finding) :
    a.join b = .met ↔ (a = .met ∨ a = .na) ∧ (b = .met ∨ b = .na) ∧ (a = .met ∨ b = .met) := by
  cases a <;> cases b <;> decide

theorem join_na' (a b : Finding) : a.join b = .na ↔ a = .na ∧ b = .na := by
  cases a <;> cases b <;> decide

theorem verdict_na (fs : List Finding) : verdictOf fs = .na ↔ ∀ f ∈ fs, f = .na := by
  induction fs with
  | nil => simp [verdictOf]
  | cons a fs ih =>
    simp only [verdictOf, List.foldr_cons] at ih ⊢
    rw [join_na', ih, List.forall_mem_cons]

/-- The verdict of findings whose first cannot be not applicable is met exactly when the first is
met and every other is met or not applicable. -/
theorem verdict_met_cons (f : Finding) (fs : List Finding) (hf : f ≠ .na) :
    verdictOf (f :: fs) = .met ↔ f = .met ∧ ∀ g ∈ fs, g = .met ∨ g = .na := by
  have h : verdictOf fs = .met ∨ verdictOf fs = .na ↔ ∀ g ∈ fs, g = .met ∨ g = .na := by
    induction fs with
    | nil => simp [verdictOf]
    | cons a fs ih =>
      simp only [verdictOf, List.foldr_cons] at ih ⊢
      rw [List.forall_mem_cons, ← ih]
      cases a <;> cases (List.foldr Finding.join Finding.na fs) <;> decide
  simp only [verdictOf, List.foldr_cons] at h ⊢
  rw [← h]
  cases f <;> cases (List.foldr Finding.join Finding.na fs) <;> simp_all <;> decide

theorem need_ne_na (e : Ev) : e.need ≠ .na := by cases e <;> decide

theorem visual_met (v : Visual) : verdictOf v.findings = .met ↔ v.Holds := by
  rw [Visual.findings, verdict_met_cons _ _ (need_ne_na _)]
  simp only [forall_cons, forall_nil, need_met, need_na, or_false, and_true, ofBool_yes, not_yes,
      Visual.excluded, and_no, or_no, busy_no, Bool.and_eq_true, decide_eq_true_eq, Visual.Holds,
      and_assoc]

theorem visual_failed (v : Visual) : verdictOf v.findings = .failed ↔ v.Fails := by
  rw [Visual.findings, verdict_failed]
  simp only [exists_cons, exists_nil, need_failed, or_false, ofBool_no, not_no, Visual.excluded,
      and_yes, or_yes, busy_yes, Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.not_lt,
      Visual.Fails, or_assoc]

theorem tower_met (t : Tower) : verdictOf t.findings = .met ↔ t.Holds := by
  rw [Tower.findings, verdict_met_cons _ _ (need_ne_na _)]
  simp only [forall_cons, forall_nil, need_met, need_na, gate_met, gate_na, or_false, and_true,
      not_yes, and_false, false_or, Tower.Holds]

theorem tower_failed (t : Tower) : verdictOf t.findings = .failed ↔ t.Fails := by
  rw [Tower.findings, verdict_failed]
  simp only [exists_cons, exists_nil, need_failed, gate_failed, or_false, not_no, Tower.Fails]

theorem pilot_met (p : Pilot) : verdictOf p.findings = .met ↔ p.Holds := by
  rw [Pilot.findings, verdict_met_cons _ _ (need_ne_na _)]
  simp only [forall_cons, forall_nil, need_met, need_na, gate_met, gate_na, or_false, false_or,
      and_true, and_false, ofBool_yes, ofBool_no, and_yes, and_no, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_lt, Pilot.Holds, and_assoc]

theorem pilot_failed (p : Pilot) : verdictOf p.findings = .failed ↔ p.Fails := by
  rw [Pilot.findings, verdict_failed]
  simp only [exists_cons, exists_nil, need_failed, gate_failed, or_false, ofBool_yes, ofBool_no,
      and_yes, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_le,
      Pilot.Fails, and_assoc]


theorem join_outside (a b : Finding) :
    a.join b = .outside → a = .outside ∨ b = .outside := by
  cases a <;> cases b <;> decide

theorem verdict_outside (fs : List Finding) :
    verdictOf fs = .outside → ∃ f ∈ fs, f = .outside := by
  induction fs with
  | nil => simp [verdictOf]
  | cons a fs ih =>
    simp only [verdictOf, List.foldr_cons] at ih ⊢
    intro h
    rcases join_outside _ _ h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨f, hf, e⟩ := ih h
      exact ⟨f, by simp [hf], e⟩

/-- A failed finding makes the verdict failed, whatever the other findings. -/
theorem failed_not_hidden (fs : List Finding) (f : Finding) (hf : f ∈ fs) (h : f = .failed) :
    verdictOf fs = .failed :=
  (verdict_failed fs).mpr ⟨f, hf, h⟩

theorem incomplete_of (f : Finding) (hna : f ≠ .na) (hout : f ≠ .outside) :
    f = .incomplete ↔ f ≠ .met ∧ f ≠ .failed := by
  cases f <;> simp_all

theorem need_ne_outside (e : Ev) : e.need ≠ .outside := by cases e <;> decide

theorem gate_need_ne_outside (a e : Ev) : a.gate e.need ≠ .outside := by
  cases a <;> cases e <;> decide

theorem visual_range (v : Visual) :
    verdictOf v.findings ≠ .na ∧ verdictOf v.findings ≠ .outside := by
  constructor
  · intro h
    have := (verdict_na _).mp h
    simp only [Visual.findings, forall_cons, need_na, false_and] at this
  · intro h
    obtain ⟨f, hf, e⟩ := verdict_outside _ h
    simp only [Visual.findings, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact need_ne_outside _ e

theorem tower_range (t : Tower) :
    verdictOf t.findings ≠ .na ∧ verdictOf t.findings ≠ .outside := by
  constructor
  · intro h
    have := (verdict_na _).mp h
    simp only [Tower.findings, forall_cons, need_na, false_and] at this
  · intro h
    obtain ⟨f, hf, e⟩ := verdict_outside _ h
    simp only [Tower.findings, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact need_ne_outside _ e | exact gate_need_ne_outside _ _ e

theorem pilot_range (p : Pilot) :
    verdictOf p.findings ≠ .na ∧ verdictOf p.findings ≠ .outside := by
  constructor
  · intro h
    have := (verdict_na _).mp h
    simp only [Pilot.findings, forall_cons, need_na, false_and] at this
  · intro h
    obtain ⟨f, hf, e⟩ := verdict_outside _ h
    simp only [Pilot.findings, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact need_ne_outside _ e | exact gate_need_ne_outside _ _ e

/-- The verdict of `visual` is incomplete exactly when the evidence neither establishes nor
violates the common conditions. -/
theorem visual_incomplete (v : Visual) :
    verdictOf v.findings = .incomplete ↔ ¬ v.Holds ∧ ¬ v.Fails := by
  rw [incomplete_of _ (visual_range v).1 (visual_range v).2, ne_eq, ne_eq, visual_met,
    visual_failed]

theorem tower_incomplete (t : Tower) :
    verdictOf t.findings = .incomplete ↔ ¬ t.Holds ∧ ¬ t.Fails := by
  rw [incomplete_of _ (tower_range t).1 (tower_range t).2, ne_eq, ne_eq, tower_met,
    tower_failed]

theorem pilot_incomplete (p : Pilot) :
    verdictOf p.findings = .incomplete ↔ ¬ p.Holds ∧ ¬ p.Fails := by
  rw [incomplete_of _ (pilot_range p).1 (pilot_range p).2, ne_eq, ne_eq, pilot_met,
    pilot_failed]

/-! The joint visual condition. -/

theorem join_parts (a b : Finding) (ha : a ≠ .na ∧ a ≠ .outside) (hb : b ≠ .na ∧ b ≠ .outside) :
    (a.join b = .met ↔ a = .met ∧ b = .met) ∧ (a.join b = .failed ↔ a = .failed ∨ b = .failed) ∧
      (a.join b = .incomplete ↔ ¬ (a = .met ∧ b = .met) ∧ ¬ (a = .failed ∨ b = .failed)) := by
  cases a <;> cases b <;> simp_all <;> decide

/-- The joint visual condition under the tower method: met exactly when the common conditions and
the tower method's conditions hold, failed exactly when either is violated, and incomplete
otherwise. -/
theorem joint_tower (v : Visual) (t : Tower) :
    ((Joint.ofTower v t).verdict = .met ↔ v.Holds ∧ t.Holds) ∧
    ((Joint.ofTower v t).verdict = .failed ↔ v.Fails ∨ t.Fails) ∧
    ((Joint.ofTower v t).verdict = .incomplete ↔
      ¬ (v.Holds ∧ t.Holds) ∧ ¬ (v.Fails ∨ t.Fails)) := by
  rw [← visual_met, ← tower_met, ← visual_failed, ← tower_failed]
  simp only [Joint.ofTower, Joint.verdict, verdictOf_append]
  exact join_parts _ _ (visual_range v) (tower_range t)

/-- The joint visual condition under the pilot method. -/
theorem joint_pilot (v : Visual) (p : Pilot) :
    ((Joint.ofPilot v p).verdict = .met ↔ v.Holds ∧ p.Holds) ∧
    ((Joint.ofPilot v p).verdict = .failed ↔ v.Fails ∨ p.Fails) ∧
    ((Joint.ofPilot v p).verdict = .incomplete ↔
      ¬ (v.Holds ∧ p.Holds) ∧ ¬ (v.Fails ∨ p.Fails)) := by
  rw [← visual_met, ← pilot_met, ← visual_failed, ← pilot_failed]
  simp only [Joint.ofPilot, Joint.verdict, verdictOf_append]
  exact join_parts _ _ (visual_range v) (pilot_range p)

/-! The wake requirement. -/

theorem wake_finding (w : Wake) :
    (w.findings[0]? = some .met ↔ w.required = .yes ∧ w.provided = .yes) ∧
    (w.findings[0]? = some .failed ↔ w.required = .yes ∧ w.provided = .no) ∧
    (w.findings[0]? = some .na ↔ w.required = .no) := by
  simp only [Wake.findings, List.getElem?_cons_zero, Option.some.injEq, gate_met, gate_failed,
      gate_na, need_met, need_failed, need_na, and_false, false_or, iff_self, and_self]

/-! §2-1-21 and N JO 7110.802. -/

theorem forall_maneuver {P : Maneuver → Prop} :
    (∀ m, P m) ↔ P .missing ∧ P .straightIn ∧ P .turningBase ∧ P .willTurnBase ∧ P .other :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _⟩, fun ⟨a, b, c, d, e⟩ m => by cases m <;> assumption⟩

theorem forall_ev {P : Ev → Prop} : (∀ e, P e) ↔ P .missing ∧ P .yes ∧ P .no :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, c⟩ e => by cases e <;> assumption⟩

theorem pairing_yes (x y : Maneuver) (o : Ev) : pairing x y o = .yes ↔ Pairing x y o := by
  unfold Pairing
  cases x <;> cases y <;> cases o <;> decide

theorem pairing_no (x y : Maneuver) (o : Ev) : pairing x y o = .no ↔ PairingExcluded x y o := by
  unfold PairingExcluded Maneuver.Agrees Ev.Agrees
  simp only [forall_maneuver, forall_ev]
  cases x <;> cases y <;> cases o <;> simp [Pairing] <;> decide

/-- §2-1-21(d) to aircraft A: met when due and issued, failed when due and not issued, not
applicable when the evidence shows it is not due, and incomplete otherwise. -/
theorem advisory_dueA (r : Advisory) :
    (r.findings[0]? = some .met ↔ r.DueA ∧ r.issuedA = .yes) ∧
    (r.findings[0]? = some .failed ↔ r.DueA ∧ r.issuedA = .no) ∧
    (r.findings[0]? = some .na ↔ r.NotDueA) := by
  simp only [Advisory.findings, Advisory.parallel, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes,
      and_no, ofBool_yes, ofBool_no, not_yes, not_no, pairing_yes, pairing_no, decide_eq_true_eq,
      decide_eq_false_iff_not, UInt64.not_le, Advisory.DueA, Advisory.NotDueA, and_assoc, or_assoc,
      iff_self, and_self]

theorem advisory_dueB (r : Advisory) :
    (r.findings[1]? = some .met ↔ r.DueB ∧ r.issuedB = .yes) ∧
    (r.findings[1]? = some .failed ↔ r.DueB ∧ r.issuedB = .no) ∧
    (r.findings[1]? = some .na ↔ r.NotDueB) := by
  simp only [Advisory.findings, Advisory.parallel, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false,
      false_or, and_yes, and_no, ofBool_yes, ofBool_no, not_yes, not_no, pairing_yes, pairing_no,
      decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_le, Advisory.DueB, Advisory.NotDueB,
      and_assoc, or_assoc, iff_self, and_self]

/-- The general advisory of §2-1-21 to aircraft A. -/
theorem advisory_generalA (r : Advisory) :
    (r.findings[2]? = some .met ↔ r.GeneralA ∧ r.issuedA = .yes) ∧
    (r.findings[2]? = some .failed ↔ r.GeneralA ∧ r.issuedA = .no) ∧
    (r.findings[2]? = some .na ↔ r.NotGeneralA) := by
  simp only [Advisory.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes,
      and_no, not_yes, not_no, Advisory.GeneralA, Advisory.NotGeneralA, and_assoc, or_assoc,
      iff_self, and_self]

theorem advisory_generalB (r : Advisory) :
    (r.findings[3]? = some .met ↔ r.GeneralB ∧ r.issuedB = .yes) ∧
    (r.findings[3]? = some .failed ↔ r.GeneralB ∧ r.issuedB = .no) ∧
    (r.findings[3]? = some .na ↔ r.NotGeneralB) := by
  simp only [Advisory.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes,
      and_no, not_yes, not_no, Advisory.GeneralB, Advisory.NotGeneralB, and_assoc, or_assoc,
      iff_self, and_self]

/-! N JO 7110.805 and §7-4-4. -/

theorem multiple_informed (m : Multiple) :
    (m.findings[0]? = some .met ↔ m.informedA = .yes) ∧
    (m.findings[0]? = some .failed ↔ m.informedA = .no) ∧
    (m.findings[1]? = some .met ↔ m.informedB = .yes) ∧
    (m.findings[1]? = some .failed ↔ m.informedB = .no) := by
  simp only [Multiple.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      need_met, need_failed,  iff_self, and_self]

/-- Touching targets: met when visual separation is applied and both aircraft are established,
failed when either is shown absent, and not applicable when the targets did not touch. -/
theorem multiple_touched (m : Multiple) :
    (m.findings[2]? = some .met ↔ m.touched = .yes ∧ m.visualApplied = .yes ∧
      m.establishedA = .yes ∧ m.establishedB = .yes) ∧
    (m.findings[2]? = some .failed ↔ m.touched = .yes ∧
      (m.visualApplied = .no ∨ m.establishedA = .no ∨ m.establishedB = .no)) ∧
    (m.findings[2]? = some .na ↔ m.touched = .no) := by
  simp only [Multiple.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes,
      and_no,  iff_self, and_self]

theorem multiple_intersect (m : Multiple) :
    (m.findings[3]? = some .met ↔ m.intersect = .yes ∧ m.separatedUntilVisual = .yes) ∧
    (m.findings[3]? = some .failed ↔ m.intersect = .yes ∧ m.separatedUntilVisual = .no) ∧
    (m.findings[3]? = some .na ↔ m.intersect = .no) := by
  simp only [Multiple.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, iff_self,
      and_self]

/-- The tests of §7-4-4c1 at the clearance of the succeeding aircraft apply exactly within c1. -/
theorem multiple_c1 (m : Multiple) :
    (m.findings[4]? = some .met ↔ m.Close ∧ m.orderIdentified = .yes) ∧
    (m.findings[4]? = some .failed ↔ m.Close ∧ m.orderIdentified = .no) ∧
    (m.findings[4]? = some .na ↔ m.NotClose) ∧
    (m.findings[5]? = some .met ↔ m.Close ∧ m.separatedUntilEstablished = .yes) ∧
    (m.findings[5]? = some .failed ↔ m.Close ∧ m.separatedUntilEstablished = .no) ∧
    (m.findings[5]? = some .na ↔ m.NotClose) ∧
    (m.findings[6]? = some .met ↔ m.Close ∧ m.sightReported = .yes) ∧
    (m.findings[6]? = some .failed ↔ m.Close ∧ m.sightReported = .no) ∧
    (m.findings[6]? = some .na ↔ m.NotClose) ∧
    (m.findings[7]? = some .met ↔ m.Close ∧ m.instructed = .yes) ∧
    (m.findings[7]? = some .failed ↔ m.Close ∧ m.instructed = .no) ∧
    (m.findings[7]? = some .na ↔ m.NotClose) := by
  simp only [Multiple.findings, Multiple.close, Multiple.Close, Multiple.NotClose,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, gate_met, gate_failed,
      gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes, and_no, ofBool_yes,
      ofBool_no, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_lt, and_assoc, iff_self,
      and_self]

/-- Parallel runways 2500 feet or more apart are reported outside the model, never met or
failed. -/
theorem multiple_wide (m : Multiple) :
    (m.findings[8]? = some .outside ↔ m.Wide) ∧ (m.findings[8]? = some .na ↔ m.NotWide) ∧
    m.findings[8]? ≠ some .met ∧ m.findings[8]? ≠ some .failed := by
  simp only [Multiple.findings, Multiple.wide, Multiple.Wide, Multiple.NotWide,
      List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq, gate_met,
      gate_failed, gate_na, gate_eq_outside, and_false, false_or, and_yes, and_no, ofBool_yes,
      ofBool_no, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_le, iff_self, and_self,
      and_true, reduceCtorEq, not_false_eq_true]

theorem overtake_exception (o : Overtake) :
    (o.findings[0]? = some .met ↔ o.Applies ∧ o.Excepted) ∧
    (o.findings[0]? = some .failed ↔ o.Applies ∧ o.NotExcepted) ∧
    (o.findings[0]? = some .na ↔ o.NotApplies) := by
  simp only [Overtake.findings, Overtake.applies, Overtake.Applies, Overtake.NotApplies,
      Overtake.Excepted, Overtake.NotExcepted, List.getElem?_cons_zero, Option.some.injEq, gate_met,
      gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes, and_no,
      or_yes, or_no, ofBool_yes, ofBool_no, decide_eq_true_eq, decide_eq_false_iff_not,
      UInt64.not_lt, and_assoc, or_assoc, iff_self, and_self]

theorem overtake_wake (o : Overtake) :
    (o.findings[1]? = some .met ↔ o.Applies ∧ o.wakeRequired = .no) ∧
    (o.findings[1]? = some .failed ↔ o.Applies ∧ o.wakeRequired = .yes) ∧
    (o.findings[1]? = some .na ↔ o.NotApplies) := by
  simp only [Overtake.findings, Overtake.applies, Overtake.Applies, Overtake.NotApplies,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, gate_met, gate_failed,
      gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes, and_no, ofBool_yes,
      ofBool_no, not_yes, not_no, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_lt,
      and_assoc, or_assoc, iff_self, and_self]

theorem overtake_scope (o : Overtake) :
    (o.findings[2]? = some .outside ↔ o.parallel = .yes ∧ 2500 ≤ o.separation) ∧
    (o.findings[2]? = some .na ↔ o.parallel = .no ∨ o.separation < 2500) := by
  simp only [Overtake.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_na, gate_eq_outside, and_false, false_or, and_yes, and_no, ofBool_yes, ofBool_no,
      decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_le, iff_self, and_self, and_true,
      reduceCtorEq]

/-- The overtaking call fails exactly when the overtaking is prohibited. -/
theorem overtake_prohibited (o : Overtake) : verdictOf o.findings = .failed ↔ o.Prohibited := by
  rw [verdict_failed]
  simp only [Overtake.findings, Overtake.applies, Overtake.Prohibited, Overtake.Applies,
      Overtake.NotExcepted, exists_cons, exists_nil, gate_failed, need_failed, and_no, or_no,
      not_no, and_yes, ofBool_yes, decide_eq_true_eq, and_false, or_false, reduceCtorEq, and_assoc]
  constructor
  · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact ⟨h1, h2, h3, h4, Or.inl h5⟩
    · exact ⟨h1, h2, h3, h4, Or.inr h5⟩
  · rintro ⟨h1, h2, h3, h4, h5 | h5⟩
    · exact Or.inl ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5⟩

/-! N JO 7110.803. -/

theorem radar_applies_yes (r : Radar) : r.applies = .yes ↔ r.Applies := by
  unfold Radar.applies Radar.Applies
  split <;> simp_all [not_yes, and_no]

theorem radar_applies_no (r : Radar) : r.applies = .no ↔ r.Exempt := by
  unfold Radar.applies Radar.Exempt
  split <;> simp_all [not_no, and_yes]

theorem uses_yes (r : Radar) (k : Separation) (hk : k ≠ .missing) :
    r.uses k = .yes ↔ r.method = k := by
  unfold Radar.uses
  split <;> simp_all [ofBool_yes]
  exact fun h => hk h.symm

theorem uses_no (r : Radar) (k : Separation) :
    r.uses k = .no ↔ r.method ≠ .missing ∧ r.method ≠ k := by
  unfold Radar.uses
  split <;> simp_all [ofBool_no]

theorem radar_uses_visual (r : Radar) : r.uses .visual = .yes ↔ r.method = .visual :=
  uses_yes r _ (by decide)

theorem radar_uses_vertical (r : Radar) : r.uses .vertical = .yes ↔ r.method = .vertical :=
  uses_yes r _ (by decide)

theorem radar_uses_target (r : Radar) : r.uses .target = .yes ↔ r.method = .target :=
  uses_yes r _ (by decide)

theorem basic_eq (r : Radar) (x f : Finding) :
    (if r.service = .basic then x else .outside) = f ↔
      r.service = .basic ∧ x = f ∨ r.service ≠ .basic ∧ Finding.outside = f := by
  by_cases h : r.service = .basic <;> simp [h]

theorem asMethod_eq (v f : Finding) (hf : f ≠ .incomplete) : v.asMethod = f ↔ v = f ∧ f ≠ .na := by
  cases v <;> cases f <;> simp_all [Finding.asMethod]

/-- The visual method of the radar call: met or failed with the joint visual verdict under
§7-6-2, outside the model under the other services, and not applicable when the separation does
not apply or another method is in use. -/
theorem radar_visual (r : Radar) :
    (r.findings[0]? = some .met ↔ r.Uses .visual ∧ r.service = .basic ∧ r.visual = .met) ∧
    (r.findings[0]? = some .failed ↔ r.Uses .visual ∧ r.service = .basic ∧ r.visual = .failed) ∧
    (r.findings[0]? = some .outside ↔
      r.Uses .visual ∧ (r.service = .basic ∧ r.visual = .outside ∨ r.service ≠ .basic)) ∧
    (r.findings[0]? = some .na ↔ r.Excludes .visual) := by
  simp only [Radar.findings, Radar.Uses, Radar.Excludes, List.getElem?_cons_zero, basic_eq,
      asMethod_eq _ _ (by decide : Finding.met ≠ .incomplete), asMethod_eq _ _
      (by decide : Finding.failed ≠ .incomplete), asMethod_eq _ _
      (by decide : Finding.outside ≠ .incomplete), asMethod_eq _ _
      (by decide : Finding.na ≠ .incomplete), radar_applies_yes, radar_applies_no,
      radar_uses_visual, uses_no, ne_eq, not_true_eq_false, not_false_eq_true, and_true,
      Option.some.injEq, gate_met, gate_failed, gate_na, gate_eq_outside, and_false, false_or,
      or_false, and_yes, and_no,  and_assoc, iff_self, and_self, and_true, reduceCtorEq]

theorem radar_vertical (r : Radar) :
    (r.findings[1]? = some .met ↔ r.Uses .vertical ∧ r.service = .basic ∧ 500 ≤ r.vertical) ∧
    (r.findings[1]? = some .failed ↔ r.Uses .vertical ∧ r.service = .basic ∧ r.vertical < 500) ∧
    (r.findings[1]? = some .outside ↔ r.Uses .vertical ∧ r.service ≠ .basic) ∧
    (r.findings[1]? = some .na ↔ r.Excludes .vertical) := by
  simp only [Radar.findings, Radar.Uses, Radar.Excludes, List.getElem?_cons_succ,
      List.getElem?_cons_zero, basic_eq, radar_applies_yes, radar_applies_no, radar_uses_vertical,
      uses_no, ne_eq, and_true, Option.some.injEq, gate_met, gate_failed, gate_na, gate_eq_outside,
      need_met, need_failed, need_na, need_outside, and_false, false_or, or_false, and_yes, and_no,
      ofBool_yes, ofBool_no, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_le, and_assoc,
      iff_self, and_self, and_true, reduceCtorEq]

theorem radar_isr (r : Radar) :
    (r.findings[2]? = some .met ↔ r.Uses .target ∧ r.isr = .no) ∧
    (r.findings[2]? = some .failed ↔ r.Uses .target ∧ r.isr = .yes) ∧
    (r.findings[2]? = some .na ↔ r.Excludes .target) := by
  simp only [Radar.findings, Radar.Uses, Radar.Excludes, List.getElem?_cons_succ,
      List.getElem?_cons_zero, radar_applies_yes, radar_applies_no, radar_uses_target, uses_no,
      ne_eq, Option.some.injEq, gate_met, gate_failed, gate_na, need_met, need_failed, need_na,
      and_false, false_or, and_yes, and_no, not_yes, not_no, and_assoc, iff_self, and_self]

theorem radar_resolved (r : Radar) :
    (r.findings[3]? = some .met ↔ r.Uses .target ∧ r.resolved = .yes) ∧
    (r.findings[3]? = some .failed ↔ r.Uses .target ∧ r.resolved = .no) ∧
    (r.findings[3]? = some .na ↔ r.Excludes .target) := by
  simp only [Radar.findings, Radar.Uses, Radar.Excludes, List.getElem?_cons_succ,
      List.getElem?_cons_zero, radar_applies_yes, radar_applies_no, radar_uses_target, uses_no,
      ne_eq, Option.some.injEq, gate_met, gate_failed, gate_na, need_met, need_failed, need_na,
      and_false, false_or, and_yes, and_no,  and_assoc, iff_self, and_self]

/-- Within 1.5 NM, each aircraft separately: on an assigned course or heading that ensures
resolution, or established in the local VFR airport traffic pattern. -/
theorem radar_courses (r : Radar) :
    (r.findings[4]? = some .met ↔
      r.Uses .target ∧ r.Close ∧ (r.courseA = .yes ∨ r.patternA = .yes)) ∧
    (r.findings[4]? = some .failed ↔
      r.Uses .target ∧ r.Close ∧ r.courseA = .no ∧ r.patternA = .no) ∧
    (r.findings[4]? = some .na ↔ r.Excludes .target ∨ r.NotClose) ∧
    (r.findings[5]? = some .met ↔
      r.Uses .target ∧ r.Close ∧ (r.courseB = .yes ∨ r.patternB = .yes)) ∧
    (r.findings[5]? = some .failed ↔
      r.Uses .target ∧ r.Close ∧ r.courseB = .no ∧ r.patternB = .no) ∧
    (r.findings[5]? = some .na ↔ r.Excludes .target ∨ r.NotClose) := by
  simp only [Radar.findings, Radar.Uses, Radar.Excludes, Radar.close, Radar.Close, Radar.NotClose,
      List.getElem?_cons_succ, List.getElem?_cons_zero, radar_applies_yes, radar_applies_no,
      radar_uses_target, uses_no, ne_eq, Option.some.injEq, gate_met, gate_failed, gate_na,
      need_met, need_failed, need_na, and_false, false_or, and_yes, and_no, or_yes, or_no,
      ofBool_yes, ofBool_no, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_lt, and_assoc,
      or_assoc, iff_self, and_self]

/-- Traffic advisories and safety alerts apply as appropriate under every service. -/
theorem radar_advisories (r : Radar) :
    (r.findings[6]? = some .met ↔ r.advisoryDue = .yes ∧ r.advisoryIssued = .yes) ∧
    (r.findings[6]? = some .failed ↔ r.advisoryDue = .yes ∧ r.advisoryIssued = .no) ∧
    (r.findings[6]? = some .na ↔ r.advisoryDue = .no) ∧
    (r.findings[7]? = some .met ↔ r.alertDue = .yes ∧ r.alertIssued = .yes) ∧
    (r.findings[7]? = some .failed ↔ r.alertDue = .yes ∧ r.alertIssued = .no) ∧
    (r.findings[7]? = some .na ↔ r.alertDue = .no) := by
  simp only [Radar.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, iff_self,
      and_self]

/-! Each finding of `visual`, `tower`, and `pilot`. -/

theorem need_incomplete (e : Ev) : e.need = .incomplete ↔ e = .missing := by cases e <;> decide

theorem need_value (e : Ev) :
    e.need = .incomplete ↔ e.need ≠ .met ∧ e.need ≠ .failed := by
  cases e <;> decide

/-- Both aircraft below FL180. -/
theorem visual_flight (v : Visual) :
    (v.findings[0]? = some .met ↔ v.flightA < 180 ∧ v.flightB < 180) ∧
    (v.findings[0]? = some .failed ↔ 180 ≤ v.flightA ∨ 180 ≤ v.flightB) := by
  simp only [Visual.findings, List.getElem?_cons_zero, Option.some.injEq, need_met, need_failed,
      ofBool_yes, ofBool_no, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_lt,
      Bool.and_eq_true, Bool.and_eq_false_iff, iff_self, and_self]

/-- Approved separation before and after, the six assessments, and continued sight, each its
own finding. -/
theorem visual_conditions (v : Visual) :
    (v.findings[1]? = some .met ↔ v.before = .yes) ∧
    (v.findings[1]? = some .failed ↔ v.before = .no) ∧
    (v.findings[1]? = some .incomplete ↔ v.before = .missing) ∧
    (v.findings[2]? = some .met ↔ v.after = .yes) ∧
    (v.findings[2]? = some .failed ↔ v.after = .no) ∧
    (v.findings[2]? = some .incomplete ↔ v.after = .missing) ∧
    (v.findings[3]? = some .met ↔ v.performance = .yes) ∧
    (v.findings[3]? = some .failed ↔ v.performance = .no) ∧
    (v.findings[3]? = some .incomplete ↔ v.performance = .missing) ∧
    (v.findings[4]? = some .met ↔ v.wake = .yes) ∧ (v.findings[4]? = some .failed ↔ v.wake = .no) ∧
    (v.findings[4]? = some .incomplete ↔ v.wake = .missing) ∧
    (v.findings[5]? = some .met ↔ v.closure = .yes) ∧
    (v.findings[5]? = some .failed ↔ v.closure = .no) ∧
    (v.findings[5]? = some .incomplete ↔ v.closure = .missing) ∧
    (v.findings[6]? = some .met ↔ v.routes = .yes) ∧
    (v.findings[6]? = some .failed ↔ v.routes = .no) ∧
    (v.findings[6]? = some .incomplete ↔ v.routes = .missing) ∧
    (v.findings[7]? = some .met ↔ v.weather = .yes) ∧
    (v.findings[7]? = some .failed ↔ v.weather = .no) ∧
    (v.findings[7]? = some .incomplete ↔ v.weather = .missing) ∧
    (v.findings[8]? = some .met ↔ v.position = .yes) ∧
    (v.findings[8]? = some .failed ↔ v.position = .no) ∧
    (v.findings[8]? = some .incomplete ↔ v.position = .missing) ∧
    (v.findings[9]? = some .met ↔ v.sight = .yes) ∧
    (v.findings[9]? = some .failed ↔ v.sight = .no) ∧
    (v.findings[9]? = some .incomplete ↔ v.sight = .missing) := by
  simp only [Visual.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      need_met, need_failed, need_incomplete,   iff_self, and_self]

theorem visual_leader (v : Visual) :
    (v.findings[10]? = some .met ↔ v.leaderSuper = .no) ∧
    (v.findings[10]? = some .failed ↔ v.leaderSuper = .yes) ∧
    (v.findings[10]? = some .incomplete ↔ v.leaderSuper = .missing) := by
  simp only [Visual.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      need_met, need_failed, need_incomplete, not_yes, not_no,  iff_self, and_self, not_missing]

/-- The exclusion of N JO 7110.801, its own finding: met when the evidence shows no helicopter or
powered-lift aircraft of the pair crossing an arrival's or departure's flight path in Class B,
Class C, or TRSA airspace, failed when it shows one, and incomplete otherwise. -/
theorem visual_exclusion (v : Visual) :
    (v.findings[11]? = some .met ↔ v.airspace = .other ∨
      ((v.rotorA = .no ∨ v.crossingA = .no) ∧ (v.rotorB = .no ∨ v.crossingB = .no))) ∧
    (v.findings[11]? = some .failed ↔
      (v.airspace = .classB ∨ v.airspace = .classC ∨ v.airspace = .trsa) ∧
        ((v.rotorA = .yes ∧ v.crossingA = .yes) ∨ (v.rotorB = .yes ∧ v.crossingB = .yes))) ∧
    (v.findings[11]? = some .incomplete ↔
      ¬ (v.airspace = .other ∨
        ((v.rotorA = .no ∨ v.crossingA = .no) ∧ (v.rotorB = .no ∨ v.crossingB = .no))) ∧
      ¬ ((v.airspace = .classB ∨ v.airspace = .classC ∨ v.airspace = .trsa) ∧
        ((v.rotorA = .yes ∧ v.crossingA = .yes) ∨ (v.rotorB = .yes ∧ v.crossingB = .yes)))) := by
  have hm : v.findings[11]? = some .met ↔ v.airspace = .other ∨
      ((v.rotorA = .no ∨ v.crossingA = .no) ∧ (v.rotorB = .no ∨ v.crossingB = .no)) := by
    simp only [Visual.findings, Visual.excluded, List.getElem?_cons_succ, List.getElem?_cons_zero,
        busy_no, Option.some.injEq, need_met, and_no, or_no, not_yes,  iff_self]
  have hf : v.findings[11]? = some .failed ↔
      (v.airspace = .classB ∨ v.airspace = .classC ∨ v.airspace = .trsa) ∧
        ((v.rotorA = .yes ∧ v.crossingA = .yes) ∨ (v.rotorB = .yes ∧ v.crossingB = .yes)) := by
    simp only [Visual.findings, Visual.excluded, List.getElem?_cons_succ, List.getElem?_cons_zero,
        busy_yes, Option.some.injEq, need_failed, and_yes, or_yes, not_no,  iff_self]
  refine ⟨hm, hf, ?_⟩
  rw [← hm, ← hf]
  simp only [Visual.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
  exact need_value _

theorem tower_conditions (t : Tower) :
    (t.findings[0]? = some .met ↔ t.communication = .yes) ∧
    (t.findings[0]? = some .failed ↔ t.communication = .no) ∧
    (t.findings[0]? = some .incomplete ↔ t.communication = .missing) ∧
    (t.findings[1]? = some .met ↔ t.seesBoth = .yes) ∧
    (t.findings[1]? = some .failed ↔ t.seesBoth = .no) ∧
    (t.findings[1]? = some .incomplete ↔ t.seesBoth = .missing) ∧
    (t.findings[2]? = some .met ↔ t.advisories = .yes) ∧
    (t.findings[2]? = some .failed ↔ t.advisories = .no) ∧
    (t.findings[2]? = some .incomplete ↔ t.advisories = .missing) ∧
    (t.findings[3]? = some .met ↔ t.applies = .yes) ∧
    (t.findings[3]? = some .failed ↔ t.applies = .no) ∧
    (t.findings[3]? = some .incomplete ↔ t.applies = .missing) ∧
    (t.findings[4]? = some .met ↔ t.instructions = .yes) ∧
    (t.findings[4]? = some .failed ↔ t.instructions = .no) ∧
    (t.findings[4]? = some .incomplete ↔ t.instructions = .missing) := by
  simp only [Tower.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      need_met, need_failed, need_incomplete,   iff_self, and_self]

/-- Successive departures, the wake finding, and adjacent tower operations. -/
theorem tower_gated (t : Tower) :
    (t.findings[5]? = some .met ↔ t.successive = .yes ∧ t.feasible = .yes) ∧
    (t.findings[5]? = some .failed ↔ t.successive = .yes ∧ t.feasible = .no) ∧
    (t.findings[5]? = some .na ↔ t.successive = .no) ∧
    (t.findings[6]? = some .met ↔ t.wakeRequired = .no) ∧
    (t.findings[6]? = some .failed ↔ t.wakeRequired = .yes) ∧
    (t.findings[6]? = some .incomplete ↔ t.wakeRequired = .missing) ∧
    (t.findings[7]? = some .met ↔ t.adjacent = .yes ∧ t.authorized = .yes) ∧
    (t.findings[7]? = some .failed ↔ t.adjacent = .yes ∧ t.authorized = .no) ∧
    (t.findings[7]? = some .na ↔ t.adjacent = .no) := by
  simp only [Tower.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, need_incomplete, and_false,
      false_or, not_yes, not_no,  iff_self, and_self, not_missing]

theorem pilot_contact (p : Pilot) :
    (p.findings[0]? = some .met ↔ p.communication = .yes) ∧
    (p.findings[0]? = some .failed ↔ p.communication = .no) ∧
    (p.findings[1]? = some .met ↔ p.reachable = .yes) ∧
    (p.findings[1]? = some .failed ↔ p.reachable = .no) ∧
    (p.findings[2]? = some .met ↔ p.exchange.controller = true ∨ p.exchange.pilot = true) ∧
    (p.findings[2]? = some .failed ↔
      p.exchange.controller = false ∧ p.exchange.pilot = false) := by
  simp only [Pilot.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      need_met, need_failed, ofBool_yes, ofBool_no, Bool.or_eq_true, Bool.or_eq_false_iff, iff_self,
      and_self]

theorem pilot_gated (p : Pilot) :
    (p.findings[3]? = some .met ↔ p.converging = .yes ∧ p.informed = .yes) ∧
    (p.findings[3]? = some .failed ↔ p.converging = .yes ∧ p.informed = .no) ∧
    (p.findings[3]? = some .na ↔ p.converging = .no) ∧
    (p.findings[4]? = some .met ↔ p.transfer = .yes ∧ p.coordinated = .yes) ∧
    (p.findings[4]? = some .failed ↔ p.transfer = .yes ∧ p.coordinated = .no) ∧
    (p.findings[4]? = some .na ↔ p.transfer = .no) := by
  simp only [Pilot.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or,
      iff_self, and_self]

/-- N JO 7110.804: the action, finding 5, and whether the targets merged, finding 6, are separate
findings. -/
theorem pilot_merge (p : Pilot) :
    (p.findings[5]? = some .met ↔
      p.mergeExpected = .yes ∧ p.projected < 500 ∧ p.instructions = .yes) ∧
    (p.findings[5]? = some .failed ↔
      p.mergeExpected = .yes ∧ p.projected < 500 ∧ p.instructions = .no) ∧
    (p.findings[5]? = some .na ↔ p.mergeExpected = .no ∨ 500 ≤ p.projected) ∧
    (p.findings[6]? = some .met ↔ p.merged = .yes ∧ 500 ≤ p.observed) ∧
    (p.findings[6]? = some .failed ↔ p.merged = .yes ∧ p.observed < 500) ∧
    (p.findings[6]? = some .na ↔ p.merged = .no) := by
  simp only [Pilot.findings, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      gate_met, gate_failed, gate_na, need_met, need_failed, need_na, and_false, false_or, and_yes,
      and_no, ofBool_yes, ofBool_no, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.not_le,
      UInt64.not_lt, and_assoc, iff_self, and_self]

/-! The visual method of the radar call from the joint visual condition. -/

/-- With the joint verdict of a pair under the tower method as its visual code, the radar call's
visual method is met exactly when that method applies under §7-6-2 and the conditions of both
calls hold, and failed exactly when it applies and one is violated. -/
theorem radar_joint_tower (r : Radar) (v : Visual) (t : Tower)
    (h : r.visual = (Joint.ofTower v t).verdict) :
    (r.findings[0]? = some .met ↔
      r.Uses .visual ∧ r.service = .basic ∧ v.Holds ∧ t.Holds) ∧
    (r.findings[0]? = some .failed ↔
      r.Uses .visual ∧ r.service = .basic ∧ (v.Fails ∨ t.Fails)) := by
  rw [(radar_visual r).1, (radar_visual r).2.1, h, (joint_tower v t).1, (joint_tower v t).2.1]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem radar_joint_pilot (r : Radar) (v : Visual) (p : Pilot)
    (h : r.visual = (Joint.ofPilot v p).verdict) :
    (r.findings[0]? = some .met ↔
      r.Uses .visual ∧ r.service = .basic ∧ v.Holds ∧ p.Holds) ∧
    (r.findings[0]? = some .failed ↔
      r.Uses .visual ∧ r.service = .basic ∧ (v.Fails ∨ p.Fails)) := by
  rw [(radar_visual r).1, (radar_visual r).2.1, h, (joint_pilot v p).1, (joint_pilot v p).2.1]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-! The exchange of §7-2-1a2 against chronological histories. -/

/-- Greedy matching of an ordered pattern: the steps of the pattern not yet seen. -/
def consume : List Event → Event → List Event
  | [], _ => []
  | p :: ps, e => if e = p then ps else p :: ps

theorem consume_sublist (ps hs : List Event) : hs.foldl consume ps = [] ↔ ps.Sublist hs := by
  induction hs generalizing ps with
  | nil => simp
  | cons h t ih =>
    rw [List.foldl_cons, ih]
    cases ps with
    | nil => simp [consume]
    | cons p ps =>
      simp only [consume]
      split
      · rename_i e
        subst e
        exact List.cons_sublist_cons.symm
      · rename_i e
        constructor
        · exact List.Sublist.cons h
        · intro hs
          rw [List.sublist_cons_iff] at hs
          rcases hs with hs | ⟨r, hr, _⟩
          · exact hs
          · exact absurd (List.cons.inj hr).1.symm e

theorem drop_advance (path : List Event) (n : Nat) (e : Event) :
    path.drop (advance path n e) = consume (path.drop n) e := by
  unfold advance
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons h]
    simp only [consume]
    split
    · rfl
    · rw [← List.drop_eq_getElem_cons h]
  · rename_i h
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

theorem advance_le (path : List Event) (n : Nat) (e : Event) (h : n ≤ path.length) :
    advance path n e ≤ path.length := by
  unfold advance
  split
  · split <;> omega
  · omega

theorem run_controller (x : Exchange) (hs : List Event) :
    (x.run hs).controller = hs.foldl (advance controllerPath) x.controller := by
  induction hs generalizing x with
  | nil => rfl
  | cons e hs ih => exact ih (x.step e)

theorem run_pilot (x : Exchange) (hs : List Event) :
    (x.run hs).pilot = hs.foldl (advance pilotPath) x.pilot := by
  induction hs generalizing x with
  | nil => rfl
  | cons e hs ih => exact ih (x.step e)

theorem fold_drop (path hs : List Event) (n : Nat) :
    path.drop (hs.foldl (advance path) n) = hs.foldl consume (path.drop n) := by
  induction hs generalizing n with
  | nil => rfl
  | cons e hs ih => rw [List.foldl_cons, List.foldl_cons, ih, drop_advance]

theorem fold_le (path hs : List Event) (n : Nat) (h : n ≤ path.length) :
    hs.foldl (advance path) n ≤ path.length := by
  induction hs generalizing n with
  | nil => exact h
  | cons e hs ih => exact ih _ (advance_le path n e h)

theorem stage_done (path hs : List Event) :
    hs.foldl (advance path) 0 = path.length ↔ path.Sublist hs := by
  rw [← consume_sublist, ← List.drop_zero (l := path), ← fold_drop]
  have := fold_le path hs 0 (Nat.zero_le _)
  rw [List.drop_eq_nil_iff, List.drop_zero]
  omega

/-- The reducer, run over a chronological history from the initial state, completes each path
exactly when the history contains that path's events in order. -/
theorem run_paths (hs : List Event) : (Exchange.initial.run hs).paths = Paths.of hs := by
  simp only [Exchange.paths, Paths.of, run_controller, run_pilot, Exchange.initial]
  have hc : hs.foldl (advance controllerPath) 0 = 4 ↔ controllerPath.Sublist hs :=
    stage_done controllerPath hs
  have hp : hs.foldl (advance pilotPath) 0 = 2 ↔ pilotPath.Sublist hs := stage_done pilotPath hs
  congr 1
  · by_cases h : List.Sublist controllerPath hs
    · simp [h, hc.mpr h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      exact fun e => h (hc.mp e)
  · by_cases h : List.Sublist pilotPath hs
    · simp [h, hp.mpr h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      exact fun e => h (hp.mp e)

/-- Every state that the reducer reaches from the initial state is canonical. -/
theorem run_canonical (hs : List Event) : (Exchange.initial.run hs).Canonical := by
  constructor
  · rw [run_controller]
    exact fold_le controllerPath hs 0 (Nat.zero_le _)
  · rw [run_pilot]
    exact fold_le pilotPath hs 0 (Nat.zero_le _)

theorem step_run (x : Exchange) (hs : List Event) (e : Event) :
    (x.run hs).step e = x.run (hs ++ [e]) := by
  simp [Exchange.run, List.foldl_append]

end Demos.ATC.Terminal
