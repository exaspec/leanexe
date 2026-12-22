module

public import Demos.ATC.WildlifeSpec

@[expose] public section

/-! The meaning of the specification's findings in the terms of the request: the triggers of (b),
the deadlines and the evidence that an action counts, the order of (e), the reviews of (f)(6),
and the composition of rows. -/

namespace Demos.ATC.Wildlife

/-! Evidence. -/

theorem and_yes_iff (a b : Evidence) : a.and b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> simp [Evidence.and]

theorem and_no_iff (a b : Evidence) : a.and b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> simp [Evidence.and]

theorem or_yes_iff (a b : Evidence) : a.or b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> simp [Evidence.or]

theorem or_no_iff (a b : Evidence) : a.or b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> simp [Evidence.or]

theorem all_yes_iff (es : List Evidence) : Evidence.all es = .yes ↔ ∀ e ∈ es, e = .yes := by
  induction es with
  | nil => simp [Evidence.all]
  | cons e es ih => simp [Evidence.all, and_yes_iff, ih]

/-- Contradictory evidence of a conjunct that no `no` decides makes the conjunction inconsistent,
and missing evidence without a contradiction makes it unknown. -/
theorem and_uncertain (a b : Evidence) (ha : a ≠ .no) (hb : b ≠ .no) :
    (a.and b = .inconsistent ↔ a = .inconsistent ∨ b = .inconsistent) ∧
      (a.and b = .unknown ↔ (a = .unknown ∨ b = .unknown) ∧ a ≠ .inconsistent ∧
        b ≠ .inconsistent) := by
  cases a <;> cases b <;> simp_all [Evidence.and]

theorem gate_met (e : Evidence) (f : Finding) : e.gate f = .met ↔ e = .yes ∧ f = .met := by
  cases e <;> simp [Evidence.gate]

theorem gate_failed (e : Evidence) (f : Finding) :
    e.gate f = .failed ↔ e = .yes ∧ f = .failed := by
  cases e <;> simp [Evidence.gate]

theorem gate_pending (e : Evidence) (f : Finding) :
    e.gate f = .pending ↔ e = .yes ∧ f = .pending := by
  cases e <;> simp [Evidence.gate]

theorem gate_unknown (e : Evidence) (f : Finding) :
    e.gate f = .unknown ↔ e = .unknown ∨ (e = .yes ∧ f = .unknown) := by
  cases e <;> simp [Evidence.gate]

theorem gate_inconsistent (e : Evidence) (f : Finding) :
    e.gate f = .inconsistent ↔ e = .inconsistent ∨ (e = .yes ∧ f = .inconsistent) := by
  cases e <;> simp [Evidence.gate]

theorem gate_notApplicable (e : Evidence) (f : Finding) :
    e.gate f = .notApplicable ↔ e = .no ∨ (e = .yes ∧ f = .notApplicable) := by
  cases e <;> simp [Evidence.gate]

/-! The triggers of (b). -/

/-- An assessment is required exactly when one of the four events occurred on or near the
airport: (1) multiple strikes, (2) damage with both parts, (3) ingestion, each to an air carrier
aircraft, or (4) capable wildlife with access, which needs no aircraft. -/
theorem required_yes_iff (f : Facts) :
    f.required = .yes ↔
      (f.near = .yes ∧ f.airCarrier = .yes ∧ f.multiple = .yes) ∨
        (f.near = .yes ∧ f.airCarrier = .yes ∧ f.damage = .yes ∧ f.major = .yes) ∨
        (f.near = .yes ∧ f.airCarrier = .yes ∧ f.ingestion = .yes) ∨
        (f.near = .yes ∧ f.capable = .yes ∧ f.access = .yes) := by
  simp only [Facts.required, Facts.event, Facts.strikes, Facts.damaged, Facts.ingested,
    Facts.observed, or_yes_iff, and_yes_iff, or_assoc]

/-- No assessment is required exactly when the evidence excludes each of the four events. -/
theorem required_no_iff (f : Facts) :
    f.required = .no ↔
      (f.near = .no ∨ f.airCarrier = .no ∨ f.multiple = .no) ∧
        (f.near = .no ∨ f.airCarrier = .no ∨ f.damage = .no ∨ f.major = .no) ∧
        (f.near = .no ∨ f.airCarrier = .no ∨ f.ingestion = .no) ∧
        (f.near = .no ∨ f.capable = .no ∨ f.access = .no) := by
  simp only [Facts.required, Facts.event, Facts.strikes, Facts.damaged, Facts.ingested,
    Facts.observed, or_no_iff, and_no_iff, and_assoc]

/-- An event of (b)(1), (2), or (3), which calls for the review of a plan in force. -/
theorem event_yes_iff (f : Facts) :
    f.event = .yes ↔
      (f.near = .yes ∧ f.airCarrier = .yes ∧ f.multiple = .yes) ∨
        (f.near = .yes ∧ f.airCarrier = .yes ∧ f.damage = .yes ∧ f.major = .yes) ∨
        (f.near = .yes ∧ f.airCarrier = .yes ∧ f.ingestion = .yes) := by
  simp only [Facts.event, Facts.strikes, Facts.damaged, Facts.ingested, or_yes_iff, and_yes_iff]

theorem event_no_iff (f : Facts) :
    f.event = .no ↔
      (f.near = .no ∨ f.airCarrier = .no ∨ f.multiple = .no) ∧
        (f.near = .no ∨ f.airCarrier = .no ∨ f.damage = .no ∨ f.major = .no) ∧
        (f.near = .no ∨ f.airCarrier = .no ∨ f.ingestion = .no) := by
  simp only [Facts.event, Facts.strikes, Facts.damaged, Facts.ingested, or_no_iff, and_no_iff]

/-! Deadlines and records. -/

theorem check_met_iff (d : Due) (ok : Evidence) (now : UInt64) :
    d.check ok now = .met ↔ ∃ t, d.act = .done t ∧ t ≤ d.deadline ∧ ok = .yes := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t =>
    by_cases h : D < t
    · simp [Due.check, h, UInt64.not_le.mpr h]
    · have h' : t ≤ D := UInt64.not_lt.mp h
      by_cases h2 : now ≤ D
      · cases ok <;> simp [Due.check, h, h', h2]
      · cases ok <;> simp [Due.check, h, h', h2]
  | outstanding => by_cases h : now ≤ D <;> simp [Due.check, Due.finding, h]
  | _ => simp [Due.check, Due.finding]

/-- A duty fails when its action is late, or when no action that counts was taken by a deadline
that has passed. -/
theorem check_failed_iff (d : Due) (ok : Evidence) (now : UInt64) :
    d.check ok now = .failed ↔
      (∃ t, d.act = .done t ∧ d.deadline < t) ∨
        (d.deadline < now ∧
          (d.act = .outstanding ∨ ∃ t, d.act = .done t ∧ t ≤ d.deadline ∧ ok = .no)) := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t =>
    by_cases h : D < t
    · simp [Due.check, h]
    · have h' : t ≤ D := UInt64.not_lt.mp h
      by_cases h2 : now ≤ D
      · have h3 : ¬ D < now := UInt64.not_lt.mpr h2
        cases ok <;> simp [Due.check, h, h', h2, h3]
      · have h3 : D < now := UInt64.not_le.mp h2
        cases ok <;> simp [Due.check, h, h', h2, h3]
  | outstanding =>
    by_cases h2 : now ≤ D
    · have h3 : ¬ D < now := UInt64.not_lt.mpr h2
      simp [Due.check, Due.finding, h2, h3]
    · have h3 : D < now := UInt64.not_le.mp h2
      simp [Due.check, Due.finding, h2, h3]
  | _ => simp [Due.check, Due.finding]

/-- A duty is pending when its deadline has not passed and no action that counts was taken. -/
theorem check_pending_iff (d : Due) (ok : Evidence) (now : UInt64) :
    d.check ok now = .pending ↔
      now ≤ d.deadline ∧
        (d.act = .outstanding ∨ ∃ t, d.act = .done t ∧ t ≤ d.deadline ∧ ok = .no) := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t =>
    by_cases h : D < t
    · simp [Due.check, h, UInt64.not_le.mpr h]
    · have h' : t ≤ D := UInt64.not_lt.mp h
      by_cases h2 : now ≤ D
      · cases ok <;> simp [Due.check, h, h', h2]
      · cases ok <;> simp [Due.check, h, h', h2]
  | outstanding => by_cases h : now ≤ D <;> simp [Due.check, Due.finding, h]
  | _ => simp [Due.check, Due.finding]

/-- Missing evidence of the action, or of the record of an action in time, gives unknown. -/
theorem check_unknown_iff (d : Due) (ok : Evidence) (now : UInt64) :
    d.check ok now = .unknown ↔
      d.act = .unknown ∨ ∃ t, d.act = .done t ∧ t ≤ d.deadline ∧ ok = .unknown := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t =>
    by_cases h : D < t
    · simp [Due.check, h, UInt64.not_le.mpr h]
    · have h' : t ≤ D := UInt64.not_lt.mp h
      by_cases h2 : now ≤ D
      · cases ok <;> simp [Due.check, h, h', h2]
      · cases ok <;> simp [Due.check, h, h', h2]
  | outstanding => by_cases h : now ≤ D <;> simp [Due.check, Due.finding, h]
  | _ => simp [Due.check, Due.finding]

/-- Contradictory evidence of the action, or of the record of an action in time, gives
inconsistent. -/
theorem check_inconsistent_iff (d : Due) (ok : Evidence) (now : UInt64) :
    d.check ok now = .inconsistent ↔
      d.act = .inconsistent ∨ ∃ t, d.act = .done t ∧ t ≤ d.deadline ∧ ok = .inconsistent := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t =>
    by_cases h : D < t
    · simp [Due.check, h, UInt64.not_le.mpr h]
    · have h' : t ≤ D := UInt64.not_lt.mp h
      by_cases h2 : now ≤ D
      · cases ok <;> simp [Due.check, h, h', h2]
      · cases ok <;> simp [Due.check, h, h', h2]
  | outstanding => by_cases h : now ≤ D <;> simp [Due.check, Due.finding, h]
  | _ => simp [Due.check, Due.finding]

/-- A duty with a deadline is never awaiting or not applicable. -/
theorem check_ne (d : Due) (ok : Evidence) (now : UInt64) :
    d.check ok now ≠ .awaiting ∧ d.check ok now ≠ .notApplicable := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t =>
    by_cases h : D < t
    · simp [Due.check, h]
    · cases ok <;> by_cases h2 : now ≤ D <;> simp [Due.check, h, h2]
  | outstanding => by_cases h2 : now ≤ D <;> simp [Due.check, Due.finding, h2]
  | _ => simp [Due.check, Due.finding]

/-! Occurrences. -/

theorem quality_yes_iff (o : Occurrence) :
    o.quality = .yes ↔
      o.assessment.cites = o.key ∧ o.assessment.authorized = .yes ∧
        (o.assessment.biologist = .yes ∨ o.assessment.supervised = .yes) ∧
        ∀ e ∈ o.assessment.contents.list, e = .yes := by
  unfold Occurrence.quality Assessment.conductor
  by_cases h : o.assessment.cites = o.key <;>
    simp [h, and_yes_iff, or_yes_iff, all_yes_iff, and_assoc]

/-- (a) is met exactly when a hazard was detected and an action consistent with the manual was
taken by the caller's immediate deadline. -/
theorem action_met_iff (o : Occurrence) (now : UInt64) :
    o.actionFinding now = .met ↔
      o.facts.hazard = .yes ∧
        ∃ t, o.action.act = .done t ∧ t ≤ o.action.deadline ∧ o.consistent = .yes := by
  unfold Occurrence.actionFinding
  rw [gate_met, check_met_iff]

/-- (a) fails exactly when a hazard was detected and the action was late, or no action that
counts was taken by a deadline that has passed. -/
theorem action_failed_iff (o : Occurrence) (now : UInt64) :
    o.actionFinding now = .failed ↔
      o.facts.hazard = .yes ∧
        ((∃ t, o.action.act = .done t ∧ o.action.deadline < t) ∨
          (o.action.deadline < now ∧ (o.action.act = .outstanding ∨
            ∃ t, o.action.act = .done t ∧ t ≤ o.action.deadline ∧ o.consistent = .no))) := by
  unfold Occurrence.actionFinding
  rw [gate_failed, check_failed_iff]

/-- (a) is pending exactly when a hazard was detected, the deadline has not passed, and no action
that counts was taken. -/
theorem action_pending_iff (o : Occurrence) (now : UInt64) :
    o.actionFinding now = .pending ↔
      o.facts.hazard = .yes ∧ now ≤ o.action.deadline ∧
        (o.action.act = .outstanding ∨
          ∃ t, o.action.act = .done t ∧ t ≤ o.action.deadline ∧ o.consistent = .no) := by
  unfold Occurrence.actionFinding
  rw [gate_pending, check_pending_iff]

/-- Missing or contradictory evidence of the detection gives an unknown or inconsistent (a), and
no detection gives not applicable, whatever the action. -/
theorem action_gate (o : Occurrence) (now : UInt64) :
    (o.facts.hazard = .unknown → o.actionFinding now = .unknown) ∧
      (o.facts.hazard = .inconsistent → o.actionFinding now = .inconsistent) ∧
      (o.facts.hazard = .no → o.actionFinding now = .notApplicable) := by
  unfold Occurrence.actionFinding
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h, Evidence.gate]

/-- Missing or contradictory evidence of the trigger gives an unknown or inconsistent assessment
and submission, with no content read. -/
theorem required_gate (o : Occurrence) (now : UInt64) :
    (o.facts.required = .unknown →
      o.assessmentFinding now = .unknown ∧ o.submissionFinding now = .unknown ∧
        o.contentFindings.all (· = .notApplicable)) ∧
      (o.facts.required = .inconsistent →
        o.assessmentFinding now = .inconsistent ∧ o.submissionFinding now = .inconsistent ∧
          o.contentFindings.all (· = .notApplicable)) := by
  unfold Occurrence.assessmentFinding Occurrence.submissionFinding Occurrence.contentFindings
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [h, Evidence.gate]

/-- The assessment is met exactly when it is required and a record that cites the occurrence,
conducted in an authorized manner by a qualified biologist or under the direct supervision of
one, with every content of (c), was completed by the caller's deadline. -/
theorem assessment_met_iff (o : Occurrence) (now : UInt64) :
    o.assessmentFinding now = .met ↔
      o.facts.required = .yes ∧
        ∃ t, o.assessment.due.act = .done t ∧ t ≤ o.assessment.due.deadline ∧
          o.assessment.cites = o.key ∧ o.assessment.authorized = .yes ∧
          (o.assessment.biologist = .yes ∨ o.assessment.supervised = .yes) ∧
          ∀ e ∈ o.assessment.contents.list, e = .yes := by
  unfold Occurrence.assessmentFinding
  rw [gate_met, check_met_iff, quality_yes_iff]

theorem submits_yes_iff (o : Occurrence) (s : UInt64) :
    o.submits s = .yes ↔
      ∃ t, o.assessment.due.act = .done t ∧ t ≤ s ∧ o.assessment.cites = o.key := by
  unfold Occurrence.submits
  cases o.assessment.due.act with
  | done t =>
    dsimp only
    by_cases h : o.assessment.cites = o.key ∧ t ≤ s
    · simp [h]
    · rw [ite_eq_right h]
      simp only [reduceCtorEq, false_iff, not_exists, not_and, Act.done.injEq]
      rintro t' rfl hts hk
      exact h ⟨hk, hts⟩
  | _ => simp

/-- The submission is met exactly when the assessment is required and it was submitted by the
caller's deadline after the completion of a record that cites the occurrence. -/
theorem submission_met_iff (o : Occurrence) (now : UInt64) :
    o.submissionFinding now = .met ↔
      o.facts.required = .yes ∧
        ∃ s t, o.assessment.submission.act = .done s ∧ s ≤ o.assessment.submission.deadline ∧
          o.assessment.due.act = .done t ∧ t ≤ s ∧ o.assessment.cites = o.key := by
  unfold Occurrence.submissionFinding
  rw [gate_met, check_met_iff]
  constructor
  · rintro ⟨r, s, hs, hd, hy⟩
    simp only [hs, Act.time] at hy
    obtain ⟨t, ht, hts, hk⟩ := (submits_yes_iff o s).mp hy
    exact ⟨r, s, t, hs, hd, ht, hts, hk⟩
  · rintro ⟨r, s, t, hs, hd, ht, hts, hk⟩
    refine ⟨r, s, hs, hd, ?_⟩
    simp only [hs, Act.time]
    exact (submits_yes_iff o s).mpr ⟨t, ht, hts, hk⟩

/-- A late submission fails whatever the evidence of the assessment. -/
theorem late_submission (o : Occurrence) (now s : UInt64) (hr : o.facts.required = .yes)
    (hs : o.assessment.submission.act = .done s) (hl : o.assessment.submission.deadline < s) :
    o.submissionFinding now = .failed := by
  unfold Occurrence.submissionFinding
  rw [hr]
  simp [Evidence.gate, Due.check, hs, hl]

/-- An occurrence that requires no assessment has no assessment duty, whatever its record. -/
theorem not_required (o : Occurrence) (now : UInt64) (h : o.facts.required = .no) :
    o.assessmentFinding now = .notApplicable ∧ o.submissionFinding now = .notApplicable ∧
      o.contentFindings.all (· = .notApplicable) := by
  unfold Occurrence.assessmentFinding Occurrence.submissionFinding Occurrence.contentFindings
  simp [h, Evidence.gate]

/-! Determinations and plans. -/

theorem determination_needed_iff (p : Plan) (d : UInt64) :
    p.determination = .needed d ↔
      p.decision = .needed d ∧ p.decisionCites = p.key ∧ ∃ s, p.assessed = .done s ∧ s ≤ d := by
  unfold Plan.determination Plan.after
  cases p.decision with
  | needed t =>
    by_cases h : p.decisionCites = p.key
    · cases ha : p.assessed with
      | done s => by_cases h2 : s ≤ t <;> simp [h, h2] <;> grind
      | _ => simp [h]
    · simp [h]
  | notNeeded t =>
    by_cases h : p.decisionCites = p.key
    · cases ha : p.assessed with
      | done s => by_cases h2 : s ≤ t <;> simp [h, h2]
      | _ => simp [h]
    · simp [h]
  | _ => simp

/-- The determination for every decision: a documented decision is the determination when its
record cites the key and follows the assessment's submission, unknown when that submission is
unknown, and inconsistent when its record cites another key or the submission is outstanding,
later, or contradictory; no decision yet, an unknown decision, and an inconsistent one are kept. -/
theorem determination_cases (p : Plan) :
    (∀ t, p.determination = .notNeeded t ↔
        p.decision = .notNeeded t ∧ p.decisionCites = p.key ∧
          ∃ s, p.assessed = .done s ∧ s ≤ t) ∧
      (p.determination = .awaiting ↔ p.decision = .awaiting) ∧
      (p.determination = .unknown ↔ p.decision = .unknown ∨
        (∃ t, p.decision = .needed t ∨ p.decision = .notNeeded t) ∧
          p.decisionCites = p.key ∧ p.assessed = .unknown) ∧
      (p.determination = .inconsistent ↔ p.decision = .inconsistent ∨
        ∃ t, (p.decision = .needed t ∨ p.decision = .notNeeded t) ∧
          (p.decisionCites ≠ p.key ∨ p.assessed = .outstanding ∨ p.assessed = .inconsistent ∨
            ∃ s, p.assessed = .done s ∧ t < s)) := by
  obtain ⟨key, dec, dc, as, ci, co, su, ap, im, ma⟩ := p
  unfold Plan.determination Plan.after
  cases dec with
  | needed t =>
    by_cases h : dc = key
    · cases as with
      | done s =>
        by_cases h2 : s ≤ t
        · simp [h, h2, UInt64.not_lt.mpr h2]
        · simp [h, h2, UInt64.not_le.mp h2]
      | _ => simp [h]
    · simp [h]
  | notNeeded t =>
    by_cases h : dc = key
    · cases as with
      | done s =>
        by_cases h2 : s ≤ t
        · simp [h, h2, UInt64.not_lt.mpr h2]
        · simp [h, h2, UInt64.not_le.mp h2]
      | _ => simp [h]
    · simp [h]
  | _ => simp

/-- With no determination yet and the assessment submitted, every duty of the plan awaits the
Administrator, and no content is read, whatever the other inputs. -/
theorem awaiting_determination (p : Plan) (now s : UInt64) (h : p.decision = .awaiting)
    (hs : p.assessed = .done s) :
    p.submissionFinding now = .awaiting ∧ p.approvalFinding = .awaiting ∧
      p.implementationFinding now = .awaiting ∧ p.manualFinding now = .awaiting ∧
      p.contentFindings.all (· = .notApplicable) := by
  have hd : p.determination = .awaiting := by simp [Plan.determination, h]
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding Plan.contentFindings Plan.Recorded
  simp [Plan.gate, hd, hs]

/-- Before the assessment's submission, no decision is awaited and no duty of the plan applies. -/
theorem awaiting_unsubmitted (p : Plan) (now : UInt64) (h : p.decision = .awaiting)
    (hs : p.assessed = .outstanding) :
    p.submissionFinding now = .notApplicable ∧ p.approvalFinding = .notApplicable ∧
      p.implementationFinding now = .notApplicable ∧ p.manualFinding now = .notApplicable := by
  have hd : p.determination = .awaiting := by simp [Plan.determination, h]
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding
  simp [Plan.gate, hd, hs]

/-- A documented decision that no plan is needed, citing the occurrence and made after the
assessment's submission, leaves no duty of the plan. -/
theorem no_plan_needed (p : Plan) (now t s : UInt64) (h : p.decision = .notNeeded t)
    (hc : p.decisionCites = p.key) (hs : p.assessed = .done s) (hst : s ≤ t) :
    p.submissionFinding now = .notApplicable ∧ p.approvalFinding = .notApplicable ∧
      p.implementationFinding now = .notApplicable ∧ p.manualFinding now = .notApplicable := by
  have hd : p.determination = .notNeeded t := by
    simp [Plan.determination, Plan.after, h, hc, hs, hst]
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding
  simp [Plan.gate, hd]

/-- A decision documented before the assessment's submission, or without it, is inconsistent
evidence, and so is every duty of the plan. -/
theorem decision_before_submission (p : Plan) (now t : UInt64) (h : p.decision = .needed t)
    (hc : p.decisionCites = p.key)
    (hs : p.assessed = .outstanding ∨ ∃ s, p.assessed = .done s ∧ t < s) :
    p.submissionFinding now = .inconsistent ∧ p.approvalFinding = .inconsistent ∧
      p.implementationFinding now = .inconsistent ∧ p.manualFinding now = .inconsistent := by
  have hd : p.determination = .inconsistent := by
    rcases hs with hs | ⟨s, hs, hts⟩
    · simp [Plan.determination, Plan.after, h, hc, hs]
    · simp [Plan.determination, Plan.after, h, hc, hs, UInt64.not_le.mpr hts]
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding
  simp [Plan.gate, hd]

/-- A decision that no plan is needed, documented before the assessment's submission or without
it, is inconsistent evidence and leaves no duty of the plan ended. -/
theorem no_plan_before_submission (p : Plan) (now t : UInt64) (h : p.decision = .notNeeded t)
    (hc : p.decisionCites = p.key)
    (hs : p.assessed = .outstanding ∨ ∃ s, p.assessed = .done s ∧ t < s) :
    p.submissionFinding now = .inconsistent ∧ p.approvalFinding = .inconsistent ∧
      p.implementationFinding now = .inconsistent ∧ p.manualFinding now = .inconsistent := by
  have hd : p.determination = .inconsistent := by
    rcases hs with hs | ⟨s, hs, hts⟩
    · simp [Plan.determination, Plan.after, h, hc, hs]
    · simp [Plan.determination, Plan.after, h, hc, hs, UInt64.not_le.mpr hts]
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding
  simp [Plan.gate, hd]

/-- A documented decision, that a plan is needed or not, whose record cites another key is
inconsistent evidence, and so is every duty of the plan. -/
theorem decision_other_key (p : Plan) (now t : UInt64)
    (h : p.decision = .needed t ∨ p.decision = .notNeeded t) (hc : p.decisionCites ≠ p.key) :
    p.submissionFinding now = .inconsistent ∧ p.approvalFinding = .inconsistent ∧
      p.implementationFinding now = .inconsistent ∧ p.manualFinding now = .inconsistent := by
  have hd : p.determination = .inconsistent := by
    rcases h with h | h <;> simp [Plan.determination, h, hc]
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding
  simp [Plan.gate, hd]

/-- Whether a plan is in force, for every determination and implementation: since the
implementation of a plan determined to be needed; never for a plan not needed, not yet
determined, or not implemented; and unknown or inconsistent when the determination, or the
implementation of a needed plan, is. -/
theorem force_iff (p : Plan) :
    (∀ i, p.force = .since i ↔ (∃ d, p.determination = .needed d) ∧
        p.implementation.act = .done i) ∧
      (p.force = .never ↔ (∃ t, p.determination = .notNeeded t) ∨
        p.determination = .awaiting ∨
        (∃ d, p.determination = .needed d) ∧ p.implementation.act = .outstanding) ∧
      (p.force = .unknown ↔ p.determination = .unknown ∨
        (∃ d, p.determination = .needed d) ∧ p.implementation.act = .unknown) ∧
      (p.force = .inconsistent ↔ p.determination = .inconsistent ∨
        (∃ d, p.determination = .needed d) ∧ p.implementation.act = .inconsistent) := by
  unfold Plan.force
  cases p.determination <;> cases p.implementation.act <;> simp

/-- A decision whose record is missing makes every duty of the plan unknown. -/
theorem determination_unknown (p : Plan) (now : UInt64) (h : p.decision = .unknown) :
    p.submissionFinding now = .unknown ∧ p.approvalFinding = .unknown ∧
      p.implementationFinding now = .unknown ∧ p.manualFinding now = .unknown := by
  have hd : p.determination = .unknown := by simp [Plan.determination, h]
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding
  simp [Plan.gate, hd]

/-- A documented decision whose assessment submission is unknown or contradictory makes every
duty of the plan unknown or inconsistent, and so does no determination yet with such a
submission. -/
theorem uncertain_submission (p : Plan) (now : UInt64)
    (hd : (∃ t, p.decision = .needed t ∨ p.decision = .notNeeded t) ∧ p.decisionCites = p.key ∨
      p.decision = .awaiting) :
    (p.assessed = .unknown →
      p.submissionFinding now = .unknown ∧ p.approvalFinding = .unknown ∧
        p.implementationFinding now = .unknown ∧ p.manualFinding now = .unknown) ∧
      (p.assessed = .inconsistent →
        p.submissionFinding now = .inconsistent ∧ p.approvalFinding = .inconsistent ∧
          p.implementationFinding now = .inconsistent ∧
          p.manualFinding now = .inconsistent) := by
  unfold Plan.submissionFinding Plan.approvalFinding Plan.implementationFinding
    Plan.manualFinding Plan.gate Plan.determination Plan.after
  rcases hd with ⟨⟨t, ht | ht⟩, hc⟩ | ha
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [ht, hc, h]
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [ht, hc, h]
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [ha, h]

theorem plan_quality_yes_iff (p : Plan) (d : UInt64) :
    p.quality d = .yes ↔
      p.cites = p.key ∧ d ≤ p.submission.act.time ∧ ∀ e ∈ p.contents.list, e = .yes := by
  unfold Plan.quality
  by_cases h : p.cites = p.key ∧ d ≤ p.submission.act.time
  · simp [h, all_yes_iff]
  · rw [ite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨a, b, _⟩ => h ⟨a, b⟩

/-- The plan's submission is met exactly when a plan was determined to be needed and a plan that
cites the occurrence, with every content, was submitted by the caller's deadline and at or after
the determination. -/
theorem plan_submission_met_iff (p : Plan) (now : UInt64) :
    p.submissionFinding now = .met ↔
      ∃ d s, p.determination = .needed d ∧ p.submission.act = .done s ∧
        s ≤ p.submission.deadline ∧ p.cites = p.key ∧ d ≤ s ∧
        ∀ e ∈ p.contents.list, e = .yes := by
  unfold Plan.submissionFinding Plan.gate
  cases hd : p.determination with
  | needed d =>
    dsimp only
    rw [check_met_iff]
    constructor
    · rintro ⟨s, hs, hl, hq⟩
      obtain ⟨hk, hds, he⟩ := (plan_quality_yes_iff p d).mp hq
      simp only [hs, Act.time] at hds
      exact ⟨d, s, rfl, hs, hl, hk, hds, he⟩
    · rintro ⟨d', s, hd', hs, hl, hk, hds, he⟩
      cases hd'
      exact ⟨s, hs, hl, (plan_quality_yes_iff p d).mpr ⟨hk, by simp [hs, Act.time, hds], he⟩⟩
  | awaiting => cases p.assessed <;> simp
  | _ => simp

theorem approved_iff (p : Plan) (d a : UInt64) :
    p.approvalState d = .approved a ↔
      p.approval = .done a ∧
        ∃ s, p.submission.act = .done s ∧ p.cites = p.key ∧ d ≤ s ∧ s ≤ a := by
  unfold Plan.approvalState
  cases p.approval with
  | done x =>
    cases p.submission.act with
    | done s =>
      dsimp only
      by_cases h : p.cites = p.key ∧ d ≤ s ∧ s ≤ x
      · rw [ite_eq_left h]
        simp only [Approval.approved.injEq, Act.done.injEq, exists_eq_left']
        constructor
        · rintro rfl; exact ⟨rfl, h⟩
        · rintro ⟨rfl, -⟩; rfl
      · rw [ite_eq_right h]
        simp only [reduceCtorEq, false_iff, not_and, Act.done.injEq, exists_eq_left']
        rintro rfl hk hds hsa
        exact h ⟨hk, hds, hsa⟩
    | _ => simp
  | outstanding => cases p.submission.act <;> simp
  | _ => simp

/-- An action of the plan is met exactly when it was taken by its deadline after an approval. -/
theorem afterApproval_met_iff (x : Due) (ap : Approval) (sub : Act) (now : UInt64) :
    x.afterApproval ap sub now = .met ↔
      ∃ i a, x.act = .done i ∧ i ≤ x.deadline ∧ sub.notBy i = false ∧ ap = .approved a ∧
        a < i := by
  obtain ⟨D, xa⟩ := x
  cases xa with
  | done i =>
    by_cases hl : D < i
    · simp [Due.afterApproval, hl, UInt64.not_le.mpr hl]
    · have hl' : i ≤ D := UInt64.not_lt.mp hl
      by_cases hb : sub.notBy i
      · simp [Due.afterApproval, hl, hb]
      · cases ap with
        | approved a =>
          by_cases h1 : a < i
          · simp [Due.afterApproval, hl, hl', hb, h1]
          · by_cases h2 : a = i <;> simp [Due.afterApproval, hl, hb, h1, h2]
        | _ => simp [Due.afterApproval, hl, hb]
  | outstanding => cases ap <;> simp [Due.afterApproval] <;> split <;> simp
  | _ => simp [Due.afterApproval]

/-- An action of the plan fails when it is late, when it preceded the plan's submission or the
approval, when no approval was given, or when it is outstanding past its deadline after an
approval or before the plan's submission. -/
theorem afterApproval_failed_iff (x : Due) (ap : Approval) (sub : Act) (now : UInt64) :
    x.afterApproval ap sub now = .failed ↔
      (∃ i, x.act = .done i ∧
          (x.deadline < i ∨ sub.notBy i = true ∨ ap = .awaited ∨ ap = .unsubmitted ∨
            ∃ a, ap = .approved a ∧ i < a)) ∨
        (x.act = .outstanding ∧ ((∃ a, ap = .approved a) ∨ ap = .unsubmitted) ∧
          x.deadline < now) := by
  obtain ⟨D, xa⟩ := x
  cases xa with
  | done i =>
    by_cases hl : D < i
    · simp [Due.afterApproval, hl]
    · by_cases hb : sub.notBy i
      · simp [Due.afterApproval, hl, hb]
      · cases ap with
        | approved a =>
          by_cases h1 : a < i
          · have h3 : ¬ i < a := UInt64.lt_asymm h1
            simp [Due.afterApproval, hl, hb, h1, h3]
          · by_cases h2 : a = i
            · subst h2
              simp [Due.afterApproval, hl, hb, UInt64.lt_irrefl]
            · have h3 : i < a := UInt64.lt_of_le_of_ne (UInt64.not_lt.mp h1) (Ne.symm h2)
              simp [Due.afterApproval, hl, hb, h1, h2, h3]
        | _ => simp [Due.afterApproval, hl, hb]
  | outstanding =>
    by_cases h2 : now ≤ D
    · have h3 : ¬ D < now := UInt64.not_lt.mpr h2
      cases ap <;> simp [Due.afterApproval, h2, h3]
    · have h3 : D < now := UInt64.not_le.mp h2
      cases ap <;> simp [Due.afterApproval, h2, h3]
  | _ => simp [Due.afterApproval]

/-- The implementation is met exactly when a plan was determined to be needed, a plan that cites
the occurrence was submitted at or after the determination, the Administrator approved it at or
after the submission, and it was implemented after the approval and by the caller's deadline. -/
theorem implementation_met_iff (p : Plan) (now : UInt64) :
    p.implementationFinding now = .met ↔
      ∃ d s a i, p.determination = .needed d ∧ p.submission.act = .done s ∧ p.cites = p.key ∧
        d ≤ s ∧ p.approval = .done a ∧ s ≤ a ∧ p.implementation.act = .done i ∧ a < i ∧
        i ≤ p.implementation.deadline := by
  unfold Plan.implementationFinding Plan.gate
  cases hd : p.determination with
  | needed d =>
    dsimp only
    rw [afterApproval_met_iff]
    constructor
    · rintro ⟨i, a, hi, hl, -, hx, hai⟩
      obtain ⟨ha, s, hs, hk, hds, hsa⟩ := (approved_iff p d a).mp hx
      exact ⟨d, s, a, i, rfl, hs, hk, hds, ha, hsa, hi, hai, hl⟩
    · rintro ⟨d', s, a, i, hd', hs, hk, hds, ha, hsa, hi, hai, hl⟩
      cases hd'
      refine ⟨i, a, hi, hl, ?_, (approved_iff p d a).mpr ⟨ha, s, hs, hk, hds, hsa⟩, hai⟩
      rw [hs]
      exact decide_eq_false (UInt64.not_lt.mpr (UInt64.le_of_lt (UInt64.lt_of_le_of_lt hsa hai)))
  | awaiting => cases p.assessed <;> simp
  | _ => simp

/-- The bad order: an implementation before the approval fails, and an approval that comes later
does not repair it. -/
theorem implementation_before_approval (p : Plan) (now d i a : UInt64)
    (hd : p.determination = .needed d) (hi : p.implementation.act = .done i)
    (ha : p.approvalState d = .approved a) (hia : i < a) :
    p.implementationFinding now = .failed := by
  unfold Plan.implementationFinding Plan.gate
  rw [hd]
  exact (afterApproval_failed_iff _ _ _ _).mpr
    (.inl ⟨i, hi, .inr (.inr (.inr (.inr ⟨a, ha, hia⟩)))⟩)

/-- An implementation before the plan's submission, or with the plan never submitted, fails
whatever the evidence of the approval. -/
theorem implementation_before_submission (p : Plan) (now d i : UInt64)
    (hd : p.determination = .needed d) (hi : p.implementation.act = .done i)
    (hs : p.submission.act.notBy i = true) : p.implementationFinding now = .failed := by
  unfold Plan.implementationFinding Plan.gate
  rw [hd]
  exact (afterApproval_failed_iff _ _ _ _).mpr (.inl ⟨i, hi, .inr (.inl hs)⟩)

/-- The inclusion in the manual is met exactly when it follows an approval, by its deadline, as
the implementation does. -/
theorem manual_met_iff (p : Plan) (now : UInt64) :
    p.manualFinding now = .met ↔
      ∃ d s a m, p.determination = .needed d ∧ p.submission.act = .done s ∧ p.cites = p.key ∧
        d ≤ s ∧ p.approval = .done a ∧ s ≤ a ∧ p.manual.act = .done m ∧ a < m ∧
        m ≤ p.manual.deadline := by
  unfold Plan.manualFinding Plan.gate
  cases hd : p.determination with
  | needed d =>
    dsimp only
    rw [afterApproval_met_iff]
    constructor
    · rintro ⟨i, a, hi, hl, -, hx, hai⟩
      obtain ⟨ha, s, hs, hk, hds, hsa⟩ := (approved_iff p d a).mp hx
      exact ⟨d, s, a, i, rfl, hs, hk, hds, ha, hsa, hi, hai, hl⟩
    · rintro ⟨d', s, a, i, hd', hs, hk, hds, ha, hsa, hi, hai, hl⟩
      cases hd'
      refine ⟨i, a, hi, hl, ?_, (approved_iff p d a).mpr ⟨ha, s, hs, hk, hds, hsa⟩, hai⟩
      rw [hs]
      exact decide_eq_false (UInt64.not_lt.mpr (UInt64.le_of_lt (UInt64.lt_of_le_of_lt hsa hai)))
  | awaiting => cases p.assessed <;> simp
  | _ => simp

/-- A plan that was not submitted is not awaiting the Administrator: its approval is not
applicable, and an outstanding implementation is pending or failed by its own deadline. -/
theorem unsubmitted_plan (p : Plan) (now d : UInt64) (hd : p.determination = .needed d)
    (hs : p.submission.act = .outstanding) (ha : p.approval = .outstanding)
    (hi : p.implementation.act = .outstanding) :
    p.approvalFinding = .notApplicable ∧
      p.implementationFinding now =
        if now ≤ p.implementation.deadline then .pending else .failed := by
  unfold Plan.approvalFinding Plan.implementationFinding Plan.gate
  rw [hd]
  simp [Plan.approvalState, hs, ha, Approval.finding, Due.afterApproval, hi]

/-! Reviews. -/

/-- A period's review is met exactly when the period starts where the chain expects it and a
review that cites the plan and covers effectiveness and reevaluation was completed by the
caller's deadline. -/
theorem review_met_iff (r : Review) (key : UInt64) (c : Chain) (now : UInt64) :
    r.finding key c now = .met ↔
      ¬ r.Broken c ∧ ∃ t, r.due.act = .done t ∧ t ≤ r.due.deadline ∧ r.cites = key ∧
        r.effectiveness = .yes ∧ r.reevaluation = .yes := by
  unfold Review.finding
  by_cases hb : r.Broken c
  · simp [hb]
  · simp only [hb, ↓reduceIte, check_met_iff, not_false_eq_true, true_and]
    unfold Review.quality
    by_cases hk : r.cites = key <;> simp [hk, and_yes_iff]

/-- The event review applies exactly to an event of (b)(1), (2), or (3) with a plan in force. -/
theorem event_applies_iff (e : EventReview) :
    e.applies = .yes ↔ e.facts.event = .yes ∧ e.inForce = .yes := by
  unfold EventReview.applies
  exact and_yes_iff _ _

/-- An occurrence that is no event of (b)(1), (2), or (3), such as an observation under (b)(4)
alone, calls for no event review. -/
theorem no_event_review (e : EventReview) (now : UInt64) (h : e.facts.event = .no) :
    e.finding now = .notApplicable := by
  unfold EventReview.finding EventReview.applies
  rw [h]
  simp [Evidence.and, Evidence.gate]

/-- A period that does not start where the chain expects it, or that follows a period whose
review did not count, is inconsistent. -/
theorem review_broken (r : Review) (key : UInt64) (c : Chain) (now : UInt64) (h : r.Broken c) :
    r.finding key c now = .inconsistent := by
  simp [Review.finding, h]

theorem closed_chain (r : Review) (key : UInt64) (c : Chain) (now : UInt64)
    (h : c.next = .closed) : r.finding key c now = .inconsistent :=
  review_broken r key c now (by simp [Review.Broken, h])

/-- A chain closes after a period whose review did not count, and expects the next period at
the review that counted. -/
theorem step_next (c : Chain) (key : UInt64) (r : Review) (now : UInt64) :
    (c.step key r now).next = Next.after (r.due.counted (r.quality key)) := rfl

/-- The event review is met exactly when it applies and a review that cites the occurrence and
covers both aspects was completed by the caller's deadline. -/
theorem event_review_met_iff (e : EventReview) (now : UInt64) :
    e.finding now = .met ↔
      e.facts.event = .yes ∧ e.inForce = .yes ∧
        ∃ t, e.review.due.act = .done t ∧ t ≤ e.review.due.deadline ∧ e.review.cites = e.key ∧
          e.review.effectiveness = .yes ∧ e.review.reevaluation = .yes := by
  unfold EventReview.finding
  rw [gate_met, event_applies_iff, check_met_iff]
  unfold Review.quality
  by_cases hk : e.review.cites = e.key <;> simp [hk, and_yes_iff, and_assoc]

/-- The event review fails exactly when it applies and its review was late, or no review that
counts was completed by a deadline that has passed. -/
theorem event_review_failed_iff (e : EventReview) (now : UInt64) :
    e.finding now = .failed ↔
      e.facts.event = .yes ∧ e.inForce = .yes ∧
        ((∃ t, e.review.due.act = .done t ∧ e.review.due.deadline < t) ∨
          (e.review.due.deadline < now ∧ (e.review.due.act = .outstanding ∨
            ∃ t, e.review.due.act = .done t ∧ t ≤ e.review.due.deadline ∧
              e.review.quality e.key = .no))) := by
  unfold EventReview.finding
  rw [gate_failed, event_applies_iff, check_failed_iff, and_assoc]

/-- Missing or contradictory evidence of whether the event review applies gives an unknown or
inconsistent finding, whatever the review. -/
theorem event_review_gate (e : EventReview) (now : UInt64) :
    (e.applies = .unknown → e.finding now = .unknown) ∧
      (e.applies = .inconsistent → e.finding now = .inconsistent) ∧
      (e.applies = .no → e.finding now = .notApplicable) := by
  unfold EventReview.finding
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h, Evidence.gate]

/-! Composition. -/

theorem or_assoc' (a b c : Summary) : (a.or b).or c = a.or (b.or c) := by
  simp [Summary.or, Bool.or_assoc]

theorem or_empty (a : Summary) : a.or Summary.empty = a := by
  simp [Summary.or, Summary.empty]

/-- A step of the composition. -/
def tallyStep (o : Option Tally) (r : UInt64 × Summary) : Option Tally :=
  o.bind fun t => t.add r.1 r.2

theorem tallyStep_some (t : Tally) (r : UInt64 × Summary) : tallyStep (some t) r = t.add r.1 r.2 :=
  rfl

theorem tally_none_stays (rows : List (UInt64 × Summary)) : rows.foldl tallyStep none = none := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simpa [List.foldl, tallyStep] using ih

theorem add_some (t t2 : Tally) (k : UInt64) (s : Summary) (h : t.add k s = some t2) :
    t2 = ⟨some k, t.seen.or s⟩ := by
  unfold Tally.add at h
  cases hl : t.last with
  | none =>
    rw [hl] at h
    exact (Option.some.inj h).symm
  | some l =>
    rw [hl] at h
    dsimp only at h
    by_cases hk : l < k
    · rw [ite_eq_left hk] at h
      exact (Option.some.inj h).symm
    · rw [ite_eq_right hk] at h
      cases h

/-- The keys of a list exceed an optional bound. -/
def Above (l : Option UInt64) (k : UInt64) : Prop := ∀ x, l = some x → x < k

theorem add_isSome (t : Tally) (k : UInt64) (s : Summary) :
    (t.add k s).isSome = true ↔ Above t.last k := by
  unfold Tally.add Above
  cases t.last with
  | none => simp
  | some l => by_cases hk : l < k <;> simp [hk]

theorem tally_from_seen (rows : List (UInt64 × Summary)) (t t' : Tally)
    (h : rows.foldl tallyStep (some t) = some t') :
    t'.seen = t.seen.or (Summary.union (rows.map Prod.snd)) := by
  induction rows generalizing t with
  | nil =>
    simp only [List.foldl, Option.some.injEq] at h
    subst h
    simp [Summary.union, or_empty]
  | cons r rs ih =>
    rw [List.foldl_cons, tallyStep_some] at h
    cases ha : t.add r.1 r.2 with
    | none =>
      rw [ha, tally_none_stays] at h
      cases h
    | some t2 =>
      rw [ha] at h
      rw [ih t2 h, add_some t t2 r.1 r.2 ha]
      simp [Summary.union, or_assoc']

theorem tally_from_some (rows : List (UInt64 × Summary)) (t : Tally) :
    (rows.foldl tallyStep (some t)).isSome = true ↔
      (rows.map Prod.fst).Pairwise (· < ·) ∧ ∀ r ∈ rows, Above t.last r.1 := by
  induction rows generalizing t with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, tallyStep_some]
    constructor
    · intro h
      cases ha : t.add r.1 r.2 with
      | none =>
        rw [ha, tally_none_stays] at h
        cases h
      | some t2 =>
        rw [ha] at h
        have e := add_some t t2 r.1 r.2 ha
        have hab : Above t.last r.1 := (add_isSome t r.1 r.2).mp (by rw [ha]; rfl)
        obtain ⟨hp, hr⟩ := (ih t2).mp h
        rw [e] at hr
        refine ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
        · intro k hk
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hk
          exact hr r' hr' r.1 rfl
        · intro r' hr' x hx
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact hab x hx
          · exact UInt64.lt_trans (hab x hx) (hr r' hr'' r.1 rfl)
    · rintro ⟨hp, hr⟩
      have hab : Above t.last r.1 := hr r List.mem_cons_self
      obtain ⟨t2, ha⟩ := Option.isSome_iff_exists.mp ((add_isSome t r.1 r.2).mpr hab)
      rw [ha]
      have e := add_some t t2 r.1 r.2 ha
      apply (ih t2).mpr
      rw [List.map_cons, List.pairwise_cons] at hp
      refine ⟨hp.2, ?_⟩
      intro r' hr' x hx
      rw [e] at hx
      cases hx
      exact hp.1 r'.1 (List.mem_map.mpr ⟨r', hr', rfl⟩)

/-- The composition of a list of rows exists exactly when the keys increase strictly, so that
each row is a distinct circumstance or period. -/
theorem tally_isSome_iff (rows : List (UInt64 × Summary)) :
    (tally rows).isSome = true ↔ (rows.map Prod.fst).Pairwise (· < ·) := by
  unfold tally
  rw [show (fun t r => t.bind fun t => t.add r.1 r.2) = tallyStep from rfl, tally_from_some]
  simp [Tally.initial, Above]

/-- The composition holds the union of the rows' summaries: a failure, pending duty, awaited
decision, or uncertain finding of any row stays in it, whatever the rows after it. -/
theorem tally_seen (rows : List (UInt64 × Summary)) (t : Tally) (h : tally rows = some t) :
    t.seen = Summary.union (rows.map Prod.snd) := by
  unfold tally at h
  rw [show (fun t r => t.bind fun t => t.add r.1 r.2) = tallyStep from rfl] at h
  rw [tally_from_seen rows _ t h]
  simp [Tally.initial, Summary.or, Summary.empty]

theorem union_append (xs ys : List Summary) :
    Summary.union (xs ++ ys) = (Summary.union xs).or (Summary.union ys) := by
  induction xs with
  | nil => simp [Summary.union, Summary.or, Summary.empty]
  | cons x xs ih => simp [Summary.union] at ih ⊢; rw [ih, or_assoc']

theorem union_failed (ss : List Summary) :
    (Summary.union ss).failed = true ↔ ∃ s ∈ ss, s.failed = true := by
  induction ss with
  | nil => simp [Summary.union, Summary.empty]
  | cons s ss ih => simp [Summary.union, Summary.or] at ih ⊢; rw [ih]

theorem union_pending (ss : List Summary) :
    (Summary.union ss).pending = true ↔ ∃ s ∈ ss, s.pending = true := by
  induction ss with
  | nil => simp [Summary.union, Summary.empty]
  | cons s ss ih => simp [Summary.union, Summary.or] at ih ⊢; rw [ih]

theorem union_awaiting (ss : List Summary) :
    (Summary.union ss).awaiting = true ↔ ∃ s ∈ ss, s.awaiting = true := by
  induction ss with
  | nil => simp [Summary.union, Summary.empty]
  | cons s ss ih => simp [Summary.union, Summary.or] at ih ⊢; rw [ih]

theorem union_unknown (ss : List Summary) :
    (Summary.union ss).unknown = true ↔ ∃ s ∈ ss, s.unknown = true := by
  induction ss with
  | nil => simp [Summary.union, Summary.empty]
  | cons s ss ih => simp [Summary.union, Summary.or] at ih ⊢; rw [ih]

theorem union_inconsistent (ss : List Summary) :
    (Summary.union ss).inconsistent = true ↔ ∃ s ∈ ss, s.inconsistent = true := by
  induction ss with
  | nil => simp [Summary.union, Summary.empty]
  | cons s ss ih => simp [Summary.union, Summary.or] at ih ⊢; rw [ih]

/-- The summary of an occurrence's assessment kind names a failed assessment or submission. -/
theorem assessment_summary_failed_iff (o : Occurrence) (now : UInt64) :
    (o.assessmentSummary now).failed = true ↔
      o.assessmentFinding now = .failed ∨ o.submissionFinding now = .failed := by
  simp [Occurrence.assessmentSummary, Summary.or, Finding.summary]

/-- A breach of a period stays in the chain's summary whatever the later periods. -/
theorem chain_failed_persists (c : Chain) (key : UInt64) (rs : List Review) (now : UInt64)
    (h : c.seen.failed = true) : (c.run key rs now).seen.failed = true := by
  induction rs generalizing c with
  | nil => exact h
  | cons r rs ih =>
    unfold Chain.run
    simp only [List.foldl]
    exact ih (c.step key r now) (by simp [Chain.step, Summary.or, h])

theorem episode_some (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k) :
    ∃ t0 t1 t2 t3 t4,
      tally (e.occurrences.map fun o => (o.key, o.actionSummary now)) = some t0 ∧
      tally (e.occurrences.map fun o => (o.key, o.assessmentSummary now)) = some t1 ∧
      tally (e.plans.map fun p => (p.key, p.summary now)) = some t2 ∧
      tally (e.periodic.map fun kr => (kr.1, (Chain.initial.run kr.1 kr.2 now).seen)) = some t3 ∧
      tally (e.events.map fun r => (r.key, (r.finding now).summary)) = some t4 ∧
      k = ⟨t0.seen, t1.seen, t2.seen.or e.planLinks,
        t3.seen.or (t4.seen.or ((e.eventLinks now).or e.chainLinks))⟩ := by
  unfold Episode.summary Episode.rows at h
  simp only at h
  split at h
  · rename_i t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
    exact ⟨t0, t1, t2, t3, t4, h0, h1, h2, h3, h4, (Option.some.inj h).symm⟩
  · cases h

/-- An episode's summary exists exactly when the keys of each kind increase strictly. -/
theorem episode_isSome_iff (e : Episode) (now : UInt64) :
    (e.summary now).isSome = true ↔ ∀ rows ∈ e.rows now, (rows.map Prod.fst).Pairwise (· < ·) := by
  unfold Episode.summary
  simp only [Episode.rows, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  rw [← tally_isSome_iff, ← tally_isSome_iff, ← tally_isSome_iff, ← tally_isSome_iff,
    ← tally_isSome_iff]
  split
  · rename_i h0 h1 h2 h3 h4
    simp [h0, h1, h2, h3, h4]
  · rename_i hn
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro a b c d f
    obtain ⟨t0, h0⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨t1, h1⟩ := Option.isSome_iff_exists.mp b
    obtain ⟨t2, h2⟩ := Option.isSome_iff_exists.mp c
    obtain ⟨t3, h3⟩ := Option.isSome_iff_exists.mp d
    obtain ⟨t4, h4⟩ := Option.isSome_iff_exists.mp f
    exact hn t0 t1 t2 t3 t4 h0 h1 h2 h3 h4

/-- The kinds of an episode are the unions of their rows' summaries, with the links: a failure,
pending duty, awaited decision, or uncertain finding of any row stays in its kind, whatever the
other rows. -/
theorem episode_kinds (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k) :
    k.action = Summary.union (e.occurrences.map fun o => o.actionSummary now) ∧
      k.assessment = Summary.union (e.occurrences.map fun o => o.assessmentSummary now) ∧
      k.plan = (Summary.union (e.plans.map fun p => p.summary now)).or e.planLinks ∧
      k.review = (Summary.union (e.periodic.map fun kr =>
          (Chain.initial.run kr.1 kr.2 now).seen)).or
        ((Summary.union (e.events.map fun r => (r.finding now).summary)).or
          ((e.eventLinks now).or e.chainLinks)) := by
  obtain ⟨t0, t1, t2, t3, t4, h0, h1, h2, h3, h4, rfl⟩ := episode_some e now k h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [tally_seen _ _ h0, tally_seen _ _ h1, tally_seen _ _ h2, tally_seen _ _ h3,
      tally_seen _ _ h4, List.map_map] <;> rfl

theorem union_unknown_of (ss : List Summary) (s : Summary) (hs : s ∈ ss) (h : s.unknown = true) :
    (Summary.union ss).unknown = true :=
  (union_unknown ss).mpr ⟨s, hs, h⟩

theorem union_inconsistent_of (ss : List Summary) (s : Summary) (hs : s ∈ ss)
    (h : s.inconsistent = true) : (Summary.union ss).inconsistent = true :=
  (union_inconsistent ss).mpr ⟨s, hs, h⟩

/-- An occurrence whose assessment is required or uncertain and has no plan row leaves the plan
kind unknown. -/
theorem missing_plan_row (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (o : Occurrence) (ho : o ∈ e.occurrences) (hr : o.facts.required ≠ .no)
    (hn : ∀ p ∈ e.plans, p.key ≠ o.key) : k.plan.unknown = true := by
  rw [(episode_kinds e now k h).2.2.1]
  have hf : e.plans.find? (·.key == o.key) = none :=
    List.find?_eq_none.mpr fun p hp => by simpa using hn p hp
  have : e.planLinks.unknown = true := by
    unfold Episode.planLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inl (union_unknown_of _ Summary.unknownOnly (List.mem_map.mpr ⟨o, ho, ?_⟩) rfl)
    simp [hr, hf]
  simp [Summary.or, this]

/-- An occurrence with no event row leaves the review kind unknown. -/
theorem missing_event_row (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (o : Occurrence) (ho : o ∈ e.occurrences) (hn : ∀ r ∈ e.events, r.key ≠ o.key) :
    k.review.unknown = true := by
  rw [(episode_kinds e now k h).2.2.2]
  have hf : e.events.find? (·.key == o.key) = none :=
    List.find?_eq_none.mpr fun r hr => by simpa using hn r hr
  have : (e.eventLinks now).unknown = true := by
    unfold Episode.eventLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inl (union_unknown_of _ Summary.unknownOnly (List.mem_map.mpr ⟨o, ho, ?_⟩) rfl)
    simp [hf]
  simp [Summary.or, this]

/-- An event row whose facts or time disagree with the occurrence, or an occurrence after the
time of evaluation, leaves the review kind inconsistent. -/
theorem event_row_mismatch (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (o : Occurrence) (ho : o ∈ e.occurrences) (r : EventReview)
    (hf : e.events.find? (·.key == o.key) = some r)
    (hm : ¬ (r.facts = o.facts ∧ r.review.start = o.time ∧ o.time ≤ now)) :
    k.review.inconsistent = true := by
  rw [(episode_kinds e now k h).2.2.2]
  have : (e.eventLinks now).inconsistent = true := by
    unfold Episode.eventLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inl (union_inconsistent_of _ Summary.inconsistentOnly
      (List.mem_map.mpr ⟨o, ho, ?_⟩) rfl)
    simp only [hf]
    rw [ite_eq_right hm]
  simp [Summary.or, this]

/-- The caller's evidence of a plan in force is checked against the plan rows: disagreement
leaves the review kind inconsistent, and plan rows that cannot decide leave it unknown or
inconsistent. -/
theorem in_force_link (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (o : Occurrence) (ho : o ∈ e.occurrences) (r : EventReview)
    (hf : e.events.find? (·.key == o.key) = some r)
    (hm : r.facts = o.facts ∧ r.review.start = o.time ∧ o.time ≤ now) :
    ((r.inForce = .yes ∧ e.inForceAt o.time = .no ∨ r.inForce = .no ∧ e.inForceAt o.time = .yes ∨
        (r.inForce = .yes ∨ r.inForce = .no) ∧ e.inForceAt o.time = .inconsistent) →
      k.review.inconsistent = true) ∧
      ((r.inForce = .yes ∨ r.inForce = .no) → e.inForceAt o.time = .unknown →
        k.review.unknown = true) := by
  rw [(episode_kinds e now k h).2.2.2]
  have hl : (e.occurrences.map fun o =>
      match e.events.find? (·.key == o.key) with
      | none => Summary.unknownOnly
      | some r =>
        if r.facts = o.facts ∧ r.review.start = o.time ∧ o.time ≤ now then
          r.inForce.agrees (e.inForceAt o.time)
        else Summary.inconsistentOnly).contains (r.inForce.agrees (e.inForceAt o.time)) = true := by
    apply List.elem_iff.mpr
    exact List.mem_map.mpr ⟨o, ho, by simp only [hf]; rw [ite_eq_left hm]⟩
  have hm' := List.elem_iff.mp hl
  refine ⟨fun hc => ?_, fun hc hu => ?_⟩
  · have hi : (r.inForce.agrees (e.inForceAt o.time)).inconsistent = true := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1 | h1, h2⟩ <;> rw [h1, h2] <;> rfl
    have : (e.eventLinks now).inconsistent = true := by
      unfold Episode.eventLinks
      simp only [Summary.or, Bool.or_eq_true]
      exact .inl (union_inconsistent_of _ _ hm' hi)
    simp [Summary.or, this]
  · have hi : (r.inForce.agrees (e.inForceAt o.time)).unknown = true := by
      rcases hc with h1 | h1 <;> rw [h1, hu] <;> rfl
    have : (e.eventLinks now).unknown = true := by
      unfold Episode.eventLinks
      simp only [Summary.or, Bool.or_eq_true]
      exact .inl (union_unknown_of _ _ hm' hi)
    simp [Summary.or, this]

/-- A plan in force with no chain of review periods leaves the review kind unknown. -/
theorem missing_chain (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (p : Plan) (hp : p ∈ e.plans) (i : UInt64) (hi : p.force = .since i)
    (hn : ∀ kr ∈ e.periodic, kr.1 ≠ p.key) : k.review.unknown = true := by
  rw [(episode_kinds e now k h).2.2.2]
  have hf : e.periodic.find? (·.1 == p.key) = none :=
    List.find?_eq_none.mpr fun kr hr => by simpa using hn kr hr
  have : e.chainLinks.unknown = true := by
    unfold Episode.chainLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inl (union_unknown_of _ Summary.unknownOnly (List.mem_map.mpr ⟨p, hp, ?_⟩) rfl)
    simp [hi, hf]
  simp [Summary.or, this]

/-- A plan whose force is unknown, because its decision or implementation evidence is missing,
leaves the review kind unknown whatever the chains and event rows. -/
theorem unknown_force (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (p : Plan) (hp : p ∈ e.plans) (hf : p.force = .unknown) : k.review.unknown = true := by
  rw [(episode_kinds e now k h).2.2.2]
  have : e.chainLinks.unknown = true := by
    unfold Episode.chainLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inl (union_unknown_of _ Summary.unknownOnly (List.mem_map.mpr ⟨p, hp, ?_⟩) rfl)
    simp [hf]
  simp [Summary.or, this]

/-- A plan whose force is inconsistent, because its decision or implementation evidence is
contradictory, leaves the review kind inconsistent. -/
theorem inconsistent_force (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (p : Plan) (hp : p ∈ e.plans) (hf : p.force = .inconsistent) :
    k.review.inconsistent = true := by
  rw [(episode_kinds e now k h).2.2.2]
  have : e.chainLinks.inconsistent = true := by
    unfold Episode.chainLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inl (union_inconsistent_of _ Summary.inconsistentOnly
      (List.mem_map.mpr ⟨p, hp, ?_⟩) rfl)
    simp [hf]
  simp [Summary.or, this]

/-- A chain that starts away from the plan's implementation leaves the review kind
inconsistent, and a chain whose last period's review counted lacks the next period and leaves it
unknown. -/
theorem chain_bounds (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (p : Plan) (hp : p ∈ e.plans) (i : UInt64) (hi : p.force = .since i)
    (rs : List Review) (hf : e.periodic.find? (·.1 == p.key) = some (p.key, rs))
    (r0 rl : Review) (h0 : rs.head? = some r0) (hl : rs.getLast? = some rl) :
    (r0.start ≠ i → k.review.inconsistent = true) ∧
      (r0.start = i → (rl.due.counted (rl.quality p.key)).isSome = true →
        k.review.unknown = true) := by
  rw [(episode_kinds e now k h).2.2.2]
  refine ⟨fun hs => ?_, fun hs hd => ?_⟩
  · have : e.chainLinks.inconsistent = true := by
      unfold Episode.chainLinks
      simp only [Summary.or, Bool.or_eq_true]
      refine .inl (union_inconsistent_of _ Summary.inconsistentOnly
        (List.mem_map.mpr ⟨p, hp, ?_⟩) rfl)
      simp [hi, hf, h0, hl, hs]
    simp [Summary.or, this]
  · have : e.chainLinks.unknown = true := by
      unfold Episode.chainLinks
      simp only [Summary.or, Bool.or_eq_true]
      refine .inl (union_unknown_of _ Summary.unknownOnly (List.mem_map.mpr ⟨p, hp, ?_⟩) rfl)
      simp [hi, hf, h0, hl, hs, hd]
    simp [Summary.or, this]

/-- A plan row whose copy of the assessment's submission differs from the occurrence's leaves the
plan kind inconsistent. -/
theorem plan_row_mismatch (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (o : Occurrence) (ho : o ∈ e.occurrences) (hr : o.facts.required ≠ .no) (p : Plan)
    (hf : e.plans.find? (·.key == o.key) = some p)
    (hm : p.assessed ≠ o.assessment.submission.act) : k.plan.inconsistent = true := by
  rw [(episode_kinds e now k h).2.2.1]
  have : e.planLinks.inconsistent = true := by
    unfold Episode.planLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inl (union_inconsistent_of _ Summary.inconsistentOnly
      (List.mem_map.mpr ⟨o, ho, ?_⟩) rfl)
    simp [hr, hf, hm]
  simp [Summary.or, this]

/-- A plan row for a key whose occurrence requires no assessment, or for no occurrence, leaves the
plan kind inconsistent. -/
theorem extra_plan_row (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (p : Plan) (hp : p ∈ e.plans)
    (hn : ∀ o ∈ e.occurrences, o.key = p.key → o.facts.required = .no) :
    k.plan.inconsistent = true := by
  rw [(episode_kinds e now k h).2.2.1]
  have hany : (e.occurrences.any fun o => o.key == p.key && o.facts.required != .no) = false := by
    simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and,
      Decidable.not_not]
    exact hn
  have : e.planLinks.inconsistent = true := by
    unfold Episode.planLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inr (union_inconsistent_of _ Summary.inconsistentOnly
      (List.mem_map.mpr ⟨p, hp, ?_⟩) rfl)
    simp [hany]
  simp [Summary.or, this]

/-- An event row for no occurrence leaves the review kind inconsistent. -/
theorem extra_event_row (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (r : EventReview) (hr : r ∈ e.events) (hn : ∀ o ∈ e.occurrences, o.key ≠ r.key) :
    k.review.inconsistent = true := by
  rw [(episode_kinds e now k h).2.2.2]
  have hany : (e.occurrences.any (·.key == r.key)) = false := by
    simpa using hn
  have : (e.eventLinks now).inconsistent = true := by
    unfold Episode.eventLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inr (union_inconsistent_of _ Summary.inconsistentOnly
      (List.mem_map.mpr ⟨r, hr, ?_⟩) rfl)
    simp [hany]
  simp [Summary.or, this]

/-- A chain for a plan that is never in force, or for no plan, leaves the review kind
inconsistent. -/
theorem extra_chain (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k)
    (kr : UInt64 × List Review) (hk : kr ∈ e.periodic)
    (hn : ∀ p ∈ e.plans, p.key = kr.1 → p.force = .never) : k.review.inconsistent = true := by
  rw [(episode_kinds e now k h).2.2.2]
  have hany : (e.plans.any fun p => p.key == kr.1 && p.force != .never) = false := by
    simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and,
      Decidable.not_not]
    exact hn
  have : e.chainLinks.inconsistent = true := by
    unfold Episode.chainLinks
    simp only [Summary.or, Bool.or_eq_true]
    refine .inr (union_inconsistent_of _ Summary.inconsistentOnly
      (List.mem_map.mpr ⟨kr, hk, ?_⟩) rfl)
    simp [hany]
  simp [Summary.or, this]

/-- A failure of any row of an episode stays in its kind of the episode's summary. -/
theorem failure_kept (e : Episode) (now : UInt64) (k : Kinds) (h : e.summary now = some k) :
    (∀ o ∈ e.occurrences, o.actionFinding now = .failed → k.action.failed = true) ∧
      (∀ o ∈ e.occurrences, o.assessmentFinding now = .failed → k.assessment.failed = true) ∧
      (∀ p ∈ e.plans, (p.summary now).failed = true → k.plan.failed = true) ∧
      (∀ r ∈ e.events, r.finding now = .failed → k.review.failed = true) := by
  obtain ⟨ha, hb, hc, hd⟩ := episode_kinds e now k h
  refine ⟨fun o ho hf => ?_, fun o ho hf => ?_, fun p hp hf => ?_, fun r hr hf => ?_⟩
  · rw [ha, union_failed]
    exact ⟨_, List.mem_map.mpr ⟨o, ho, rfl⟩, by simp [Occurrence.actionSummary, hf,
      Finding.summary]⟩
  · rw [hb, union_failed]
    exact ⟨_, List.mem_map.mpr ⟨o, ho, rfl⟩, by simp [Occurrence.assessmentSummary, hf,
      Finding.summary, Summary.or]⟩
  · rw [hc]
    simp only [Summary.or, Bool.or_eq_true]
    exact .inl ((union_failed _).mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hf⟩)
  · rw [hd]
    simp only [Summary.or, Bool.or_eq_true]
    exact .inr (.inl ((union_failed _).mpr
      ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [hf, Finding.summary]⟩))

end Demos.ATC.Wildlife
