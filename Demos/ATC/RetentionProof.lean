module

public import Demos.ATC.Retention

@[expose] public section

/-! The retention row on words returns the specification's findings and disposition for the
words of every canonical row, and 0 and 0 for every other ten words. -/

namespace Demos.ATC.Retention

/-! Clocks. -/

/-- The code of one clock against a term, from the specification's predicates. -/
def clockCode (c : Clock) (t : Nat) : UInt64 :=
  if c = .inconsistent then 3 else if c.Runs t then 1 else if c = .unknown then 2 else 0

theorem against_clock (c : Clock) (t : UInt64) :
    against c.status c.count t = clockCode c t.toNat := by
  cases c with
  | unknown => rfl
  | running => rfl
  | inconsistent => rfl
  | elapsed n =>
    by_cases h : n < t
    · have h' : n.toNat < t.toNat := UInt64.lt_iff_toNat_lt.mp h
      simp [against, Clock.status, Clock.count, clockCode, Clock.Runs, h, h']
    · have h' : ¬ n.toNat < t.toNat := fun e => h (UInt64.lt_iff_toNat_lt.mpr e)
      simp [against, Clock.status, Clock.count, clockCode, Clock.Runs, h, h']

/-- The code of the clocks of a rule against their terms. -/
def statusOf (l : List (Clock × Nat)) : UInt64 :=
  if ∃ c ∈ l, c.1 = .inconsistent then 3
  else if ∃ c ∈ l, c.1.Runs c.2 then 1
  else if ∃ c ∈ l, c.1 = .unknown then 2
  else 0

theorem statusOf_nil : statusOf [] = 0 := by
  simp [statusOf]

theorem runs_unknown (t : Nat) : Clock.unknown.Runs t ↔ False := Iff.rfl
theorem runs_running (t : Nat) : Clock.running.Runs t ↔ True := Iff.rfl
theorem runs_elapsed (n : UInt64) (t : Nat) : (Clock.elapsed n).Runs t ↔ n.toNat < t := Iff.rfl

theorem statusOf_cons (c : Clock) (t : Nat) (l : List (Clock × Nat)) :
    statusOf ((c, t) :: l) = both (clockCode c t) (statusOf l) := by
  unfold statusOf clockCode both
  simp only [List.mem_cons, exists_eq_or_imp]
  by_cases li : ∃ x ∈ l, x.1 = .inconsistent <;> by_cases lr : ∃ x ∈ l, x.1.Runs x.2 <;>
    by_cases lu : ∃ x ∈ l, x.1 = .unknown <;> cases c
  all_goals first
    | simp [li, lr, lu, runs_unknown, runs_running]; done
    | rename_i n
      by_cases h : n.toNat < t <;> simp [li, lr, lu, runs_elapsed, h]

theorem both_zero (c : Clock) (t : Nat) : both (clockCode c t) 0 = clockCode c t := by
  unfold clockCode
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem statusOf_one (c : Clock) (t : Nat) : statusOf [(c, t)] = clockCode c t := by
  rw [statusOf_cons, statusOf_nil, both_zero]

/-- The finding of a term from the code of its clocks. -/
theorem term_status (r : Row) (rule : Rule) :
    term (statusOf (clocks r rule)) r.held.code = (termFinding r rule).code := by
  unfold statusOf termFinding Contradicted Running Unestablished
  by_cases i : ∃ c ∈ clocks r rule, c.1 = .inconsistent
  · simp [i, term, Finding.code]
  · by_cases u : ∃ c ∈ clocks r rule, c.1.Runs c.2
    · simp only [i, u, ite_false, ite_true]
      cases r.held <;> rfl
    · by_cases n : ∃ c ∈ clocks r rule, c.1 = .unknown
      · simp [i, u, n, term, Finding.code]
      · simp [i, u, n, term, Finding.code]

/-! Facts and applicability. -/

theorem bits_and (f : Facts) :
    (f.bits &&& 3 != 0) = (f.aircraft || f.vehicle) ∧ (f.bits &&& 8 != 0) = f.recent ∧
      (f.bits &&& 7 != 0) = (f.aircraft || f.vehicle || f.pedestrian) ∧
      (f.bits &&& 16 != 0) = f.mitigations := by
  obtain ⟨a, v, p, n, m⟩ := f
  cases a <;> cases v <;> cases p <;> cases n <;> cases m <;> decide

theorem general_iff (r : Row) : general r.kind.code r.facts.bits = true ↔ Applies r .general := by
  obtain ⟨g, -, -, -⟩ := bits_and r.facts
  unfold general Applies
  rw [g]
  cases r.kind <;> simp [Kind.code]

theorem training_iff (r : Row) :
    training r.kind.code r.facts.bits = true ↔ Applies r .trainingTerm := by
  obtain ⟨-, n, -, -⟩ := bits_and r.facts
  unfold training Applies
  rw [n]
  cases r.kind <;> simp [Kind.code]

theorem reported_iff (r : Row) :
    reported r.kind.code r.facts.bits = true ↔ Applies r .incidentContent := by
  obtain ⟨-, -, p, -⟩ := bits_and r.facts
  unfold reported Applies
  rw [p]
  cases r.kind <;> simp [Kind.code, Bool.or_assoc]

theorem incident_iff (r : Row) :
    incident r.kind.code r.facts.bits = true ↔ Applies r .incidentTerm := by
  obtain ⟨-, n, p, -⟩ := bits_and r.facts
  unfold incident reported Applies
  rw [n, p]
  cases r.kind <;> simp [Kind.code, Bool.or_assoc]

theorem mitigated_iff (r : Row) :
    mitigated r.kind.code r.facts.bits = true ↔ r.kind = .risk ∧ r.facts.mitigations = true := by
  obtain ⟨-, -, -, m⟩ := bits_and r.facts
  unfold mitigated
  rw [m]
  cases r.kind <;> simp [Kind.code]

theorem classMonths_code (k : Kind) : (classMonths k.code).toNat = k.months := by
  cases k <;> rfl

/-! The findings of a row. -/

theorem classFinding_eq (r : Row) :
    classFinding r.kind.code r.facts.bits r.held.code r.primary.status r.primary.count
      r.secondary.status r.secondary.count = (finding r .general).code := by
  unfold classFinding finding
  by_cases a : Applies r .general
  · rw [(general_iff r).mpr a, ite_eq_left a]
    simp only [ite_true]
    rw [← term_status r .general]
    congr 1
    simp only [clocks]
    rw [against_clock, classMonths_code]
    by_cases m : r.kind = .risk ∧ r.facts.mitigations = true
    · rw [(mitigated_iff r).mpr m, ite_eq_left m, against_clock, statusOf_cons, statusOf_one]
      rfl
    · have m' : mitigated r.kind.code r.facts.bits = false := by
        cases e : mitigated r.kind.code r.facts.bits
        · rfl
        · exact absurd ((mitigated_iff r).mp e) m
      rw [m', ite_eq_right m, statusOf_one]
      simp only [Bool.false_eq_true, ite_false]
      exact both_zero _ _
  · have g : general r.kind.code r.facts.bits = false := by
      cases e : general r.kind.code r.facts.bits
      · rfl
      · exact absurd ((general_iff r).mp e) a
    rw [g, ite_eq_right a]
    rfl

theorem contains_code (e : Evidence) : contains e.code = e.contains.code := by
  cases e <;> rfl

theorem asked_code (q : Request) : asked q.code = q.finding.code := by
  cases q <;> rfl

theorem trainingContent_eq (r : Row) :
    (if training r.kind.code r.facts.bits then contains r.content.code else 0) =
      (finding r .trainingContent).code := by
  unfold finding
  by_cases a : Applies r .trainingContent
  · rw [(training_iff r).mpr a, ite_eq_left a, contains_code]
    rfl
  · have t : training r.kind.code r.facts.bits = false := by
      cases e : training r.kind.code r.facts.bits
      · rfl
      · exact absurd ((training_iff r).mp e) a
    rw [t, ite_eq_right a]
    rfl

theorem trainingTerm_eq (r : Row) :
    (if training r.kind.code r.facts.bits then
        term (against r.secondary.status r.secondary.count 24) r.held.code else 0) =
      (finding r .trainingTerm).code := by
  unfold finding
  by_cases a : Applies r .trainingTerm
  · rw [(training_iff r).mpr a, ite_eq_left a, against_clock, ← statusOf_one]
    exact term_status r .trainingTerm
  · have t : training r.kind.code r.facts.bits = false := by
      cases e : training r.kind.code r.facts.bits
      · rfl
      · exact absurd ((training_iff r).mp e) a
    rw [t, ite_eq_right a]
    rfl

theorem incidentContent_eq (r : Row) :
    (if reported r.kind.code r.facts.bits then contains r.content.code else 0) =
      (finding r .incidentContent).code := by
  unfold finding
  by_cases a : Applies r .incidentContent
  · rw [(reported_iff r).mpr a, ite_eq_left a, contains_code]
    rfl
  · have t : reported r.kind.code r.facts.bits = false := by
      cases e : reported r.kind.code r.facts.bits
      · rfl
      · exact absurd ((reported_iff r).mp e) a
    rw [t, ite_eq_right a]
    rfl

theorem incidentTerm_eq (r : Row) :
    (if incident r.kind.code r.facts.bits then
        term (against r.secondary.status r.secondary.count 12) r.held.code else 0) =
      (finding r .incidentTerm).code := by
  unfold finding
  by_cases a : Applies r .incidentTerm
  · rw [(incident_iff r).mpr a, ite_eq_left a, against_clock, ← statusOf_one]
    exact term_status r .incidentTerm
  · have t : incident r.kind.code r.facts.bits = false := by
      cases e : incident r.kind.code r.facts.bits
      · rfl
      · exact absurd ((incident_iff r).mp e) a
    rw [t, ite_eq_right a]
    rfl

theorem furnish_eq (r : Row) : asked r.request.code = (finding r .furnish).code := by
  unfold finding
  by_cases a : Applies r .furnish
  · rw [ite_eq_left a, asked_code]
  · rw [ite_eq_right a]
    have : r.request = .absent := Decidable.not_not.mp a
    rw [this]
    rfl

/-! The disposition. -/

theorem clockCode_one (c : Clock) (t : Nat) : clockCode c t = 1 ↔ c.Runs t := by
  cases c with
  | elapsed n => by_cases h : n.toNat < t <;> simp [clockCode, Clock.Runs, h]
  | _ => simp [clockCode, Clock.Runs]

theorem clockCode_three (c : Clock) (t : Nat) : clockCode c t = 3 ↔ c = .inconsistent := by
  cases c with
  | elapsed n => by_cases h : n.toNat < t <;> simp [clockCode, Clock.Runs, h]
  | _ => simp [clockCode, Clock.Runs]

theorem statusOf_two (l : List (Clock × Nat)) :
    statusOf l = 2 ↔ ¬ (∃ c ∈ l, c.1 = .inconsistent) ∧ ¬ (∃ c ∈ l, c.1.Runs c.2) ∧
      ∃ c ∈ l, c.1 = .unknown := by
  unfold statusOf
  by_cases i : ∃ c ∈ l, c.1 = .inconsistent
  · simp [i]
  · by_cases u : ∃ c ∈ l, c.1.Runs c.2
    · simp [i, u]
    · by_cases n : ∃ c ∈ l, c.1 = .unknown <;> simp [i, u, n]

/-- The code of the class rule's clocks. -/
theorem general_status (r : Row) :
    both (against r.primary.status r.primary.count (classMonths r.kind.code))
        (if mitigated r.kind.code r.facts.bits then
          against r.secondary.status r.secondary.count 12 else 0) =
      statusOf (clocks r .general) := by
  simp only [clocks]
  rw [against_clock, classMonths_code]
  by_cases m : r.kind = .risk ∧ r.facts.mitigations = true
  · rw [(mitigated_iff r).mpr m, ite_eq_left m, against_clock, statusOf_cons, statusOf_one]
    rfl
  · have m' : mitigated r.kind.code r.facts.bits = false := by
      cases e : mitigated r.kind.code r.facts.bits
      · rfl
      · exact absurd ((mitigated_iff r).mp e) m
    rw [m', ite_eq_right m, statusOf_one]
    simp only [Bool.false_eq_true, ite_false]
    exact both_zero _ _

/-- The class rule's clocks: one runs, one is contradictory, or the term is undetermined. -/
theorem general_flags (r : Row) :
    ((against r.primary.status r.primary.count (classMonths r.kind.code) == 1 ||
        (if mitigated r.kind.code r.facts.bits then
          against r.secondary.status r.secondary.count 12 else 0) == 1) = true ↔
      Running r .general) ∧
    ((against r.primary.status r.primary.count (classMonths r.kind.code) == 3 ||
        (if mitigated r.kind.code r.facts.bits then
          against r.secondary.status r.secondary.count 12 else 0) == 3) = true ↔
      Contradicted r .general) ∧
    ((both (against r.primary.status r.primary.count (classMonths r.kind.code))
        (if mitigated r.kind.code r.facts.bits then
          against r.secondary.status r.secondary.count 12 else 0) == 2) = true ↔
      ¬ Contradicted r .general ∧ ¬ Running r .general ∧ Unestablished r .general) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Running clocks
    rw [against_clock, classMonths_code]
    by_cases m : r.kind = .risk ∧ r.facts.mitigations = true
    · rw [(mitigated_iff r).mpr m, ite_eq_left m, against_clock]
      simp [clockCode_one]
    · have m' : mitigated r.kind.code r.facts.bits = false := by
        cases e : mitigated r.kind.code r.facts.bits
        · rfl
        · exact absurd ((mitigated_iff r).mp e) m
      rw [m', ite_eq_right m]
      simp [clockCode_one]
  · unfold Contradicted clocks
    rw [against_clock, classMonths_code]
    by_cases m : r.kind = .risk ∧ r.facts.mitigations = true
    · rw [(mitigated_iff r).mpr m, ite_eq_left m, against_clock]
      simp [clockCode_three]
    · have m' : mitigated r.kind.code r.facts.bits = false := by
        cases e : mitigated r.kind.code r.facts.bits
        · rfl
        · exact absurd ((mitigated_iff r).mp e) m
      rw [m', ite_eq_right m]
      simp [clockCode_three]
  · rw [general_status, beq_iff_eq, statusOf_two]
    rfl

/-- A rule with one clock: it runs, it is contradictory, or the term is undetermined. -/
theorem single_flags (r : Row) (rule : Rule) (c : Clock) (t : UInt64)
    (e : clocks r rule = [(c, t.toNat)]) :
    ((against c.status c.count t == 1) = true ↔ Running r rule) ∧
      ((against c.status c.count t == 3) = true ↔ Contradicted r rule) ∧
      ((against c.status c.count t == 2) = true ↔
        ¬ Contradicted r rule ∧ ¬ Running r rule ∧ Unestablished r rule) := by
  unfold Running Contradicted Unestablished
  rw [e, against_clock]
  refine ⟨?_, ?_, ?_⟩
  · simp [clockCode_one]
  · simp [clockCode_three]
  · rw [beq_iff_eq, ← statusOf_one, statusOf_two]

theorem disposition_eq (r : Row) :
    disposition
        (general r.kind.code r.facts.bits &&
            (against r.primary.status r.primary.count (classMonths r.kind.code) == 1 ||
              (if mitigated r.kind.code r.facts.bits then
                against r.secondary.status r.secondary.count 12 else 0) == 1) ||
          training r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 24 == 1 ||
          incident r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 12 == 1 ||
          r.inventory.code == 2)
        (general r.kind.code r.facts.bits &&
            both (against r.primary.status r.primary.count (classMonths r.kind.code))
              (if mitigated r.kind.code r.facts.bits then
                against r.secondary.status r.secondary.count 12 else 0) == 2 ||
          training r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 24 == 2 ||
          incident r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 12 == 2)
        (general r.kind.code r.facts.bits &&
            (against r.primary.status r.primary.count (classMonths r.kind.code) == 3 ||
              (if mitigated r.kind.code r.facts.bits then
                against r.secondary.status r.secondary.count 12 else 0) == 3) ||
          training r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 24 == 3 ||
          incident r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 12 == 3)
        (r.inventory.code == 0) = r.disposition := by
  obtain ⟨gr, gc, gu⟩ := general_flags r
  obtain ⟨tr, tc, tu⟩ := single_flags r .trainingTerm r.secondary 24 rfl
  obtain ⟨ir, ic, iu⟩ := single_flags r .incidentTerm r.secondary 12 rfl
  have v2 : (r.inventory.code == 2) = true ↔ r.inventory = .other := by
    cases r.inventory <;> simp [Inventory.code]
  have v0 : (r.inventory.code == 0) = true ↔ r.inventory = .incomplete := by
    cases r.inventory <;> simp [Inventory.code]
  have retain : (general r.kind.code r.facts.bits &&
            (against r.primary.status r.primary.count (classMonths r.kind.code) == 1 ||
              (if mitigated r.kind.code r.facts.bits then
                against r.secondary.status r.secondary.count 12 else 0) == 1) ||
          training r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 24 == 1 ||
          incident r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 12 == 1 ||
          r.inventory.code == 2) = decide (Retain r) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold Retain termRules
    simp only [Bool.or_eq_true, Bool.and_eq_true, general_iff, training_iff, incident_iff, gr,
      tr, ir, v2, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      or_assoc]
  have unknown : (general r.kind.code r.facts.bits &&
            both (against r.primary.status r.primary.count (classMonths r.kind.code))
              (if mitigated r.kind.code r.facts.bits then
                against r.secondary.status r.secondary.count 12 else 0) == 2 ||
          training r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 24 == 2 ||
          incident r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 12 == 2) = decide (Undetermined r) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold Undetermined termRules
    simp only [Bool.or_eq_true, Bool.and_eq_true, general_iff, training_iff, incident_iff, gu,
      tu, iu, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      or_assoc]
  have contra : (general r.kind.code r.facts.bits &&
            (against r.primary.status r.primary.count (classMonths r.kind.code) == 3 ||
              (if mitigated r.kind.code r.facts.bits then
                against r.secondary.status r.secondary.count 12 else 0) == 3) ||
          training r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 24 == 3 ||
          incident r.kind.code r.facts.bits &&
            against r.secondary.status r.secondary.count 12 == 3) =
      decide (Contradictory r) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    unfold Contradictory termRules
    simp only [Bool.or_eq_true, Bool.and_eq_true, general_iff, training_iff, incident_iff, gc,
      tc, ic, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      or_assoc]
  have incomplete : (r.inventory.code == 0) = decide (Incomplete r) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, v0]
    rfl
  rw [retain, unknown, contra, incomplete]
  unfold disposition Row.disposition TermsEnded
  by_cases a : Retain r <;> by_cases b : Undetermined r <;> by_cases c : Contradictory r <;>
    by_cases d : Incomplete r <;> simp [a, b, c, d]

/-! Well-formed words. -/

theorem bits_le (f : Facts) : f.bits ≤ 31 := by
  obtain ⟨a, v, p, n, m⟩ := f
  cases a <;> cases v <;> cases p <;> cases n <;> cases m <;> decide

theorem allowed_iff (k : Kind) (f : Facts) :
    (f.bits &&& allowed k.code == f.bits) = true ↔
      ((f.aircraft = true ∨ f.vehicle = true ∨ f.pedestrian = true) → k = .incident) ∧
      (f.recent = true → k = .access ∨ k = .incident) ∧ (f.mitigations = true → k = .risk) := by
  obtain ⟨a, v, p, n, m⟩ := f
  cases k <;> cases a <;> cases v <;> cases p <;> cases n <;> cases m <;> decide

theorem wellFormed_row (r : Row) (h : r.Canonical) :
    wellFormed r.kind.code r.facts.bits r.held.code r.content.code r.primary.status
      r.primary.count r.secondary.status r.secondary.count r.request.code
      r.inventory.code = true := by
  have k1 : decide (1 ≤ r.kind.code) = true := by cases r.kind <;> rfl
  have k2 : decide (r.kind.code ≤ 10) = true := by cases r.kind <;> rfl
  have f1 : decide (r.facts.bits ≤ 31) = true := decide_eq_true (bits_le _)
  have f2 : (r.facts.bits &&& allowed r.kind.code == r.facts.bits) = true :=
    (allowed_iff _ _).mpr ⟨h.parties, h.recent, h.mitigations⟩
  have he : decide (r.held.code ≤ 3) = true := by cases r.held <;> rfl
  have ce : decide (r.content.code ≤ 3) = true := by cases r.content <;> rfl
  have cc : (training r.kind.code r.facts.bits || reported r.kind.code r.facts.bits ||
      r.content.code == 0) = true := by
    by_cases t : Applies r .trainingTerm
    · simp [(training_iff r).mpr t]
    · by_cases i : Applies r .incidentContent
      · simp [(reported_iff r).mpr i]
      · rw [h.content t i]
        simp [Evidence.code]
  have p1 : decide (r.primary.status ≤ 3) = true := by cases r.primary <;> rfl
  have p2 : (r.primary.status == 2 || r.primary.count == 0) = true := by
    cases r.primary <;> rfl
  have p3 : (general r.kind.code r.facts.bits ||
      (r.primary.status == 0 && r.primary.count == 0)) = true := by
    by_cases g : Applies r .general
    · simp [(general_iff r).mpr g]
    · rw [h.primary g]
      simp [Clock.status, Clock.count]
  have s1 : decide (r.secondary.status ≤ 3) = true := by cases r.secondary <;> rfl
  have s2 : (r.secondary.status == 2 || r.secondary.count == 0) = true := by
    cases r.secondary <;> rfl
  have s3 : (training r.kind.code r.facts.bits || incident r.kind.code r.facts.bits ||
      mitigated r.kind.code r.facts.bits ||
      (r.secondary.status == 0 && r.secondary.count == 0)) = true := by
    by_cases t : Applies r .trainingTerm
    · simp [(training_iff r).mpr t]
    · by_cases i : Applies r .incidentTerm
      · simp [(incident_iff r).mpr i]
      · by_cases m : r.kind = .risk ∧ r.facts.mitigations = true
        · simp [(mitigated_iff r).mpr m]
        · rw [h.secondary t i m]
          simp [Clock.status, Clock.count]
  have q : decide (r.request.code ≤ 5) = true := by cases r.request <;> rfl
  have v : decide (r.inventory.code ≤ 2) = true := by cases r.inventory <;> rfl
  unfold wellFormed
  simp only [k1, k2, f1, f2, he, ce, cc, p1, p2, p3, s1, s2, s3, q, v, Bool.and_self]

/-- The call on the words of a canonical row returns the specification's findings and
disposition. -/
theorem call_eq (r : Row) (h : r.Canonical) : r.call = (r.findings, r.disposition) := by
  unfold Row.call retention
  simp only [wellFormed_row r h, ↓reduceIte]
  rw [classFinding_eq, trainingContent_eq, trainingTerm_eq, incidentContent_eq, incidentTerm_eq,
    furnish_eq, disposition_eq]
  rfl

/-! Decoding well-formed words. -/

def kindOf (w : UInt64) : Kind :=
  if w == 1 then .personnel else if w == 2 then .rescue else if w == 3 then .fuelInspection
  else if w == 4 then .fuelTraining else if w == 5 then .selfInspection
  else if w == 6 then .access else if w == 7 then .incident else if w == 8 then .condition
  else if w == 9 then .risk else .communication

def factsOf (w : UInt64) : Facts :=
  ⟨w &&& 1 != 0, w &&& 2 != 0, w &&& 4 != 0, w &&& 8 != 0, w &&& 16 != 0⟩

def evidenceOf (w : UInt64) : Evidence :=
  if w == 0 then .unknown else if w == 1 then .yes else if w == 2 then .no else .inconsistent

def clockOf (s c : UInt64) : Clock :=
  if s == 0 then .unknown else if s == 1 then .running else if s == 2 then .elapsed c
  else .inconsistent

def requestOf (w : UInt64) : Request :=
  if w == 0 then .absent else if w == 1 then .outstanding else if w == 2 then .furnished
  else if w == 3 then .refused else if w == 4 then .unknown else .inconsistent

def inventoryOf (w : UInt64) : Inventory :=
  if w == 0 then .incomplete else if w == 1 then .complete else .other

def rowOf (k f h c p pc s sc q v : UInt64) : Row :=
  ⟨kindOf k, factsOf f, evidenceOf h, evidenceOf c, clockOf p pc, clockOf s sc, requestOf q,
    inventoryOf v⟩

theorem below {n : Nat} {P : UInt64 → Prop} (all : ∀ m, m < n → P (UInt64.ofNat m)) {w : UInt64}
    (h : w.toNat < n) : P w := by
  have e := all w.toNat h
  rwa [UInt64.ofNat_toNat] at e

theorem toNat_lt {w b : UInt64} (h : w ≤ b) : w.toNat < b.toNat + 1 :=
  Nat.lt_succ_of_le (UInt64.le_iff_toNat_le.mp h)

theorem kindOf_code {w : UInt64} (h1 : 1 ≤ w) (h2 : w ≤ 10) : (kindOf w).code = w :=
  below (P := fun w => 1 ≤ w → (kindOf w).code = w) (n := 11) (by decide +kernel)
    (toNat_lt h2) h1

theorem factsOf_bits {w : UInt64} (h : w ≤ 31) : (factsOf w).bits = w :=
  below (P := fun w => (factsOf w).bits = w) (n := 32) (by decide +kernel) (toNat_lt h)

theorem evidenceOf_code {w : UInt64} (h : w ≤ 3) : (evidenceOf w).code = w :=
  below (P := fun w => (evidenceOf w).code = w) (n := 4) (by decide +kernel) (toNat_lt h)

theorem requestOf_code {w : UInt64} (h : w ≤ 5) : (requestOf w).code = w :=
  below (P := fun w => (requestOf w).code = w) (n := 6) (by decide +kernel) (toNat_lt h)

theorem inventoryOf_code {w : UInt64} (h : w ≤ 2) : (inventoryOf w).code = w :=
  below (P := fun w => (inventoryOf w).code = w) (n := 3) (by decide +kernel) (toNat_lt h)

theorem four_cases {w : UInt64} (h : w ≤ 3) : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 :=
  below (P := fun w => w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) (n := 4) (by decide +kernel) (toNat_lt h)

theorem clockOf_words {s c : UInt64} (h : s ≤ 3) (z : (s == 2 || c == 0) = true) :
    (clockOf s c).status = s ∧ (clockOf s c).count = c := by
  rcases four_cases h with rfl | rfl | rfl | rfl
  · simp at z
    subst z
    exact ⟨rfl, rfl⟩
  · simp at z
    subst z
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp at z
    subst z
    exact ⟨rfl, rfl⟩

/-- Well-formed words are the words of a canonical row. -/
theorem wellFormed_words {k f h c p pc s sc q v : UInt64}
    (w : wellFormed k f h c p pc s sc q v = true) :
    (rowOf k f h c p pc s sc q v).Canonical ∧
      (rowOf k f h c p pc s sc q v).words = [k, f, h, c, p, pc, s, sc, q, v] := by
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at w
  obtain ⟨k1, k2, f1, f2, h1, c1, cc, p1, p2, p3, s1, s2, s3, q1, v1⟩ := w
  have ek := kindOf_code k1 k2
  have ef := factsOf_bits f1
  obtain ⟨ep, epc⟩ := clockOf_words p1 p2
  obtain ⟨es, esc⟩ := clockOf_words s1 s2
  let r := rowOf k f h c p pc s sc q v
  have rk : r.kind.code = k := ek
  have rf : r.facts.bits = f := ef
  have gi := general_iff r
  have ti := training_iff r
  have ri := reported_iff r
  have ii := incident_iff r
  have mi := mitigated_iff r
  rw [rk, rf] at gi ti ri ii mi
  rw [← rk, ← rf] at f2
  have facts := (allowed_iff r.kind r.facts).mp f2
  refine ⟨⟨facts.1, facts.2.1, facts.2.2, fun nt ni => ?_, fun ng => ?_, fun nt ni nm => ?_⟩, ?_⟩
  · have t : training k f = false := by
      cases e : training k f
      · rfl
      · exact absurd (ti.mp e) nt
    have i : reported k f = false := by
      cases e : reported k f
      · rfl
      · exact absurd (ri.mp e) ni
    rw [t, i] at cc
    simp only [Bool.false_or, beq_iff_eq] at cc
    show evidenceOf c = .unknown
    rw [cc]
    rfl
  · have g : general k f = false := by
      cases e : general k f
      · rfl
      · exact absurd (gi.mp e) ng
    rw [g] at p3
    simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq] at p3
    show clockOf p pc = .unknown
    rw [p3.1]
    rfl
  · have t : training k f = false := by
      cases e : training k f
      · rfl
      · exact absurd (ti.mp e) nt
    have i : incident k f = false := by
      cases e : incident k f
      · rfl
      · exact absurd (ii.mp e) ni
    have m : mitigated k f = false := by
      cases e : mitigated k f
      · rfl
      · exact absurd (mi.mp e) nm
    rw [t, i, m] at s3
    simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq] at s3
    show clockOf s sc = .unknown
    rw [s3.1]
    rfl
  · simp only [Row.words, rowOf]
    rw [kindOf_code k1 k2, factsOf_bits f1, evidenceOf_code h1, evidenceOf_code c1, ep, epc, es,
      esc, requestOf_code q1, inventoryOf_code v1]

theorem words_inj {r : Row} {k f h c p pc s sc q v : UInt64}
    (e : r.words = [k, f, h, c, p, pc, s, sc, q, v]) :
    r.kind.code = k ∧ r.facts.bits = f ∧ r.held.code = h ∧ r.content.code = c ∧
      r.primary.status = p ∧ r.primary.count = pc ∧ r.secondary.status = s ∧
      r.secondary.count = sc ∧ r.request.code = q ∧ r.inventory.code = v := by
  simpa [Row.words] using e

/-- Every ten words.  They are well formed exactly when they are the words of a canonical row.
Malformed words give 0 and 0, and the words of a canonical row give the specification's findings
word and disposition word. -/
theorem retention_words (k f h c p pc s sc q v : UInt64) :
    (wellFormed k f h c p pc s sc q v = true ↔
      ∃ r : Row, r.Canonical ∧ r.words = [k, f, h, c, p, pc, s, sc, q, v]) ∧
    (wellFormed k f h c p pc s sc q v = false → retention k f h c p pc s sc q v = (0, 0)) ∧
    ∀ r : Row, r.Canonical → r.words = [k, f, h, c, p, pc, s, sc, q, v] →
      retention k f h c p pc s sc q v = (r.findings, r.disposition) := by
  refine ⟨⟨fun w => ⟨_, wellFormed_words w⟩, ?_⟩, fun w => by simp [retention, w], ?_⟩
  · rintro ⟨r, h, e⟩
    obtain ⟨rk, rf, rh, rc, rp, rpc, rs, rsc, rq, rv⟩ := words_inj e
    subst rk rf rh rc rp rpc rs rsc rq rv
    exact wellFormed_row r h
  · intro r h e
    obtain ⟨rk, rf, rh, rc, rp, rpc, rs, rsc, rq, rv⟩ := words_inj e
    subst rk rf rh rc rp rpc rs rsc rq rv
    exact call_eq r h

/-! The meaning of each finding and of the disposition. -/

theorem ended_iff (l : List (Clock × Nat)) :
    (∀ c ∈ l, c.1.Ended c.2) ↔
      ¬ (∃ c ∈ l, c.1 = .inconsistent) ∧ ¬ (∃ c ∈ l, c.1.Runs c.2) ∧
        ¬ (∃ c ∈ l, c.1 = .unknown) := by
  constructor
  · intro all
    refine ⟨fun ⟨c, m, e⟩ => ?_, fun ⟨c, m, e⟩ => ?_, fun ⟨c, m, e⟩ => ?_⟩
    · have := all c m
      rw [e] at this
      exact this
    · have := all c m
      obtain ⟨k, t⟩ := c
      cases k with
      | elapsed n => exact absurd e (Nat.not_lt.mpr this)
      | _ => exact this
    · have := all c m
      rw [e] at this
      exact this
  · rintro ⟨ni, nr, nu⟩ ⟨k, t⟩ m
    cases k with
    | unknown => exact nu ⟨_, m, rfl⟩
    | running => exact nr ⟨_, m, trivial⟩
    | inconsistent => exact ni ⟨_, m, rfl⟩
    | elapsed n => exact Nat.not_lt.mp fun lt => nr ⟨_, m, lt⟩

theorem termFinding_cases (r : Row) (rule : Rule) :
    termFinding r rule = .inconsistent ∧ Contradicted r rule ∨
      termFinding r rule = r.held.retained ∧ ¬ Contradicted r rule ∧ Running r rule ∨
      termFinding r rule = .unknown ∧ ¬ Contradicted r rule ∧ ¬ Running r rule ∧
        Unestablished r rule ∨
      termFinding r rule = .elapsed ∧ TermEnded r rule := by
  unfold termFinding
  by_cases i : Contradicted r rule
  · exact .inl ⟨ite_eq_left i, i⟩
  · rw [ite_eq_right i]
    by_cases u : Running r rule
    · exact .inr (.inl ⟨ite_eq_left u, i, u⟩)
    · rw [ite_eq_right u]
      by_cases n : Unestablished r rule
      · exact .inr (.inr (.inl ⟨ite_eq_left n, i, u, n⟩))
      · exact .inr (.inr (.inr ⟨ite_eq_right n, (ended_iff _).mpr ⟨i, u, n⟩⟩))

theorem term_finding {rule : Rule} (hr : rule ∈ termRules) (r : Row) :
    finding r rule = if Applies r rule then termFinding r rule else .notApplicable := by
  simp only [termRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> rfl

/-- A term is pending exactly when its rule applies, no clock is contradictory, some clock's term
still runs, and the record is maintained. -/
theorem term_pending_iff {rule : Rule} (hr : rule ∈ termRules) (r : Row) :
    finding r rule = .pending ↔
      Applies r rule ∧ ¬ Contradicted r rule ∧ Running r rule ∧ r.held = .yes := by
  rw [term_finding hr]
  by_cases a : Applies r rule
  · rw [ite_eq_left a]
    rcases termFinding_cases r rule with ⟨e, i⟩ | ⟨e, i, u⟩ | ⟨e, i, u, -⟩ | ⟨e, t⟩
    · simp [e, i]
    · rw [e]
      cases hh : r.held <;> simp [a, i, u, Evidence.retained]
    · simp [e, u]
    · have := (ended_iff _).mp t
      simp [e, Running, this.2.1]
  · simp [a]

/-- A term fails exactly when its rule applies, no clock is contradictory, some clock's term still
runs, and the record is not maintained. -/
theorem term_failed_iff {rule : Rule} (hr : rule ∈ termRules) (r : Row) :
    finding r rule = .failed ↔
      Applies r rule ∧ ¬ Contradicted r rule ∧ Running r rule ∧ r.held = .no := by
  rw [term_finding hr]
  by_cases a : Applies r rule
  · rw [ite_eq_left a]
    rcases termFinding_cases r rule with ⟨e, i⟩ | ⟨e, i, u⟩ | ⟨e, i, u, -⟩ | ⟨e, t⟩
    · simp [e, i]
    · rw [e]
      cases hh : r.held <;> simp [a, i, u, Evidence.retained]
    · simp [e, u]
    · have := (ended_iff _).mp t
      simp [e, Running, this.2.1]
  · simp [a]

/-- A term has elapsed exactly when its rule applies and every clock it reads shows its term
ended. -/
theorem term_elapsed_iff {rule : Rule} (hr : rule ∈ termRules) (r : Row) :
    finding r rule = .elapsed ↔ Applies r rule ∧ TermEnded r rule := by
  rw [term_finding hr]
  by_cases a : Applies r rule
  · rw [ite_eq_left a]
    rcases termFinding_cases r rule with ⟨e, i⟩ | ⟨e, i, u⟩ | ⟨e, i, u, n⟩ | ⟨e, t⟩
    · have : ¬ TermEnded r rule := fun t => ((ended_iff _).mp t).1 i
      simp [e, this]
    · have : ¬ TermEnded r rule := fun t => ((ended_iff _).mp t).2.1 u
      rw [e]
      cases hh : r.held <;> simp [a, this, Evidence.retained]
    · have : ¬ TermEnded r rule := fun t => ((ended_iff _).mp t).2.2 n
      simp [e, this]
    · simp [e, a, t]
  · simp [a]

/-- A term is unknown exactly when its rule applies, no clock is contradictory, and either some
clock's term still runs while the evidence that the record is maintained is unknown, or no clock's
term is known to run and some clock is unknown. -/
theorem term_unknown_iff {rule : Rule} (hr : rule ∈ termRules) (r : Row) :
    finding r rule = .unknown ↔
      Applies r rule ∧ ¬ Contradicted r rule ∧
        (Running r rule ∧ r.held = .unknown ∨ ¬ Running r rule ∧ Unestablished r rule) := by
  rw [term_finding hr]
  by_cases a : Applies r rule
  · rw [ite_eq_left a]
    rcases termFinding_cases r rule with ⟨e, i⟩ | ⟨e, i, u⟩ | ⟨e, i, u, n⟩ | ⟨e, t⟩
    · simp [e, i]
    · rw [e]
      cases hh : r.held <;> simp [a, i, u, Evidence.retained]
    · simp [e, a, i, u, n]
    · have := (ended_iff _).mp t
      simp [e, Running, Unestablished, this.2.1, this.2.2]
  · simp [a]

/-- A term is inconsistent exactly when its rule applies and either some clock is contradictory,
or some clock's term still runs while the evidence that the record is maintained is
contradictory. -/
theorem term_inconsistent_iff {rule : Rule} (hr : rule ∈ termRules) (r : Row) :
    finding r rule = .inconsistent ↔
      Applies r rule ∧
        (Contradicted r rule ∨ Running r rule ∧ r.held = .inconsistent) := by
  rw [term_finding hr]
  by_cases a : Applies r rule
  · rw [ite_eq_left a]
    rcases termFinding_cases r rule with ⟨e, i⟩ | ⟨e, i, u⟩ | ⟨e, i, u, -⟩ | ⟨e, t⟩
    · simp [e, a, i]
    · rw [e]
      cases hh : r.held <;> simp [a, i, u, Evidence.retained]
    · simp [e, i, u]
    · have := (ended_iff _).mp t
      simp [e, Contradicted, Running, this.1, this.2.1]
  · simp [a]

/-- An unknown clock is never taken as elapsed. -/
theorem unknown_not_elapsed {rule : Rule} (hr : rule ∈ termRules) (r : Row)
    (u : ∃ c ∈ clocks r rule, c.1 = .unknown) : finding r rule ≠ .elapsed := fun e =>
  ((ended_iff _).mp ((term_elapsed_iff hr r).mp e).2).2.2 u

/-- The content requirements of 139.329(f) report the evidence of description and date. -/
theorem content_finding (r : Row) :
    finding r .trainingContent =
        (if Applies r .trainingContent then r.content.contains else .notApplicable) ∧
      finding r .incidentContent =
        (if Applies r .incidentContent then r.content.contains else .notApplicable) :=
  ⟨rfl, rfl⟩

/-- The finding of 139.301(a) is the state of the request, whatever the clocks. -/
theorem furnish_finding (r : Row) : finding r .furnish = r.request.finding := by
  unfold finding
  by_cases a : Applies r .furnish
  · rw [ite_eq_left a]
  · rw [ite_eq_right a]
    have : r.request = .absent := Decidable.not_not.mp a
    rw [this]
    rfl

/-- A request to furnish changes no term finding and no disposition. -/
theorem request_independent (r : Row) (q : Request) :
    (∀ rule ∈ termRules, finding { r with request := q } rule = finding r rule) ∧
      ({ r with request := q } : Row).disposition = r.disposition := by
  refine ⟨fun rule hr => ?_, ?_⟩
  · simp only [termRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
  · have hr : Retain { r with request := q } ↔ Retain r := by
      unfold Retain termRules
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      exact Iff.rfl
    have hu : Undetermined { r with request := q } ↔ Undetermined r := by
      unfold Undetermined termRules
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      exact Iff.rfl
    have hc : Contradictory { r with request := q } ↔ Contradictory r := by
      unfold Contradictory termRules
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      exact Iff.rfl
    have hi : Incomplete { r with request := q } ↔ Incomplete r := Iff.rfl
    have he : TermsEnded { r with request := q } ↔ TermsEnded r := by
      unfold TermsEnded
      rw [hr, hu, hc, hi]
    unfold Row.disposition
    simp only [hr, hu, hc, hi, he]

/-- The minimum terms have ended exactly when the inventory is complete and every applicable term
has ended on known and consistent evidence. -/
theorem termsEnded_iff (r : Row) :
    TermsEnded r ↔
      r.inventory = .complete ∧ ∀ rule ∈ termRules, Applies r rule → TermEnded r rule := by
  have each : ∀ rule, (Applies r rule → TermEnded r rule) ↔
      ¬ (Applies r rule ∧ Running r rule) ∧
        ¬ (Applies r rule ∧ ¬ Contradicted r rule ∧ ¬ Running r rule ∧ Unestablished r rule) ∧
        ¬ (Applies r rule ∧ Contradicted r rule) := by
    intro rule
    have e := ended_iff (clocks r rule)
    change TermEnded r rule ↔ ¬ Contradicted r rule ∧ ¬ Running r rule ∧ ¬ Unestablished r rule
      at e
    rw [e]
    by_cases a : Applies r rule <;> by_cases i : Contradicted r rule <;>
      by_cases u : Running r rule <;> by_cases n : Unestablished r rule <;> simp [a, i, u, n]
  constructor
  · rintro ⟨nr, nu, nc, ni⟩
    refine ⟨?_, fun rule hr a => ?_⟩
    · cases hv : r.inventory
      · exact absurd hv ni
      · rfl
      · exact absurd (.inr hv) nr
    · exact (each rule).mpr ⟨fun h => nr (.inl ⟨rule, hr, h⟩), fun h => nu ⟨rule, hr, h⟩,
        fun h => nc ⟨rule, hr, h⟩⟩ a
  · rintro ⟨hv, all⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨rule, hr, h⟩ | h)
      · exact ((each rule).mp (all rule hr)).1 h
      · rw [hv] at h
        cases h
    · rintro ⟨rule, hr, h⟩
      exact ((each rule).mp (all rule hr)).2.1 h
    · rintro ⟨rule, hr, h⟩
      exact ((each rule).mp (all rule hr)).2.2 h
    · intro h
      unfold Incomplete at h
      rw [hv] at h
      cases h

/-- An incomplete inventory withholds the positive disposition. -/
theorem incomplete_not_ended (r : Row) (h : r.inventory = .incomplete) : ¬ TermsEnded r :=
  fun e => absurd h e.2.2.2

/-- Every row has a nonzero disposition word. -/
theorem disposition_ne_zero (r : Row) : r.disposition ≠ 0 := by
  unfold Row.disposition
  by_cases a : Retain r <;> by_cases b : Undetermined r <;> by_cases c : Contradictory r <;>
    by_cases d : Incomplete r <;> simp [a, b, c, d, TermsEnded]

/-- Class 6 training after June 9, 2004 falls under both the class rule and 139.329(f)(1), which
read different clocks; an accident or incident after that date with an air carrier aircraft or a
ground vehicle falls under both class 7 and 139.329(f)(2). -/
theorem overlaps (r : Row) :
    (r.kind = .access → r.facts.recent = true →
      Applies r .general ∧ Applies r .trainingTerm ∧ clocks r .general = [(r.primary, 24)] ∧
        clocks r .trainingTerm = [(r.secondary, 24)]) ∧
    (r.kind = .incident → r.facts.recent = true →
      (r.facts.aircraft = true ∨ r.facts.vehicle = true) →
      Applies r .general ∧ Applies r .incidentTerm ∧ clocks r .general = [(r.primary, 12)] ∧
        clocks r .incidentTerm = [(r.secondary, 12)]) := by
  refine ⟨fun k n => ?_, fun k n p => ?_⟩
  · refine ⟨fun e => absurd (k.symm.trans e) (by decide), ⟨k, n⟩, ?_, rfl⟩
    simp [clocks, k, Kind.months]
  · refine ⟨fun _ => p, ⟨k, n, by rcases p with p | p <;> simp [p]⟩, ?_, rfl⟩
    simp [clocks, k, Kind.months]

theorem incident_date (r : Row) (k : r.kind = .incident)
    (p : r.facts.aircraft = true ∨ r.facts.vehicle = true ∨ r.facts.pedestrian = true) :
    finding r .incidentContent = r.content.contains ∧
    (Applies r .incidentTerm ↔ r.facts.recent = true) := by
  have applies : Applies r .incidentContent := ⟨k, p⟩
  exact ⟨by rw [(content_finding r).2, ite_eq_left applies],
    fun t => t.2.1, fun n => ⟨k, n, p⟩⟩

/-- An accident or incident with a pedestrian alone is outside class 7 and, after June 9, 2004,
under 139.329(f)(2). -/
theorem pedestrian_only (r : Row) (k : r.kind = .incident) (a : r.facts.aircraft = false)
    (v : r.facts.vehicle = false) (p : r.facts.pedestrian = true) (n : r.facts.recent = true) :
    ¬ Applies r .general ∧ Applies r .incidentContent ∧ Applies r .incidentTerm := by
  refine ⟨fun g => ?_, ⟨k, .inr (.inr p)⟩, ⟨k, n, .inr (.inr p)⟩⟩
  rcases g k with g | g
  · rw [a] at g
    exact absurd g (by decide)
  · rw [v] at g
    exact absurd g (by decide)

/-- Class 9 has elapsed exactly when 36 complete intervals have elapsed after the completed hazard
risk analysis and, when mitigations are required, 12 after their completion. -/
theorem risk_elapsed_iff (r : Row) (k : r.kind = .risk) :
    finding r .general = .elapsed ↔
      r.primary.Ended 36 ∧ (r.facts.mitigations = true → r.secondary.Ended 12) := by
  rw [term_elapsed_iff (by simp [termRules])]
  have a : Applies r .general := fun e => absurd (k.symm.trans e) (by decide)
  unfold TermEnded clocks
  simp only [k, Kind.months, true_and, a]
  cases hm : r.facts.mitigations <;> simp

end Demos.ATC.Retention
