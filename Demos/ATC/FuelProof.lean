module

public import Demos.ATC.Fuel

@[expose] public section

/-! Each call on words returns the specification's findings for the words of every canonical row
and its malformed result for every other input. -/

namespace Demos.ATC.Fuel

/-! Codes. -/

theorem judged_code (e : Evidence) : judged e.code = e.finding.code := by
  cases e <;> rfl

theorem due_code (d : Due) (now : UInt64) :
    due d.deadline d.act.status d.act.time now = (d.finding now).code := by
  obtain ⟨D, a⟩ := d
  cases a with
  | done t => by_cases h : t ≤ D <;> simp [due, Due.finding, Act.status, Act.time, h, Finding.code]
  | outstanding => by_cases h : now ≤ D <;> simp [due, Due.finding, Act.status, h, Finding.code]
  | _ => rfl

theorem actOk_iff (a : Act) (now : UInt64) :
    actOk a.status a.time now = true ↔ ∀ t, a = .done t → t ≤ now := by
  cases a <;> simp [actOk, Act.status, Act.time]
  exact decide_eq_true_iff

theorem evidence_le (e : Evidence) : e.code ≤ 3 := by
  cases e <;> decide

theorem code_one (f : Finding) : f.code = 1 ↔ f = .met := by
  cases f <;> simp [Finding.code]

theorem code_four (f : Finding) : f.code = 4 ↔ f = .failed := by
  cases f <;> simp [Finding.code]

theorem code_five (f : Finding) : f.code = 5 ↔ f = .unknown := by
  cases f <;> simp [Finding.code]

theorem code_six (f : Finding) : f.code = 6 ↔ f = .inconsistent := by
  cases f <;> simp [Finding.code]

/-! The program. -/

theorem bits_and (f : Facts) :
    (f.bits &&& 1 != 0) = f.cargo ∧ (f.bits &&& 2 != 0) = f.fuel ∧
      (f.bits &&& 4 != 0) = f.holderAgent ∧ (f.bits &&& 8 != 0) = f.otherAgents ∧
      (f.bits &&& 4 == 0) = !f.holderAgent ∧ (f.bits &&& 8 == 0) = !f.otherAgents ∧
      f.bits ≤ 15 := by
  obtain ⟨a, b, c, d⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem item_eq (b : Bool) (e : Evidence) :
    item b e.code = (if b = true then e.finding else .notApplicable).code := by
  cases b <;> simp [item, judged_code, Finding.code]

theorem fits_ok (b : Bool) (e : Evidence) (h : b = false → e = .unknown) :
    fits b e.code = true := by
  cases b
  · rw [h rfl]
    rfl
  · simp [fits, evidence_le]

theorem allMet_iff (p : Program) : p.AllMet ↔ ¬ p.Failed ∧ ¬ p.Unknown ∧ ¬ p.Inconsistent := by
  have each : ∀ i, i.Applies p.facts → (p.finding i = .met ↔
      ¬ p.finding i = .failed ∧ ¬ p.finding i = .unknown ∧ ¬ p.finding i = .inconsistent) := by
    intro i a
    unfold Program.finding
    rw [ite_eq_left a]
    cases p.evidence i <;> simp [Evidence.finding]
  unfold Program.AllMet Program.Failed Program.Unknown Program.Inconsistent
  constructor
  · intro all
    refine ⟨fun ⟨i, m, e⟩ => ?_, fun ⟨i, m, e⟩ => ?_, fun ⟨i, m, e⟩ => ?_⟩
    all_goals
      by_cases a : i.Applies p.facts
      · have := all i m a
        rw [this] at e
        cases e
      · unfold Program.finding at e
        rw [ite_eq_right a] at e
        cases e
  · rintro ⟨nf, nu, ni⟩ i m a
    exact (each i a).mpr ⟨fun e => nf ⟨i, m, e⟩, fun e => nu ⟨i, m, e⟩, fun e => ni ⟨i, m, e⟩⟩

theorem items_eq (p : Program) :
    item p.facts.cargo p.cargo.procedures.code = (p.finding .cargoProcedures).code ∧
      item p.facts.cargo p.cargo.personnel.code = (p.finding .cargoPersonnel).code ∧
      item p.facts.cargo p.cargo.assurance.code = (p.finding .shipperAssurance).code ∧
      item p.facts.cargo p.cargo.storage.code = (p.finding .cargoStorage).code ∧
      item p.facts.fuel p.standards.authorized.code = (p.finding .standardsAuthorized).code ∧
      item p.facts.fuel p.standards.facilities.code = (p.finding .coversFacilities).code ∧
      item p.facts.fuel p.standards.procedures.code = (p.finding .coversProcedures).code ∧
      item p.facts.fuel p.standards.training.code = (p.finding .coversTraining).code ∧
      item p.facts.fuel p.standards.bonding.code = (p.finding .bonding).code ∧
      item p.facts.fuel p.standards.publicProtection.code = (p.finding .publicProtection).code ∧
      item p.facts.fuel p.standards.storageAccess.code = (p.finding .storageAccess).code ∧
      item p.facts.fuel p.standards.farms.code = (p.finding .farmFireSafety).code ∧
      item p.facts.fuel p.standards.mobile.code = (p.finding .mobileFireSafety).code ∧
      item p.facts.fuel p.standards.fuelerTraining.code = (p.finding .fuelerTraining).code ∧
      item p.facts.fuel p.standards.fireCode.code = (p.finding .fireCode).code ∧
      item (p.facts.fuel && p.facts.holderAgent) p.agents.holder.code =
        (p.finding .holderCompliance).code ∧
      item (p.facts.fuel && p.facts.otherAgents) p.agents.others.code =
        (p.finding .agentRequirement).code ∧
      item p.facts.fuel p.agents.surveillance.code = (p.finding .surveillance).code := by
  simp [item_eq, Program.finding, Program.evidence, Item.Applies]

theorem failed_bool (p : Program) :
    ((p.finding .cargoProcedures).code == 4 || (p.finding .cargoPersonnel).code == 4 ||
      (p.finding .shipperAssurance).code == 4 || (p.finding .cargoStorage).code == 4 ||
      (p.finding .standardsAuthorized).code == 4 || (p.finding .coversFacilities).code == 4 ||
      (p.finding .coversProcedures).code == 4 || (p.finding .coversTraining).code == 4 ||
      (p.finding .bonding).code == 4 || (p.finding .publicProtection).code == 4 ||
      (p.finding .storageAccess).code == 4 || (p.finding .farmFireSafety).code == 4 ||
      (p.finding .mobileFireSafety).code == 4 || (p.finding .fuelerTraining).code == 4 ||
      (p.finding .fireCode).code == 4 || (p.finding .holderCompliance).code == 4 ||
      (p.finding .agentRequirement).code == 4 ||
      (p.finding .surveillance).code == 4) = decide p.Failed := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold Program.Failed items
  simp only [Bool.or_eq_true, beq_iff_eq, code_four, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, or_assoc]

theorem unknown_bool (p : Program) :
    ((p.finding .cargoProcedures).code == 5 || (p.finding .cargoPersonnel).code == 5 ||
      (p.finding .shipperAssurance).code == 5 || (p.finding .cargoStorage).code == 5 ||
      (p.finding .standardsAuthorized).code == 5 || (p.finding .coversFacilities).code == 5 ||
      (p.finding .coversProcedures).code == 5 || (p.finding .coversTraining).code == 5 ||
      (p.finding .bonding).code == 5 || (p.finding .publicProtection).code == 5 ||
      (p.finding .storageAccess).code == 5 || (p.finding .farmFireSafety).code == 5 ||
      (p.finding .mobileFireSafety).code == 5 || (p.finding .fuelerTraining).code == 5 ||
      (p.finding .fireCode).code == 5 || (p.finding .holderCompliance).code == 5 ||
      (p.finding .agentRequirement).code == 5 ||
      (p.finding .surveillance).code == 5) = decide p.Unknown := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold Program.Unknown items
  simp only [Bool.or_eq_true, beq_iff_eq, code_five, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, or_assoc]

theorem inconsistent_bool (p : Program) :
    ((p.finding .cargoProcedures).code == 6 || (p.finding .cargoPersonnel).code == 6 ||
      (p.finding .shipperAssurance).code == 6 || (p.finding .cargoStorage).code == 6 ||
      (p.finding .standardsAuthorized).code == 6 || (p.finding .coversFacilities).code == 6 ||
      (p.finding .coversProcedures).code == 6 || (p.finding .coversTraining).code == 6 ||
      (p.finding .bonding).code == 6 || (p.finding .publicProtection).code == 6 ||
      (p.finding .storageAccess).code == 6 || (p.finding .farmFireSafety).code == 6 ||
      (p.finding .mobileFireSafety).code == 6 || (p.finding .fuelerTraining).code == 6 ||
      (p.finding .fireCode).code == 6 || (p.finding .holderCompliance).code == 6 ||
      (p.finding .agentRequirement).code == 6 ||
      (p.finding .surveillance).code == 6) = decide p.Inconsistent := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold Program.Inconsistent items
  simp only [Bool.or_eq_true, beq_iff_eq, code_six, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, or_assoc]

theorem summary_eq (p : Program) :
    summary (p.finding .cargoProcedures).code (p.finding .cargoPersonnel).code
      (p.finding .shipperAssurance).code (p.finding .cargoStorage).code
      (p.finding .standardsAuthorized).code (p.finding .coversFacilities).code
      (p.finding .coversProcedures).code (p.finding .coversTraining).code (p.finding .bonding).code
      (p.finding .publicProtection).code (p.finding .storageAccess).code
      (p.finding .farmFireSafety).code (p.finding .mobileFireSafety).code
      (p.finding .fuelerTraining).code (p.finding .fireCode).code
      (p.finding .holderCompliance).code (p.finding .agentRequirement).code
      (p.finding .surveillance).code = p.summary := by
  unfold summary Program.summary
  rw [failed_bool, unknown_bool, inconsistent_bool]
  by_cases a : p.Failed <;> by_cases b : p.Unknown <;> by_cases c : p.Inconsistent <;>
    simp [a, b, c, allMet_iff]

theorem program_row (p : Program) (h : p.Canonical) : p.call = (p.findings, p.summary) := by
  obtain ⟨c1, f1, h1, o1, h4, o8, le⟩ := bits_and p.facts
  have u := h.unused
  have hA := h.holderAgent
  have oA := h.otherAgents
  unfold Program.call program
  simp only [c1, f1, h1, o1, h4, o8]
  have wf : (decide (p.facts.bits ≤ 15) && (!p.facts.holderAgent || p.facts.fuel) &&
      (!p.facts.otherAgents || p.facts.fuel) &&
      fits p.facts.cargo p.cargo.procedures.code && fits p.facts.cargo p.cargo.personnel.code &&
      fits p.facts.cargo p.cargo.assurance.code && fits p.facts.cargo p.cargo.storage.code &&
      fits p.facts.fuel p.standards.authorized.code &&
      fits p.facts.fuel p.standards.facilities.code &&
      fits p.facts.fuel p.standards.procedures.code &&
      fits p.facts.fuel p.standards.training.code && fits p.facts.fuel p.standards.bonding.code &&
      fits p.facts.fuel p.standards.publicProtection.code &&
      fits p.facts.fuel p.standards.storageAccess.code &&
      fits p.facts.fuel p.standards.farms.code && fits p.facts.fuel p.standards.mobile.code &&
      fits p.facts.fuel p.standards.fuelerTraining.code &&
      fits p.facts.fuel p.standards.fireCode.code &&
      fits (p.facts.fuel && p.facts.holderAgent) p.agents.holder.code &&
      fits (p.facts.fuel && p.facts.otherAgents) p.agents.others.code &&
      fits p.facts.fuel p.agents.surveillance.code) = true := by
    have m : ∀ i, i ∈ items := by intro i; cases i <;> decide
    have cg : ∀ i, (p.facts.cargo = false → ¬ i.Applies p.facts) →
        p.facts.cargo = false → p.evidence i = .unknown :=
      fun i n hb => u i (m i) (n hb)
    have fu : ∀ i, (p.facts.fuel = false → ¬ i.Applies p.facts) →
        p.facts.fuel = false → p.evidence i = .unknown :=
      fun i n hb => u i (m i) (n hb)
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases e : p.facts.holderAgent
      · rfl
      · simp [hA e]
    · cases e : p.facts.otherAgents
      · rfl
      · simp [oA e]
    all_goals first
      | exact fits_ok _ _ (cg .cargoProcedures (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (cg .cargoPersonnel (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (cg .shipperAssurance (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (cg .cargoStorage (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .standardsAuthorized (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .coversFacilities (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .coversProcedures (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .coversTraining (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .bonding (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .publicProtection (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .storageAccess (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .farmFireSafety (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .mobileFireSafety (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .fuelerTraining (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .fireCode (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fu .surveillance (fun hb a => by simp [Item.Applies, hb] at a))
      | exact fits_ok _ _ (fun hb => u .holderCompliance (m _)
          (by simp [Item.Applies] at hb ⊢; exact hb))
      | exact fits_ok _ _ (fun hb => u .agentRequirement (m _)
          (by simp [Item.Applies] at hb ⊢; exact hb))
  simp only [wf, ↓reduceIte]
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ :=
    items_eq p
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, summary_eq]
  rfl

/-! Decoding program words. -/

theorem below {n : Nat} {P : UInt64 → Prop} (all : ∀ m, m < n → P (UInt64.ofNat m)) {w : UInt64}
    (h : w.toNat < n) : P w := by
  have e := all w.toNat h
  rwa [UInt64.ofNat_toNat] at e

theorem toNat_lt {w b : UInt64} (h : w ≤ b) : w.toNat < b.toNat + 1 :=
  Nat.lt_succ_of_le (UInt64.le_iff_toNat_le.mp h)

def evidenceOf (w : UInt64) : Evidence :=
  if w == 0 then .unknown else if w == 1 then .yes else if w == 2 then .no else .inconsistent

def factsOf (w : UInt64) : Facts := ⟨w &&& 1 != 0, w &&& 2 != 0, w &&& 4 != 0, w &&& 8 != 0⟩

theorem evidenceOf_code {w : UInt64} (h : w ≤ 3) : (evidenceOf w).code = w :=
  below (P := fun w => (evidenceOf w).code = w) (n := 4) (by decide +kernel) (toNat_lt h)

theorem factsOf_bits {w : UInt64} (h : w ≤ 15) : (factsOf w).bits = w :=
  below (P := fun w => (factsOf w).bits = w) (n := 16) (by decide +kernel) (toNat_lt h)

theorem fits_parts {b : Bool} {e : UInt64} (h : fits b e = true) :
    e ≤ 3 ∧ (b = false → evidenceOf e = .unknown) := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun nb => ?_⟩
  rcases h.2 with hb | he
  · rw [nb] at hb
    cases hb
  · rw [he]
    rfl

def programOf (f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 : UInt64) :
    Program :=
  ⟨factsOf f, ⟨evidenceOf e0, evidenceOf e1, evidenceOf e2, evidenceOf e3⟩,
    ⟨evidenceOf e4, evidenceOf e5, evidenceOf e6, evidenceOf e7, evidenceOf e8, evidenceOf e9,
      evidenceOf e10, evidenceOf e11, evidenceOf e12, evidenceOf e13, evidenceOf e14⟩,
    ⟨evidenceOf e15, evidenceOf e16, evidenceOf e17⟩⟩

/-- Malformed program words, which no canonical program has, give 0 and 0. -/
theorem program_malformed
    {f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 : UInt64}
    (none : ¬ ∃ p : Program, p.Canonical ∧ p.words =
      [f, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17]) :
    program f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 = (0, 0) := by
  unfold program
  dsimp only
  split
  · rename_i w
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at w
    obtain ⟨le, hA, oA, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16, w17⟩ := w
    obtain ⟨l0, u0⟩ := fits_parts w0
    obtain ⟨l1, u1⟩ := fits_parts w1
    obtain ⟨l2, u2⟩ := fits_parts w2
    obtain ⟨l3, u3⟩ := fits_parts w3
    obtain ⟨l4, u4⟩ := fits_parts w4
    obtain ⟨l5, u5⟩ := fits_parts w5
    obtain ⟨l6, u6⟩ := fits_parts w6
    obtain ⟨l7, u7⟩ := fits_parts w7
    obtain ⟨l8, u8⟩ := fits_parts w8
    obtain ⟨l9, u9⟩ := fits_parts w9
    obtain ⟨l10, u10⟩ := fits_parts w10
    obtain ⟨l11, u11⟩ := fits_parts w11
    obtain ⟨l12, u12⟩ := fits_parts w12
    obtain ⟨l13, u13⟩ := fits_parts w13
    obtain ⟨l14, u14⟩ := fits_parts w14
    obtain ⟨l15, u15⟩ := fits_parts w15
    obtain ⟨l16, u16⟩ := fits_parts w16
    obtain ⟨l17, u17⟩ := fits_parts w17
    apply none
    refine ⟨programOf f e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e
      change (f &&& 4 != 0) = true at e
      simp only [Bool.or_eq_true, beq_iff_eq] at hA
      rcases hA with z | z
      · simp [z] at e
      · exact z
    · intro e
      change (f &&& 8 != 0) = true at e
      simp only [Bool.or_eq_true, beq_iff_eq] at oA
      rcases oA with z | z
      · simp [z] at e
      · exact z
    · intro i _ na
      cases i <;> simp only [Program.evidence, programOf]
      · exact u0 (Bool.eq_false_iff.mpr na)
      · exact u1 (Bool.eq_false_iff.mpr na)
      · exact u2 (Bool.eq_false_iff.mpr na)
      · exact u3 (Bool.eq_false_iff.mpr na)
      · exact u4 (Bool.eq_false_iff.mpr na)
      · exact u5 (Bool.eq_false_iff.mpr na)
      · exact u6 (Bool.eq_false_iff.mpr na)
      · exact u7 (Bool.eq_false_iff.mpr na)
      · exact u8 (Bool.eq_false_iff.mpr na)
      · exact u9 (Bool.eq_false_iff.mpr na)
      · exact u10 (Bool.eq_false_iff.mpr na)
      · exact u11 (Bool.eq_false_iff.mpr na)
      · exact u12 (Bool.eq_false_iff.mpr na)
      · exact u13 (Bool.eq_false_iff.mpr na)
      · exact u14 (Bool.eq_false_iff.mpr na)
      · refine u15 ?_
        revert na
        show ¬((f &&& 2 != 0) = true ∧ (f &&& 4 != 0) = true) → _
        cases (f &&& 2 != 0) <;> cases (f &&& 4 != 0) <;> simp
      · refine u16 ?_
        revert na
        show ¬((f &&& 2 != 0) = true ∧ (f &&& 8 != 0) = true) → _
        cases (f &&& 2 != 0) <;> cases (f &&& 8 != 0) <;> simp
      · exact u17 (Bool.eq_false_iff.mpr na)
    · simp only [Program.words, programOf]
      rw [factsOf_bits le, evidenceOf_code l0, evidenceOf_code l1, evidenceOf_code l2,
        evidenceOf_code l3, evidenceOf_code l4, evidenceOf_code l5, evidenceOf_code l6,
        evidenceOf_code l7, evidenceOf_code l8, evidenceOf_code l9, evidenceOf_code l10,
        evidenceOf_code l11, evidenceOf_code l12, evidenceOf_code l13, evidenceOf_code l14,
        evidenceOf_code l15, evidenceOf_code l16, evidenceOf_code l17]
  · rfl

/-- Every program has a nonzero summary word. -/
theorem summary_ne_zero (p : Program) : p.summary ≠ 0 := by
  unfold Program.summary
  by_cases a : p.Failed <;> by_cases b : p.Unknown <;> by_cases c : p.Inconsistent <;>
    simp [a, b, c, allMet_iff]

/-! Recurring intervals. -/

/-- A chain state whose worst finding is one that intervals give. -/
def Chain.Canonical (c : Chain) : Prop :=
  ∀ f, c.worst = some f → f ≠ .notApplicable ∧ f ≠ .enrolledOnly

theorem worse_code (a b : Finding) : worse a.code b.code = (a.worse b).code := by
  cases a <;> cases b <;> decide

theorem worsen_code (w : Option Finding) (b : Finding) (hb : b ≠ .enrolledOnly) :
    ((worsen w b).map Finding.code).getD 0 = worse ((w.map Finding.code).getD 0) b.code := by
  cases w with
  | none => cases b <;> first | exact absurd rfl hb | decide
  | some a => exact (worse_code a b).symm

theorem interval_finding_ne (i : Interval) (c : Chain) (now : UInt64) :
    i.finding c now ≠ .notApplicable ∧ i.finding c now ≠ .enrolledOnly := by
  unfold Interval.finding Due.finding
  split
  · exact ⟨by decide, by decide⟩
  · split
    · exact ⟨by decide, by decide⟩
    · split
      · split <;> exact ⟨by decide, by decide⟩
      · split <;> exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩

theorem trainer_ne (i : Interval) : i.trainerFinding ≠ .enrolledOnly := by
  unfold Interval.trainerFinding
  split
  · split
    · cases i.trainer <;> decide
    · decide
  · decide

theorem step_canonical (c : Chain) (i : Interval) (now : UInt64) (hc : c.Canonical) :
    (c.step i now).Canonical := by
  intro f hf
  simp only [Chain.step] at hf
  have hi := interval_finding_ne i c now
  have keep : ∀ (w : Option Finding), (∀ f, w = some f → f ≠ .notApplicable ∧
      f ≠ .enrolledOnly) → ∀ (b : Finding), b ≠ .enrolledOnly →
      ∀ f, worsen w b = some f → (b ≠ .notApplicable ∨ w ≠ none) →
        f ≠ .notApplicable ∧ f ≠ .enrolledOnly := by
    intro w hw b hb f e nb
    cases w with
    | none =>
      simp only [worsen, Option.some.injEq] at e
      subst e
      exact ⟨fun h => by simp [h] at nb, hb⟩
    | some a =>
      simp only [worsen, Option.some.injEq] at e
      subst e
      have ha := hw a rfl
      unfold Finding.worse
      split
      · rename_i lt
        refine ⟨fun h => ?_, hb⟩
        rw [h] at lt
        exact absurd lt (by cases a <;> decide)
      · exact ha
  have mid : ∀ f, worsen c.worst (i.finding c now) = some f →
      f ≠ .notApplicable ∧ f ≠ .enrolledOnly :=
    fun f e => keep _ hc _ hi.2 f e (.inl hi.1)
  exact mid f hf

theorem training_code (d : Duty) : training d.code = decide d.Training := by
  cases d <;> rfl

theorem taken_getD (a : Act) : a.taken.getD 0 = if a.status == 2 then a.time else 0 := by
  cases a <;> rfl

theorem taken_isSome (a : Act) : a.taken.isSome = (a.status == 2) := by
  cases a <;> rfl

theorem effective_code (i : Interval) :
    effective i.duty.code i.act.status i.trainer.code = i.effective.status := by
  obtain ⟨d, st, dl, a, tr⟩ := i
  unfold effective Interval.effective
  rw [training_code]
  cases a <;> cases tr <;> by_cases h : d.Training <;> simp [h, Act.status, Evidence.code]

theorem effective_time (i : Interval) :
    (if i.effective.status == 2 then i.act.time else 0) =
      if i.effective.status == 2 then i.effective.time else 0 := by
  obtain ⟨d, st, dl, a, tr⟩ := i
  unfold Interval.effective
  cases a <;> cases tr <;> by_cases h : d.Training <;> simp [h, Act.status, Act.time]

theorem late_code (i : Interval) :
    (training i.duty.code && i.act.status == 2 && decide (i.deadline < i.act.time)) =
      i.lateTraining := by
  unfold Interval.lateTraining
  rw [training_code]
  cases i.act <;> simp [Act.status, Act.time] <;> rfl

theorem chainOk_words (c : Chain) (hc : c.Canonical) :
    chainOk c.words.1 c.words.2.1 c.words.2.2 = true := by
  unfold Chain.words chainOk
  cases hx : c.expect <;> cases hw : c.worst with
  | none => rfl
  | some f =>
    have := hc f hw
    cases f <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2

theorem intervalOk_row (i : Interval) (now : UInt64) (hi : i.Canonical now) :
    intervalOk i.duty.code i.start i.deadline i.act.status i.act.time i.trainer.code now =
      true := by
  obtain ⟨D, A, T⟩ := hi
  have h3 : (decide (1 ≤ i.duty.code) && decide (i.duty.code ≤ 5)) = true := by
    cases i.duty <;> rfl
  have h4 : decide (i.start ≤ i.deadline) = true := decide_eq_true D
  have h5 : actOk i.act.status i.act.time now = true :=
    (actOk_iff i.act now).mpr fun t e => (A t e).2
  have h6 : (i.act.status != 2 || decide (i.start ≤ i.act.time)) = true := by
    cases e : i.act <;> simp [Act.status, Act.time]
    exact decide_eq_true (A _ e).1
  have h7 : decide (i.trainer.code ≤ 3) = true := decide_eq_true (evidence_le _)
  have h8 : (training i.duty.code && i.act.status == 2 || i.trainer.code == 0) = true := by
    rw [training_code]
    by_cases tr : i.duty.Training
    · cases e : i.act with
      | done t => simp [tr, Act.status]
      | _ =>
        have := T (.inr fun t h => by rw [e] at h; cases h)
        simp [this, Evidence.code]
    · have := T (.inl tr)
      simp [this, Evidence.code]
  unfold intervalOk
  simp only [h3, h4, h5, h6, h7, h8, Bool.and_self]

theorem interval_row (i : Interval) (c : Chain) (now : UInt64) (hi : i.Canonical now)
    (hc : c.Canonical) :
    i.call c now = ((c.step i now).words.1, (c.step i now).words.2.1, (c.step i now).words.2.2,
      (i.finding c now).code, i.trainerFinding.code) := by
  unfold Interval.call interval
  rw [chainOk_words c hc, intervalOk_row i now hi]
  simp only [Bool.and_self, ↓reduceIte]
  rw [effective_code, effective_time]
  have hf : (if c.words.2.1 == 1 && i.start != c.words.1 then 6
      else if training i.duty.code && i.act.status == 2 && decide (i.deadline < i.act.time) then 4
      else due i.deadline i.effective.status
        (if i.effective.status == 2 then i.effective.time else 0) now) =
      (i.finding c now).code := by
    have he : (if i.effective.status == 2 then i.effective.time else 0) = i.effective.time := by
      cases i.effective <;> rfl
    rw [he, late_code]
    have hd := due_code ⟨i.deadline, i.effective⟩ now
    simp only at hd
    rw [hd]
    unfold Interval.finding Chain.words
    cases hx : c.expect with
    | none =>
      have : ¬ i.Broken c := by unfold Interval.Broken; rw [hx]; exact id
      rw [ite_eq_right this]
      cases i.lateTraining <;> simp [Finding.code]
    | some e =>
      by_cases h : i.start = e
      · have : ¬ i.Broken c := by unfold Interval.Broken; rw [hx]; exact fun n => n h
        rw [ite_eq_right this]
        cases i.lateTraining <;> simp [h, Finding.code]
      · have : i.Broken c := by unfold Interval.Broken; rw [hx]; exact h
        rw [ite_eq_left this]
        simp [h, Finding.code]
  have ht : (if training i.duty.code && i.act.status == 2 then judged i.trainer.code else 0) =
      i.trainerFinding.code := by
    unfold Interval.trainerFinding
    rw [training_code]
    cases i.act <;> by_cases tr : i.duty.Training <;>
      simp [tr, Act.status, judged_code, Finding.code]
  rw [hf, ht]
  simp only [Chain.step, Chain.words, taken_getD, taken_isSome,
    worsen_code _ _ (interval_finding_ne i c now).2]

/-! Records, supervisors, and incidents. -/

theorem record_row (r : Record) (now : UInt64) (h : r.Canonical now) :
    r.call now = (r.finding now).code := by
  have ok : recordOk r.kind.code r.holding.status r.holding.time now = true := by
    have hd : ∀ t, r.holding = .disposed t → t ≤ now := h
    unfold recordOk actOk
    cases hk : r.kind <;> cases hh : r.holding <;>
      simp [Kept.code, Holding.status, Holding.time] <;> exact decide_eq_true (hd _ hh)
  unfold Record.call record
  rw [ok]
  simp only [↓reduceIte]
  unfold Record.finding
  cases r.holding with
  | held => by_cases n : now ≤ r.keep <;> simp [Holding.status, n, Finding.code]
  | disposed t => by_cases n : t ≤ r.keep <;> simp [Holding.status, Holding.time, n, Finding.code]
  | _ => rfl

/-- A completion finding of an agent. -/
def Finding.Completion (f : Finding) : Prop := f ≠ .notApplicable ∧ f ≠ .pending

theorem better_code (a b : Finding) : better a.code b.code = (a.better b).code := by
  cases a <;> cases b <;> decide

theorem enrolled_code (e : Evidence) (w : Bool) (ok : Finding) :
    enrolledAs e.code w ok.code = (e.enrolled w ok).code := by
  cases e <;> cases w <;> rfl

theorem accOk_iff (f : Finding) : accOk f.code = true ↔ f.Completion := by
  cases f <;> simp [accOk, Finding.code, Finding.Completion]

theorem supervisorOk_row (s : Supervisor) (now : UInt64) (h : s.Canonical now) :
    supervisorOk s.start s.ninety s.enrolled.code s.act.status s.act.time now = true := by
  simp only [supervisorOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.ninety, evidence_le _⟩, (actOk_iff _ _).mpr h.act⟩

theorem provision_code (s : Supervisor) (now : UInt64) :
    provision s.start s.ninety s.enrolled.code s.act.status s.act.time now =
      (s.provision now).code := by
  obtain ⟨st, ni, en, a⟩ := s
  unfold provision Supervisor.provision
  cases a with
  | done t =>
    by_cases b : t ≤ st
    · simp [Act.status, Act.time, b, Finding.code]
    · by_cases n : ni < t
      · simp [Act.status, Act.time, b, n, Finding.code]
      · simp only [Act.status, Act.time, b, n, ↓reduceIte, beq_self_eq_true]
        exact enrolled_code en true .met
  | outstanding =>
    by_cases b : now ≤ st
    · simp [Act.status, b, Finding.code]
    · by_cases n : ni < now
      · simp [Act.status, b, n, Finding.code]
      · simp only [Act.status, b, n, ↓reduceIte]
        exact enrolled_code en true .pending
  | _ => rfl

theorem completes_code (s : Supervisor) (now : UInt64) :
    completes s.start s.ninety s.enrolled.code s.act.status now = (s.completion now).code := by
  obtain ⟨st, ni, en, a⟩ := s
  unfold completes Supervisor.completion
  cases a with
  | done t => rfl
  | outstanding =>
    by_cases b : st < now ∧ now ≤ ni
    · have b' : (decide (st < now) && decide (now ≤ ni)) = true := by simpa using b
      simp only [Act.status, b]
      exact enrolled_code en true .enrolledOnly
    · have b' : (decide (st < now) && decide (now ≤ ni)) = false := by simpa using b
      simp [Act.status, b, b', Finding.code]
  | _ => rfl

theorem supervisor_row (s : Supervisor) (acc : Finding) (now : UInt64) (ha : acc.Completion)
    (h : s.Canonical now) :
    s.call acc now = ((s.provision now).code, (acc.better (s.completion now)).code) := by
  unfold Supervisor.call supervisor
  rw [(accOk_iff acc).mpr ha, supervisorOk_row s now h]
  simp only [Bool.and_self, ↓reduceIte]
  rw [provision_code, completes_code, better_code]

theorem incident_row (g : Incident) (now : UInt64) (h : g.Canonical now) :
    g.call now = ((g.correctiveFinding now).code, (g.noticeFinding now).code) := by
  obtain ⟨C, N, X, Y⟩ := h
  have ok : incidentOk (if g.excepted then 1 else 0) g.correctable.code g.corrective.deadline
      g.corrective.act.status g.corrective.act.time g.notice.deadline g.notice.act.status
      g.notice.act.time now = true := by
    have a1 := (actOk_iff g.corrective.act now).mpr C
    have a2 := (actOk_iff g.notice.act now).mpr N
    unfold incidentOk
    rw [a1, a2]
    have first : (g.excepted = false ∨
        (g.corrective.deadline = 0 ∧ g.corrective.act.status = 0)) := by
      cases hx : g.excepted
      · exact .inl rfl
      · rw [X hx]
        exact .inr ⟨rfl, rfl⟩
    have second : (g.correctable.code ≠ 1 ∨
        (g.notice.deadline = 0 ∧ g.notice.act.status = 0)) := by
      cases hc : g.correctable
      · exact .inl (by decide)
      · rw [Y hc]
        exact .inr ⟨rfl, rfl⟩
      · exact .inl (by decide)
      · exact .inl (by decide)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨?_, evidence_le _⟩, trivial⟩, trivial⟩, ?_⟩, second⟩
    · cases g.excepted <;> decide
    · exact first.imp (fun h => by rw [h]; rfl) id
  unfold Incident.call incident
  rw [ok]
  simp only [↓reduceIte]
  unfold Incident.correctiveFinding Incident.noticeFinding
  have d1 := due_code g.corrective now
  have d2 := due_code g.notice now
  cases g.excepted <;> cases g.correctable <;> simp [Evidence.code, code_one, d1, d2]
  all_goals by_cases m : g.notice.finding now = .met <;> simp [m, Finding.code]

/-! Decoding the words of the other calls. -/

theorem four_cases {w : UInt64} (h : w ≤ 3) : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 :=
  below (P := fun w => w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) (n := 4) (by decide +kernel) (toNat_lt h)

def actOf (s t : UInt64) : Act :=
  if s == 0 then .unknown else if s == 1 then .outstanding else if s == 2 then .done t
  else .inconsistent

theorem actOf_words {s t now : UInt64} (h : actOk s t now = true) :
    (actOf s t).status = s ∧ (actOf s t).time = t ∧ ∀ u, actOf s t = .done u → u ≤ now := by
  simp only [actOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨le, z⟩, tn⟩ := h
  rcases four_cases le with rfl | rfl | rfl | rfl
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [actOf] at e⟩
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [actOf] at e⟩
  · exact ⟨rfl, rfl, fun u e => by simp [actOf] at e; rw [← e]; exact tn⟩
  · obtain rfl : t = 0 := by simpa using z
    exact ⟨rfl, rfl, fun u e => by simp [actOf] at e⟩

def dutyOf (k : UInt64) : Duty :=
  if k == 1 then .inspection else if k == 2 then .confirmation
  else if k == 3 then .supervisorRecurrent else if k == 4 then .employeeInitial
  else .employeeRecurrent

theorem dutyOf_code {k : UInt64} (h1 : 1 ≤ k) (h2 : k ≤ 5) : (dutyOf k).code = k :=
  below (P := fun k => 1 ≤ k → (dutyOf k).code = k) (n := 6) (by decide +kernel) (toNat_lt h2) h1

def findingOf (w : UInt64) : Finding :=
  if w == 0 then .notApplicable else if w == 1 then .met else if w == 2 then .pending
  else if w == 3 then .enrolledOnly else if w == 4 then .failed else if w == 5 then .unknown
  else .inconsistent

def chainOf (e k w : UInt64) : Chain :=
  ⟨if k == 1 then some e else none, if w == 0 then none else some (findingOf w)⟩

theorem chainOf_words {e k w : UInt64} (h : chainOk e k w = true) :
    (chainOf e k w).Canonical ∧ (chainOf e k w).words = (e, k, w) := by
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨kl, ke⟩, hw⟩ := h
  have k01 : k = 0 ∨ k = 1 := by
    rcases four_cases (UInt64.le_trans kl (by decide)) with h | h | h | h
    · exact .inl h
    · exact .inr h
    · subst h; exact absurd kl (by decide)
    · subst h; exact absurd kl (by decide)
  refine ⟨?_, ?_⟩
  · intro f hf
    simp only [chainOf] at hf
    rcases hw with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> simp [findingOf] at hf <;>
      subst hf <;> decide
  · rcases k01 with rfl | rfl
    · obtain rfl : e = 0 := by simpa using ke
      rcases hw with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl
    · rcases hw with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl

/-- Malformed interval or chain words, which no canonical interval and chain state have, give the
invalid state and findings 7. -/
theorem interval_malformed {e k w kind start deadline status time trainer now : UInt64}
    (none : ¬ ∃ (i : Interval) (c : Chain), i.Canonical now ∧ c.Canonical ∧ c.words = (e, k, w) ∧
      i.words = [kind, start, deadline, status, time, trainer]) :
    interval e k w kind start deadline status time trainer now = (0, 0, 7, 7, 7) := by
  unfold interval
  split
  · rename_i ok
    exfalso
    simp only [Bool.and_eq_true] at ok
    obtain ⟨hc, hi⟩ := ok
    obtain ⟨cc, cw⟩ := chainOf_words hc
    have hi' := hi
    simp only [intervalOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at hi'
    obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, sd⟩, ao⟩, st⟩, tl⟩, tr⟩ := hi'
    obtain ⟨as, at', an⟩ := actOf_words ao
    apply none
    refine ⟨⟨dutyOf kind, start, deadline, actOf status time, evidenceOf trainer⟩, chainOf e k w,
      ⟨sd, fun u hu => ⟨?_, an u hu⟩, fun pre => ?_⟩, cc, cw, ?_⟩
    · have hu' : actOf status time = .done u := hu
      have : status = 2 := by rw [← as, hu']; rfl
      rcases st with n | le
      · exact absurd this n
      · have : time = u := by rw [← at', hu']; rfl
        rw [← this]
        exact le
    · rcases tr with ⟨tk, ts⟩ | z
      · exfalso
        have tk' : (dutyOf kind).Training := by
          rw [← dutyOf_code k1 k2, training_code] at tk
          simpa using tk
        rcases pre with n | n
        · exact n tk'
        · apply n time
          have : actOf status time = actOf 2 time := by rw [ts]
          rw [this]
          rfl
      · rw [z]
        rfl
    · simp only [Interval.words]
      rw [dutyOf_code k1 k2, as, at', evidenceOf_code tl]
  · rfl

def keptOf (k : UInt64) : Kept := if k == 1 then .inspection else .confirmation

def holdingOf (s t : UInt64) : Holding :=
  if s == 0 then .unknown else if s == 1 then .held else if s == 2 then .disposed t
  else .inconsistent

theorem holding_act (s t : UInt64) :
    (holdingOf s t).status = (actOf s t).status ∧ (holdingOf s t).time = (actOf s t).time ∧
      ∀ u, holdingOf s t = .disposed u → actOf s t = .done u := by
  unfold holdingOf actOf
  by_cases a : s = 0
  · simp [a, Holding.status, Holding.time, Act.status, Act.time]
  · by_cases b : s = 1
    · simp [b, Holding.status, Holding.time, Act.status, Act.time]
    · by_cases c : s = 2
      · simp [c, Holding.status, Holding.time, Act.status, Act.time]
      · simp [a, b, c, Holding.status, Holding.time, Act.status, Act.time]

/-- Malformed record words give 7. -/
theorem record_malformed {kind keep status time now : UInt64}
    (none : ¬ ∃ r : Record, r.Canonical now ∧ r.words = [kind, keep, status, time]) :
    record kind keep status time now = 7 := by
  unfold record
  split
  · rename_i ok
    exfalso
    simp only [recordOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨k1, k2⟩, ao⟩ := ok
    obtain ⟨as, at', an⟩ := actOf_words ao
    obtain ⟨hs, ht, hd⟩ := holding_act status time
    apply none
    refine ⟨⟨keptOf kind, keep, holdingOf status time⟩, fun u hu => an u (hd u hu), ?_⟩
    have kc : (keptOf kind).code = kind := by
      have := below (P := fun k => 1 ≤ k → k ≤ 2 → (keptOf k).code = k) (n := 3)
        (by decide +kernel) (toNat_lt k2) k1 k2
      exact this
    simp only [Record.words]
    rw [kc, hs, ht, as, at']
  · rfl

/-- Malformed supervisor words, or an agent's completion word that is not a completion finding,
give 7 and 7. -/
theorem supervisor_malformed {acc start ninety enrolled status time now : UInt64}
    (none : ¬ ∃ (s : Supervisor) (a : Finding), a.Completion ∧ s.Canonical now ∧ a.code = acc ∧
      s.words = [start, ninety, enrolled, status, time]) :
    supervisor acc start ninety enrolled status time now = (7, 7) := by
  unfold supervisor
  split
  · rename_i ok
    exfalso
    simp only [Bool.and_eq_true] at ok
    obtain ⟨ha, hs⟩ := ok
    have hs' := hs
    simp only [supervisorOk, Bool.and_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨⟨sn, el⟩, ao⟩ := hs'
    obtain ⟨as, at', an⟩ := actOf_words ao
    have hac : (findingOf acc).code = acc ∧ (findingOf acc).Completion := by
      simp only [accOk, Bool.or_eq_true, beq_iff_eq] at ha
      rcases ha with (((rfl | rfl) | rfl) | rfl) | rfl <;>
        exact ⟨rfl, by unfold Finding.Completion; decide⟩
    apply none
    refine ⟨⟨start, ninety, evidenceOf enrolled, actOf status time⟩, findingOf acc, hac.2,
      ⟨sn, an⟩, hac.1, ?_⟩
    simp only [Supervisor.words]
    rw [evidenceOf_code el, as, at']
  · rfl

/-- Malformed incident words give 7 and 7. -/
theorem incident_malformed {x c cd cs ct nd ns nt now : UInt64}
    (none : ¬ ∃ g : Incident, g.Canonical now ∧ g.words = [x, c, cd, cs, ct, nd, ns, nt]) :
    incident x c cd cs ct nd ns nt now = (7, 7) := by
  unfold incident
  split
  · rename_i ok
    exfalso
    have ok' := ok
    simp only [incidentOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at ok'
    obtain ⟨⟨⟨⟨⟨xl, cl⟩, ca⟩, na⟩, xz⟩, cz⟩ := ok'
    obtain ⟨cas, cat, can⟩ := actOf_words ca
    obtain ⟨nas, nat, nan⟩ := actOf_words na
    have x01 : x = 0 ∨ x = 1 := by
      rcases four_cases (UInt64.le_trans xl (by decide)) with h | h | h | h
      · exact .inl h
      · exact .inr h
      · subst h; exact absurd xl (by decide)
      · subst h; exact absurd xl (by decide)
    apply none
    refine ⟨⟨x == 1, ⟨cd, actOf cs ct⟩, evidenceOf c, ⟨nd, actOf ns nt⟩⟩,
      ⟨can, nan, fun hx => ?_, fun hc => ?_⟩, ?_⟩
    · have x1 : x = 1 := by simpa using hx
      rcases xz with z | ⟨cd0, cs0⟩
      · rw [x1] at z; exact absurd z (by decide)
      · subst cd0 cs0
        have ct0 : ct = 0 := by rw [← cat]; rfl
        subst ct0
        rfl
    · have c1 : c = 1 := by
        have := congrArg Evidence.code hc
        rw [evidenceOf_code cl] at this
        exact this
      rcases cz with z | ⟨nd0, ns0⟩
      · exact absurd c1 z
      · subst nd0 ns0
        have nt0 : nt = 0 := by rw [← nat]; rfl
        subst nt0
        rfl
    · simp only [Incident.words]
      rw [evidenceOf_code cl, cas, cat, nas, nat]
      rcases x01 with rfl | rfl <;> rfl
  · rfl

/-! The meaning of the findings. -/

/-- An action is met exactly when it was taken by its deadline. -/
theorem due_met_iff (d : Due) (now : UInt64) : d.finding now = .met ↔ d.Met := by
  obtain ⟨D, a⟩ := d
  unfold Due.finding Due.Met
  cases a with
  | done t => by_cases h : t ≤ D <;> simp [h]
  | outstanding => by_cases h : now ≤ D <;> simp [h]
  | _ => simp

/-- An action fails exactly when it was taken after its deadline or is outstanding after it:
an action after a missed deadline does not make the requirement met. -/
theorem due_failed_iff (d : Due) (now : UInt64) : d.finding now = .failed ↔ d.Late now := by
  obtain ⟨D, a⟩ := d
  unfold Due.finding Due.Late
  cases a with
  | done t =>
    by_cases h : t ≤ D
    · simp [h, UInt64.not_lt.mpr h]
    · simp [h, UInt64.not_le.mp h]
  | outstanding =>
    by_cases h : now ≤ D
    · simp [h, UInt64.not_lt.mpr h]
    · simp [h, UInt64.not_le.mp h]
  | _ => simp

/-- An action is pending exactly when it is outstanding and its deadline has not passed. -/
theorem due_pending_iff (d : Due) (now : UInt64) : d.finding now = .pending ↔ d.Open now := by
  obtain ⟨D, a⟩ := d
  unfold Due.finding Due.Open
  cases a with
  | done t => by_cases h : t ≤ D <;> simp [h]
  | outstanding => by_cases h : now ≤ D <;> simp [h]
  | _ => simp

/-- Missing or contradictory evidence of the action gives an unknown or inconsistent finding,
whatever the deadline and the time. -/
theorem due_evidence (D now : UInt64) :
    (⟨D, .unknown⟩ : Due).finding now = .unknown ∧
      (⟨D, .inconsistent⟩ : Due).finding now = .inconsistent :=
  ⟨rfl, rfl⟩

theorem worse_failed (b : Finding) : Finding.failed.worse b = .failed := by
  cases b <;> rfl

theorem worse_eq_failed (a b : Finding) : a.worse b = .failed ↔ a = .failed ∨ b = .failed := by
  cases a <;> cases b <;> decide

/-- A chain is failed after an interval exactly when it was failed before or the interval's
action that counts failed. -/
theorem step_failed_iff (c : Chain) (i : Interval) (now : UInt64) :
    (c.step i now).worst = some .failed ↔ c.worst = some .failed ∨ i.finding c now = .failed := by
  simp only [Chain.step]
  cases c.worst with
  | none => simp [worsen]
  | some a => simp [worsen, worse_eq_failed]

/-- An employee's training given after its deadline fails its interval whatever the trainer
evidence, unless the interval breaks the chain. -/
theorem late_training_failed (i : Interval) (c : Chain) (now t : UInt64) (tr : i.duty.Training)
    (e : i.act = .done t) (late : i.deadline < t) (nb : ¬ i.Broken c) :
    i.finding c now = .failed := by
  have hl : i.lateTraining = true := by
    unfold Interval.lateTraining
    rw [e]
    simp [tr, late]
  unfold Interval.finding
  rw [ite_eq_right nb, hl]
  rfl

/-- A failed chain stays failed after any later intervals: no later action erases a past
breach. -/
theorem breach_persists (c : Chain) (is js : List Interval) (now : UInt64)
    (h : (c.run is now).worst = some .failed) : (c.run (is ++ js) now).worst = some .failed := by
  have hrun : ∀ (d : Chain) (js : List Interval), d.worst = some .failed →
      (d.run js now).worst = some .failed := by
    intro d js
    induction js generalizing d with
    | nil => exact id
    | cons j js ih => exact fun h => ih _ ((step_failed_iff d j now).mpr (.inl h))
  have e : c.run (is ++ js) now = (c.run is now).run js now := by
    simp [Chain.run, List.foldl_append]
  rw [e]
  exact hrun _ js h

/-- A record is pending exactly when it is held and must still be kept, failed exactly when it
was disposed of while it had to be kept, and met exactly when it was held or disposed of after
its term. -/
theorem record_meaning (r : Record) (now : UInt64) :
    (r.finding now = .pending ↔ r.holding = .held ∧ now ≤ r.keep) ∧
      (r.finding now = .failed ↔ ∃ t, r.holding = .disposed t ∧ t ≤ r.keep) ∧
      (r.finding now = .met ↔
        (r.holding = .held ∧ r.keep < now) ∨ ∃ t, r.holding = .disposed t ∧ r.keep < t) := by
  unfold Record.finding
  cases r.holding with
  | held =>
    by_cases h : now ≤ r.keep
    · simp [h, UInt64.not_lt.mpr h]
    · simp [h, UInt64.not_le.mp h]
  | disposed t =>
    by_cases h : t ≤ r.keep
    · simp [h, UInt64.not_lt.mpr h]
    · simp [h, UInt64.not_le.mp h]
  | _ => simp

/-- The provision of (e)(1) for one supervisor is met exactly when the course was completed
before initial duty, or after it while enrolled when duties began and within 90 days. -/
theorem provision_met_iff (s : Supervisor) (now : UInt64) :
    s.provision now = .met ↔
      ∃ t, s.act = .done t ∧ (t ≤ s.start ∨ s.enrolled = .yes ∧ t ≤ s.ninety) := by
  unfold Supervisor.provision
  cases s.act with
  | done t =>
    by_cases b : t ≤ s.start
    · simp [b]
    · by_cases n : s.ninety < t
      · simp [b, n, UInt64.not_le.mpr n]
      · cases s.enrolled <;> simp [b, n, UInt64.not_lt.mp n, Evidence.enrolled]
  | outstanding =>
    by_cases b : now ≤ s.start
    · simp [b]
    · by_cases n : s.ninety < now
      · simp [b, n]
      · cases s.enrolled <;> simp [b, n, Evidence.enrolled]
  | _ => simp

/-- The provision is pending exactly when the course is outstanding and duties have not begun,
or the supervisor was enrolled when duties began and the 90 days have not passed. -/
theorem provision_pending_iff (s : Supervisor) (now : UInt64) :
    s.provision now = .pending ↔
      s.act = .outstanding ∧ (now ≤ s.start ∨ s.enrolled = .yes ∧ now ≤ s.ninety) := by
  unfold Supervisor.provision
  cases s.act with
  | done t =>
    by_cases b : t ≤ s.start
    · simp [b]
    · by_cases n : s.ninety < t
      · simp [b, n]
      · cases s.enrolled <;> simp [b, n, Evidence.enrolled]
  | outstanding =>
    by_cases b : now ≤ s.start
    · simp [b]
    · by_cases n : s.ninety < now
      · simp [b, n, UInt64.not_le.mpr n]
      · cases s.enrolled <;> simp [b, n, UInt64.not_lt.mp n, Evidence.enrolled]
  | _ => simp

/-- The provision fails exactly when, after duties began, the 90 days passed without completion,
or the supervisor was not enrolled when duties began.  The enrollment is not read once the 90 days
have passed, so missing evidence of it does not hide the failure. -/
theorem provision_failed_iff (s : Supervisor) (now : UInt64) :
    s.provision now = .failed ↔
      (∃ t, s.act = .done t ∧ s.start < t ∧ (s.ninety < t ∨ s.enrolled = .no)) ∨
      (s.act = .outstanding ∧ s.start < now ∧ (s.ninety < now ∨ s.enrolled = .no)) := by
  unfold Supervisor.provision
  cases s.act with
  | done t =>
    by_cases b : t ≤ s.start
    · simp [b, UInt64.not_lt.mpr b]
    · have b' := UInt64.not_le.mp b
      by_cases n : s.ninety < t
      · simp [b, b', n]
      · cases s.enrolled <;> simp [b, b', n, Evidence.enrolled]
  | outstanding =>
    by_cases b : now ≤ s.start
    · simp [b, UInt64.not_lt.mpr b]
    · have b' := UInt64.not_le.mp b
      by_cases n : s.ninety < now
      · simp [b, b', n]
      · cases s.enrolled <;> simp [b, b', n, Evidence.enrolled]
  | _ => simp

/-- Missing or contradictory evidence of completion gives an unknown or inconsistent provision and
contribution, whatever the dates and the enrollment. -/
theorem supervisor_evidence (st ni : UInt64) (e : Evidence) (now : UInt64) :
    (⟨st, ni, e, .unknown⟩ : Supervisor).provision now = .unknown ∧
      (⟨st, ni, e, .unknown⟩ : Supervisor).completion now = .unknown ∧
      (⟨st, ni, e, .inconsistent⟩ : Supervisor).provision now = .inconsistent ∧
      (⟨st, ni, e, .inconsistent⟩ : Supervisor).completion now = .inconsistent :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem better_met (a b : Finding) : a.better b = .met ↔ a = .met ∨ b = .met := by
  cases a <;> cases b <;> decide

theorem completion_met_foldl (now : UInt64) (ss : List Supervisor) (a : Finding) :
    ss.foldl (fun a s => a.better (s.completion now)) a = .met ↔
      a = .met ∨ ∃ s ∈ ss, s.completion now = .met := by
  induction ss generalizing a with
  | nil => simp
  | cons s ss ih => simp [ih, better_met, or_assoc]

theorem completion_met (s : Supervisor) (now : UInt64) :
    s.completion now = .met ↔ ∃ t, s.act = .done t := by
  unfold Supervisor.completion
  cases s.act with
  | outstanding =>
    by_cases b : s.start < now ∧ now ≤ s.ninety
    · cases s.enrolled <;> simp [b, Evidence.enrolled]
    · simp [b]
  | _ => simp

/-- An agent's completion finding is met exactly when some designated supervisor has completed
the authorized course. -/
theorem completion_met_iff (ss : List Supervisor) (now : UInt64) :
    completion ss now = .met ↔ ∃ s ∈ ss, ∃ t, s.act = .done t := by
  unfold completion
  rw [completion_met_foldl]
  simp [completion_met]

theorem better_enrolled (a b : Finding) :
    a.better b = .enrolledOnly ↔
      (a = .enrolledOnly ∨ b = .enrolledOnly) ∧ a.standing ≤ 1 ∧ b.standing ≤ 1 := by
  cases a <;> cases b <;> decide

theorem better_standing (a b : Finding) :
    (a.better b).standing ≤ 1 ↔ a.standing ≤ 1 ∧ b.standing ≤ 1 := by
  cases a <;> cases b <;> decide

theorem completion_enrolled_foldl (now : UInt64) (ss : List Supervisor) (a : Finding) :
    ss.foldl (fun a s => a.better (s.completion now)) a = .enrolledOnly ↔
      (a = .enrolledOnly ∨ ∃ s ∈ ss, s.completion now = .enrolledOnly) ∧ a.standing ≤ 1 ∧
        ∀ s ∈ ss, (s.completion now).standing ≤ 1 := by
  induction ss generalizing a with
  | nil => cases a <;> simp [Finding.standing]
  | cons s ss ih =>
    simp only [List.foldl_cons, ih, better_enrolled, better_standing, List.mem_cons,
      exists_eq_or_imp, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, ⟨la, lc⟩, l3⟩
      refine ⟨?_, la, lc, l3⟩
      rcases h1 with ⟨a | c, -, -⟩ | e
      · exact .inl a
      · exact .inr (.inl c)
      · exact .inr (.inr e)
    · rintro ⟨h1, la, lc, l3⟩
      refine ⟨?_, ⟨la, lc⟩, l3⟩
      rcases h1 with a | c | e
      · exact .inl ⟨.inl a, la, lc⟩
      · exact .inl ⟨.inr c, la, lc⟩
      · exact .inr e

theorem completion_standing (s : Supervisor) (now : UInt64) :
    (s.completion now).standing ≤ 1 ↔
      s.completion now = .enrolledOnly ∨ s.completion now = .failed := by
  unfold Supervisor.completion
  cases s.act with
  | outstanding =>
    by_cases b : s.start < now ∧ now ≤ s.ninety
    · cases s.enrolled <;> simp [b, Evidence.enrolled, Finding.standing]
    · simp [b, Finding.standing]
  | _ => simp [Finding.standing]

/-- An agent's completion finding is enrolled only exactly when every designated supervisor is
enrolled only or failed and at least one is enrolled only.  The model then reports that no
supervisor has completed the course while one is enrolled within 90 days of starting duties, and
it does not decide whether that satisfies the requirement that at least one supervisor has
completed the course. -/
theorem completion_enrolled_iff (ss : List Supervisor) (now : UInt64) :
    completion ss now = .enrolledOnly ↔
      (∃ s ∈ ss, s.completion now = .enrolledOnly) ∧
        ∀ s ∈ ss, s.completion now = .enrolledOnly ∨ s.completion now = .failed := by
  unfold completion
  rw [completion_enrolled_foldl]
  simp only [reduceCtorEq, false_or, Finding.standing, Nat.zero_le, true_and]
  constructor
  · rintro ⟨h, all⟩
    exact ⟨h, fun s m => (completion_standing s now).mp (all s m)⟩
  · rintro ⟨h, all⟩
    exact ⟨h, fun s m => (completion_standing s now).mpr (all s m)⟩

/-- A supervisor counts as enrolled only exactly when the course is outstanding, duties began,
the 90 days have not passed, and the supervisor was enrolled when duties began. -/
theorem completion_enrolled (s : Supervisor) (now : UInt64) :
    s.completion now = .enrolledOnly ↔
      s.act = .outstanding ∧ s.start < now ∧ now ≤ s.ninety ∧ s.enrolled = .yes := by
  unfold Supervisor.completion
  cases s.act with
  | outstanding =>
    by_cases b : s.start < now ∧ now ≤ s.ninety
    · cases s.enrolled <;> simp [b, Evidence.enrolled]
    · simp only [b, ↓reduceIte, reduceCtorEq, true_and, false_iff]
      exact fun ⟨x, y, _⟩ => b ⟨x, y⟩
  | _ => simp

/-- A supervisor contributes failed exactly when the course is outstanding and duties have not
begun, the 90 days have passed, or the supervisor was not enrolled. -/
theorem completion_failed (s : Supervisor) (now : UInt64) :
    s.completion now = .failed ↔
      s.act = .outstanding ∧ (now ≤ s.start ∨ s.ninety < now ∨ s.enrolled = .no) := by
  unfold Supervisor.completion
  cases s.act with
  | outstanding =>
    by_cases b : s.start < now ∧ now ≤ s.ninety
    · have b1 : ¬ now ≤ s.start := UInt64.not_le.mpr b.1
      have b2 : ¬ s.ninety < now := UInt64.not_lt.mpr b.2
      cases s.enrolled <;> simp [b, b1, b2, Evidence.enrolled]
    · simp only [b, ↓reduceIte, true_and, true_iff]
      by_cases l1 : s.start < now
      · exact .inr (.inl (UInt64.not_le.mp fun l2 => b ⟨l1, l2⟩))
      · exact .inl (UInt64.not_lt.mp l1)
  | _ => simp

theorem better_failed (a b : Finding) (ha : a.Completion) (hb : b.Completion) :
    a.better b = .failed ↔ a = .failed ∧ b = .failed := by
  revert ha hb
  unfold Finding.Completion
  cases a <;> cases b <;> decide

theorem completion_completion (s : Supervisor) (now : UInt64) : (s.completion now).Completion := by
  unfold Supervisor.completion Finding.Completion
  cases s.act with
  | outstanding =>
    dsimp only
    by_cases b : s.start < now ∧ now ≤ s.ninety
    · rw [ite_eq_left b]
      cases s.enrolled <;> simp [Evidence.enrolled]
    · rw [ite_eq_right b]
      simp
  | _ => simp

theorem better_completion' (a b : Finding) (ha : a.Completion) (hb : b.Completion) :
    (a.better b).Completion := by
  unfold Finding.better
  split
  · exact hb
  · exact ha

/-- An agent's completion finding is failed exactly when every designated supervisor contributes
failed, which includes an agent with no designated supervisor listed. -/
theorem completion_failed_iff (ss : List Supervisor) (now : UInt64) :
    completion ss now = .failed ↔ ∀ s ∈ ss, s.completion now = .failed := by
  unfold completion
  suffices h : ∀ a : Finding, a.Completion →
      (ss.foldl (fun (a : Finding) (s : Supervisor) => a.better (s.completion now)) a =
        .failed ↔ a = .failed ∧ ∀ s ∈ ss, s.completion now = .failed) by
    rw [h .failed (by unfold Finding.Completion; decide)]
    simp
  intro a ha
  induction ss generalizing a with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih _ (better_completion' a _ ha (completion_completion s now)),
      better_failed a _ ha (completion_completion s now), and_assoc]

/-- An authorization for the corrective requirement leaves the notice finding unchanged. -/
theorem incident_separate (g : Incident) (now : UInt64) (e : Evidence) (d d' : Due) (x : Bool) :
    ({ g with correctable := e, notice := d } : Incident).correctiveFinding now =
        g.correctiveFinding now ∧
      ({ g with corrective := d', excepted := x } : Incident).noticeFinding now =
        g.noticeFinding now :=
  ⟨rfl, rfl⟩

theorem notice_meaning (g : Incident) (now : UInt64) :
    (g.noticeFinding now = .notApplicable ↔ g.correctable = .yes) ∧
      (g.correctable = .no → g.noticeFinding now = g.notice.finding now) := by
  refine ⟨?_, fun c => by simp [Incident.noticeFinding, c]⟩
  have hn : g.notice.finding now ≠ .notApplicable := by
    unfold Due.finding
    split
    · split <;> decide
    · split <;> decide
    · decide
    · decide
  unfold Incident.noticeFinding
  cases g.correctable <;> simp [hn]
  · split <;> simp
  · split <;> simp

/-- The summary of a program: every applicable item is met exactly when none failed, none is
unknown, and none is inconsistent. -/
theorem program_summary (p : Program) :
    p.AllMet ↔ ¬ p.Failed ∧ ¬ p.Unknown ∧ ¬ p.Inconsistent := allMet_iff p

end Demos.ATC.Fuel
