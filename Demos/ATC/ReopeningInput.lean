module

public import Demos.ATC.ReopeningInputSpec
public import Demos.ATC.Reopening

@[expose] public section

/-! This module defines the host's grouped computation of the seven finding words of a reopening
from a partial observation and proves its meaning.  The host never forms the product of all fields.
It lists the alternatives of the report group (issuer, reported airport, runway, and action, at most
48), of the selection group (selector and six bits, at most 192), and of each factor category (at
most 3).  It evaluates FacilityPlan's `authority` and `report` calls on the report alternatives, the
four findings of its `selection` call on the selection alternatives, and its `factor` call on each
category's alternatives, all with identity word 1.

`fuse` gives a group's word for one finding: 1 when every answer is met, 2 when every answer fails,
and 4 otherwise.  The safety review's word is 1 when every category's word is 1, 2 when some
category's word is 2 (every alternative of that category fails), and 4 otherwise.  `represented_iff`
shows that the groups represent exactly the records that fit the observation, and `input_fused` that
the computed words meet `FusedFindings` over those records for any actual record that fits.
`input_code` states the code of `Demos.ATC.Reopening.step` on the computed words, and
`input_code_typed` restates it in the typed vocabulary. -/

namespace Demos.ATC.Reopening.Input

open FacilityPlan (Within Bit Holds)

/-! Legal values. -/

def Issuer.all : List Issuer := [.none, .management, .military, .control, .aircraft, .other]

def Tag.all : List Tag := [.one, .two]

def Selector.all : List Selector := [.supervisor, .delegated, .other]

def Assessment.all : List Assessment := [.considered, .notApplicable, .omitted]

def bools : List Bool := [false, true]

theorem Issuer.mem_all (x : Issuer) : x ∈ Issuer.all := by cases x <;> simp [Issuer.all]

theorem Tag.mem_all (x : Tag) : x ∈ Tag.all := by cases x <;> simp [Tag.all]

theorem Selector.mem_all (x : Selector) : x ∈ Selector.all := by cases x <;> simp [Selector.all]

theorem Assessment.mem_all (x : Assessment) : x ∈ Assessment.all := by
  cases x <;> simp [Assessment.all]

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

/-- The alternatives of an observed field: its known value, or every legal value. -/
def Observed.choices {α : Type} (all : List α) : Observed α → List α
  | .known x => [x]
  | .unknown => all

/-- When `all` lists every legal value, the alternatives of a field are exactly the values that
it admits. -/
theorem Observed.mem_choices {α : Type} {all : List α} (full : ∀ x, x ∈ all) (o : Observed α)
    (y : α) : y ∈ o.choices all ↔ o.Admits y := by
  cases o <;> simp [Observed.choices, Observed.Admits, full]

theorem Observed.length_choices {α : Type} {all : List α} (o : Observed α)
    (one : 1 ≤ all.length) : (o.choices all).length ≤ all.length := by
  cases o <;> simp [Observed.choices, one]

/-! The groups. -/

/-- The fields of the report group. -/
structure ReportChoice where
  issuer : Issuer
  airport : Tag
  runway : Tag
  action : Tag

/-- The fields of the selection group. -/
structure SelectionChoice where
  selector : Selector
  delegation : Bool
  affected : Bool
  coordinated : Bool
  competing : Bool
  windFirst : Bool
  compliant : Bool

def reportChoices (o : Observation) : List ReportChoice :=
  (o.issuer.choices Issuer.all).flatMap fun i =>
    (o.airport.choices Tag.all).flatMap fun a =>
      (o.runway.choices Tag.all).flatMap fun w =>
        (o.action.choices Tag.all).map fun x => ⟨i, a, w, x⟩

def selectionChoices (o : Observation) : List SelectionChoice :=
  (o.selector.choices Selector.all).flatMap fun s =>
    (o.delegation.choices bools).flatMap fun d =>
      (o.affected.choices bools).flatMap fun af =>
        (o.coordinated.choices bools).flatMap fun co =>
          (o.competing.choices bools).flatMap fun cp =>
            (o.windFirst.choices bools).flatMap fun wf =>
              (o.compliant.choices bools).map fun cm => ⟨s, d, af, co, cp, wf, cm⟩

def categoryChoices (o : Observation) (i : Fin 7) : List Assessment :=
  (o.safety i).choices Assessment.all

theorem mem_reportChoices (o : Observation) (x : ReportChoice) :
    x ∈ reportChoices o ↔ o.issuer.Admits x.issuer ∧ o.airport.Admits x.airport ∧
      o.runway.Admits x.runway ∧ o.action.Admits x.action := by
  rcases x with ⟨i, a, w, act⟩
  simp only [reportChoices, List.mem_flatMap, List.mem_map, Observed.mem_choices Issuer.mem_all,
    Observed.mem_choices Tag.mem_all, ReportChoice.mk.injEq]
  constructor
  · rintro ⟨_, h₁, _, h₂, _, h₃, _, h₄, rfl, rfl, rfl, rfl⟩
    exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨_, h₁, _, h₂, _, h₃, _, h₄, rfl, rfl, rfl, rfl⟩

theorem mem_selectionChoices (o : Observation) (s : SelectionChoice) :
    s ∈ selectionChoices o ↔ o.selector.Admits s.selector ∧ o.delegation.Admits s.delegation ∧
      o.affected.Admits s.affected ∧ o.coordinated.Admits s.coordinated ∧
      o.competing.Admits s.competing ∧ o.windFirst.Admits s.windFirst ∧
      o.compliant.Admits s.compliant := by
  rcases s with ⟨s, d, af, co, cp, wf, cm⟩
  simp only [selectionChoices, List.mem_flatMap, List.mem_map,
    Observed.mem_choices Selector.mem_all, Observed.mem_choices mem_bools,
    SelectionChoice.mk.injEq]
  constructor
  · rintro ⟨_, h₁, _, h₂, _, h₃, _, h₄, _, h₅, _, h₆, _, h₇, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨_, h₁, _, h₂, _, h₃, _, h₄, _, h₅, _, h₆, _, h₇, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_categoryChoices (o : Observation) (i : Fin 7) (a : Assessment) :
    a ∈ categoryChoices o i ↔ (o.safety i).Admits a :=
  Observed.mem_choices Assessment.mem_all _ _

def ReportChoice.of (r : Record) : ReportChoice := ⟨r.issuer, r.airport, r.runway, r.action⟩

def SelectionChoice.of (r : Record) : SelectionChoice :=
  ⟨r.selector, r.delegation, r.affected, r.coordinated, r.competing, r.windFirst, r.compliant⟩

/-- The records that the groups represent: a report alternative, the observed reported version,
a selection alternative, and an alternative of each category. -/
def Represented (o : Observation) (r : Record) : Prop :=
  ReportChoice.of r ∈ reportChoices o ∧ r.reported = o.reported ∧
    SelectionChoice.of r ∈ selectionChoices o ∧ ∀ i, r.safety i ∈ categoryChoices o i

/-- The groups represent exactly the records that fit the observation. -/
theorem represented_iff (o : Observation) (r : Record) : Represented o r ↔ Fits o r := by
  simp only [Represented, Fits, mem_reportChoices, mem_selectionChoices, mem_categoryChoices,
    ReportChoice.of, SelectionChoice.of, and_assoc]

/-! A completion. -/

def Observed.pick {α : Type} (d : α) : Observed α → α
  | .known x => x
  | .unknown => d

theorem Observed.admits_pick {α : Type} (d : α) (o : Observed α) : o.Admits (o.pick d) := by
  cases o <;> simp [Observed.pick, Observed.Admits]

/-- The completion that takes the first legal value of each unknown field. -/
def Observation.pick (o : Observation) : Record where
  issuer := o.issuer.pick .none
  airport := o.airport.pick .one
  runway := o.runway.pick .one
  action := o.action.pick .one
  reported := o.reported
  selector := o.selector.pick .supervisor
  delegation := o.delegation.pick false
  affected := o.affected.pick false
  coordinated := o.coordinated.pick false
  competing := o.competing.pick false
  windFirst := o.windFirst.pick false
  compliant := o.compliant.pick false
  safety := fun i => (o.safety i).pick .considered

theorem pick_fits (o : Observation) : Fits o o.pick :=
  ⟨Observed.admits_pick _ _, Observed.admits_pick _ _, Observed.admits_pick _ _,
    Observed.admits_pick _ _, rfl, Observed.admits_pick _ _, Observed.admits_pick _ _,
    Observed.admits_pick _ _, Observed.admits_pick _ _, Observed.admits_pick _ _,
    Observed.admits_pick _ _, Observed.admits_pick _ _, fun _ => Observed.admits_pick _ _⟩

/-- Every observation has a completion. -/
theorem exists_fits (o : Observation) : ∃ r, Fits o r := ⟨o.pick, pick_fits o⟩

/-! Sizes of the groups. -/

theorem length_flatMap_le {α β : Type} {l : List α} {f : α → List β} {n : Nat}
    (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a (by simp)
    have hl := ih fun x m => h x (by simp [m])
    rw [Nat.succ_mul]
    omega

theorem length_flatMap_le_of {α β : Type} {l : List α} {f : α → List β} {k n : Nat}
    (hl : l.length ≤ k) (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ k * n :=
  Nat.le_trans (length_flatMap_le h) (Nat.mul_le_mul_right n hl)

/-- The host evaluates at most 48 report alternatives, 192 selection alternatives, and 3
alternatives of each category. -/
theorem group_sizes (o : Observation) :
    (reportChoices o).length ≤ 48 ∧ (selectionChoices o).length ≤ 192 ∧
      ∀ i, (categoryChoices o i).length ≤ 3 := by
  have t (x : Observed Tag) : (x.choices Tag.all).length ≤ 2 :=
    Observed.length_choices x (by decide)
  have b (x : Observed Bool) : (x.choices bools).length ≤ 2 :=
    Observed.length_choices x (by decide)
  refine ⟨?_, ?_, fun i => Observed.length_choices _ (by decide)⟩
  · refine length_flatMap_le_of (n := 8) (Observed.length_choices _ (by decide)) fun _ _ => ?_
    refine length_flatMap_le_of (n := 4) (t _) fun _ _ => ?_
    refine length_flatMap_le_of (n := 2) (t _) fun _ _ => ?_
    simpa using t _
  · refine length_flatMap_le_of (n := 64) (Observed.length_choices _ (by decide)) fun _ _ => ?_
    refine length_flatMap_le_of (n := 32) (b _) fun _ _ => ?_
    refine length_flatMap_le_of (n := 16) (b _) fun _ _ => ?_
    refine length_flatMap_le_of (n := 8) (b _) fun _ _ => ?_
    refine length_flatMap_le_of (n := 4) (b _) fun _ _ => ?_
    refine length_flatMap_le_of (n := 2) (b _) fun _ _ => ?_
    simpa using b _

/-! The host's answers. -/

/-- 1 when every answer is 1, 2 when every answer is 2, and 4 otherwise. -/
def fuse (answers : List UInt64) : UInt64 :=
  if answers.all (· == 1) then 1 else if answers.all (· == 2) then 2 else 4

def authorityCode (x : ReportChoice) : UInt64 := (FacilityPlan.authority 1 x.issuer.word).a

def matchingCode (version reported : UInt64) (x : ReportChoice) : UInt64 :=
  (FacilityPlan.report 1 1 1 version 1 x.airport.word x.runway.word reported x.action.word).a

def selectionReply (s : SelectionChoice) : FacilityPlan.Reply4 :=
  FacilityPlan.selection 1 s.selector.word (boolWord s.delegation) (boolWord s.affected)
    (boolWord s.coordinated) (boolWord s.competing) (boolWord s.windFirst) (boolWord s.compliant)

def categoryCode (i : Fin 7) (a : Assessment) : UInt64 :=
  (FacilityPlan.factor 1 (UInt64.ofNat (i.val + 1)) a.knownWord a.consideredWord).a

/-- The word of category `i + 1`. -/
def categoryWord (o : Observation) (i : Fin 7) : UInt64 :=
  fuse ((categoryChoices o i).map (categoryCode i))

/-- The safety review's word: 1 when every category's word is 1, 2 when some category's word is
2 (every alternative of that category fails), and 4 otherwise. -/
def safetyWord (o : Observation) : UInt64 :=
  if (List.finRange 7).all fun i => categoryWord o i == 1 then 1
  else if (List.finRange 7).any fun i => categoryWord o i == 2 then 2
  else 4

/-- The seven finding words that the host computes for the opening of airport 1 and runway 1
at `version`. -/
def inputFindings (o : Observation) (version : UInt64) : Findings UInt64 where
  authority := fuse ((reportChoices o).map authorityCode)
  matching := fuse ((reportChoices o).map (matchingCode version o.reported))
  selector := fuse ((selectionChoices o).map fun s => (selectionReply s).a)
  coordination := fuse ((selectionChoices o).map fun s => (selectionReply s).b)
  wind := fuse ((selectionChoices o).map fun s => (selectionReply s).c)
  procedures := fuse ((selectionChoices o).map fun s => (selectionReply s).d)
  factors := safetyWord o

/-! The fusion of one group. -/

theorem fuse_one (l : List UInt64) : fuse l = 1 ↔ ∀ c ∈ l, c = 1 := by
  unfold fuse
  by_cases h1 : (l.all fun c => c == 1) = true
  · simp only [h1, ↓reduceIte, true_iff]
    simpa using h1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro e
      split at e <;> exact absurd e (by decide)
    · intro all
      exact absurd (by simpa using all) h1

theorem fuse_two {l : List UInt64} (ne : l ≠ []) : fuse l = 2 ↔ ∀ c ∈ l, c = 2 := by
  obtain ⟨c, mem⟩ := List.exists_mem_of_ne_nil l ne
  unfold fuse
  by_cases h1 : (l.all fun c => c == 1) = true
  · simp only [h1, ↓reduceIte]
    have one : c = 1 := by simpa using List.all_eq_true.mp h1 c mem
    exact ⟨fun e => absurd e (by decide), fun all => absurd (one.symm.trans (all c mem))
      (by decide)⟩
  · by_cases h2 : (l.all fun c => c == 2) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, true_iff]
      simpa using h2
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun e => absurd e (by decide), fun all => absurd (by simpa using all) h2⟩

theorem fuse_range (l : List UInt64) : 1 ≤ fuse l ∧ fuse l ≤ 4 := by
  unfold fuse
  split
  · decide
  · split <;> decide

/-- A group whose alternatives are the projections of the fitting records, and in which any
alternative can replace the group's fields of a fitting record, has a fused word with the
`Fused` meaning for a finding that the group's answer decides. -/
theorem fused_group {β : Type} {o : Observation} {alts : List β} {proj : Record → β}
    {set : β → Record → Record} {P : Evidence → Prop} {code : β → UInt64}
    (mem : ∀ r, Fits o r → proj r ∈ alts)
    (fit : ∀ x ∈ alts, ∀ r, Fits o r → Fits o (set x r))
    (get : ∀ x r, proj (set x r) = x)
    (link : ∀ r, Fits o r → (P r.evidence ↔ code (proj r) = 1))
    (valid : ∀ x, code x = 1 ∨ code x = 2) :
    Fused (Fitting o) P (fuse (alts.map code)) := by
  obtain ⟨r₀, f₀⟩ := exists_fits o
  have each (Q : UInt64 → Prop) :
      (∀ r, Fits o r → Q (code (proj r))) ↔ ∀ x ∈ alts, Q (code x) := by
    constructor
    · intro h x m
      have := h (set x r₀) (fit x m r₀ f₀)
      rwa [get] at this
    · intro h r f
      exact h _ (mem r f)
  have two (x : β) : code x = 2 ↔ ¬ code x = 1 := by
    rcases valid x with e | e <;> rw [e] <;> decide
  have meets : (∀ e, Fitting o e → P e) ↔ ∀ x ∈ alts, code x = 1 := by
    rw [← each fun c => c = 1]
    constructor
    · intro h r f
      exact (link r f).mp (h _ ⟨r, f, rfl⟩)
    · rintro h _ ⟨r, f, rfl⟩
      exact (link r f).mpr (h r f)
  have fails : (∀ e, Fitting o e → ¬ P e) ↔ ∀ x ∈ alts, code x = 2 := by
    rw [← each fun c => c = 2]
    constructor
    · intro h r f
      exact (two _).mpr fun one => h _ ⟨r, f, rfl⟩ ((link r f).mpr one)
    · rintro h _ ⟨r, f, rfl⟩ p
      exact (two _).mp (h r f) ((link r f).mp p)
  have ne : alts.map code ≠ [] := by
    intro e
    rw [List.map_eq_nil_iff] at e
    rw [e] at mem
    exact List.not_mem_nil (mem r₀ f₀)
  refine ⟨?_, ?_, fuse_range _⟩
  · rw [fuse_one, meets, List.forall_mem_map]
  · rw [fuse_two ne, fails, List.forall_mem_map]

/-! The answers of the typed alternatives. -/

theorem verdict_valid {V P : Prop} [Decidable V] [Decidable P] (v : V) :
    FacilityPlan.verdict V P = 1 ∨ FacilityPlan.verdict V P = 2 := by
  unfold FacilityPlan.verdict
  by_cases p : P <;> simp [v, p]

theorem boolWord_valid (b : Bool) : Bit (boolWord b) := by cases b <;> decide

theorem holds_boolWord (b : Bool) : Holds (boolWord b) ↔ b = true := by cases b <;> decide

theorem Tag.within (t : Tag) : Within t.word 1 2 := by cases t <;> decide

theorem Selector.within (s : Selector) : Within s.word 1 3 := by cases s <;> decide

theorem authorityCode_eq (x : ReportChoice) :
    authorityCode x = 1 ↔ x.issuer = .management ∨ x.issuer = .military := by
  unfold authorityCode
  cases x.issuer <;> decide

theorem authorityCode_valid (x : ReportChoice) : authorityCode x = 1 ∨ authorityCode x = 2 := by
  unfold authorityCode
  cases x.issuer <;> decide

theorem matchingCode_valid (version reported : UInt64) (x : ReportChoice) :
    matchingCode version reported x = 1 ∨ matchingCode version reported x = 2 := by
  simp only [matchingCode, FacilityPlan.report_spec]
  exact verdict_valid ⟨by decide, Tag.within _⟩

theorem matchingCode_eq (version reported : UInt64) (x : ReportChoice) :
    matchingCode version reported x = 1 ↔
      x.airport = .one ∧ x.runway = .one ∧ x.action = .one ∧ reported = version := by
  rcases x with ⟨i, a, w, act⟩
  simp only [matchingCode, FacilityPlan.report_spec, FacilityPlan.verdict_one,
    FacilityPlan.Matches, FacilityPlan.Change.mk.injEq]
  cases a <;> cases w <;> cases act <;> simp [Tag.word, Within, UInt64.toNat_inj]

theorem selectionReply_valid (s : SelectionChoice) :
    ((selectionReply s).a = 1 ∨ (selectionReply s).a = 2) ∧
      ((selectionReply s).b = 1 ∨ (selectionReply s).b = 2) ∧
      ((selectionReply s).c = 1 ∨ (selectionReply s).c = 2) ∧
      ((selectionReply s).d = 1 ∨ (selectionReply s).d = 2) := by
  have v : Within s.selector.word 1 3 ∧ Bit (boolWord s.delegation) ∧
      Bit (boolWord s.affected) ∧ Bit (boolWord s.coordinated) ∧ Bit (boolWord s.competing) ∧
      Bit (boolWord s.windFirst) ∧ Bit (boolWord s.compliant) :=
    ⟨Selector.within _, boolWord_valid _, boolWord_valid _, boolWord_valid _, boolWord_valid _,
      boolWord_valid _, boolWord_valid _⟩
  simp only [selectionReply, FacilityPlan.selection_spec]
  exact ⟨verdict_valid v, verdict_valid v, verdict_valid v, verdict_valid v⟩

theorem selectionReply_a (s : SelectionChoice) :
    (selectionReply s).a = 1 ↔
      s.selector = .supervisor ∨ (s.selector = .delegated ∧ s.delegation = true) := by
  simp only [selectionReply, FacilityPlan.selection_spec, FacilityPlan.verdict_one,
    Selector.within, boolWord_valid, holds_boolWord, true_and, FacilityPlan.Selector]
  cases s.selector <;> simp [Selector.word]

theorem selectionReply_b (s : SelectionChoice) :
    (selectionReply s).b = 1 ↔ (s.affected = true → s.coordinated = true) := by
  simp only [selectionReply, FacilityPlan.selection_spec, FacilityPlan.verdict_one,
    Selector.within, boolWord_valid, holds_boolWord, true_and, FacilityPlan.AffectedCoordination]

theorem selectionReply_c (s : SelectionChoice) :
    (selectionReply s).c = 1 ↔ (s.competing = true → s.windFirst = true) := by
  simp only [selectionReply, FacilityPlan.selection_spec, FacilityPlan.verdict_one,
    Selector.within, boolWord_valid, holds_boolWord, true_and, FacilityPlan.WindPreference]

theorem selectionReply_d (s : SelectionChoice) :
    (selectionReply s).d = 1 ↔ s.compliant = true := by
  simp only [selectionReply, FacilityPlan.selection_spec, FacilityPlan.verdict_one,
    Selector.within, boolWord_valid, holds_boolWord, true_and, FacilityPlan.Compliance]

theorem categoryCode_eq (i : Fin 7) (a : Assessment) : categoryCode i a = 1 ↔ a ≠ .omitted := by
  revert i
  cases a <;> decide

theorem categoryCode_valid (i : Fin 7) (a : Assessment) :
    categoryCode i a = 1 ∨ categoryCode i a = 2 := by
  revert i
  cases a <;> decide

/-! The findings of a record. -/

theorem authority_link (r : Record) :
    AuthorityResult r.evidence ↔ authorityCode (ReportChoice.of r) = 1 :=
  (authority_met 1 r.evidence).symm

theorem matching_link (version : UInt64) (r : Record) :
    ReportResult 1 1 version r.evidence ↔ matchingCode version r.reported (ReportChoice.of r) = 1 :=
  (report_met 1 1 1 version r.evidence).symm

theorem selector_link (r : Record) :
    SelectorResult r.evidence ↔ (selectionReply (SelectionChoice.of r)).a = 1 :=
  (selector_met 1 r.evidence).symm

theorem coordination_link (r : Record) :
    CoordinationResult r.evidence ↔ (selectionReply (SelectionChoice.of r)).b = 1 :=
  (coordination_met 1 r.evidence).symm

theorem wind_link (r : Record) :
    WindResult r.evidence ↔ (selectionReply (SelectionChoice.of r)).c = 1 :=
  (wind_met 1 r.evidence).symm

theorem procedures_link (r : Record) :
    ProceduresResult r.evidence ↔ (selectionReply (SelectionChoice.of r)).d = 1 :=
  (procedures_met 1 r.evidence).symm

theorem factors_link (r : Record) :
    FactorsResult r.evidence ↔ ∀ i, categoryCode i (r.safety i) = 1 := by
  rw [← factors_met]
  simp only [Record.evidence, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, beq_iff_eq]
  rfl

/-! Replacing a group's fields. -/

def ReportChoice.set (x : ReportChoice) (r : Record) : Record :=
  { r with issuer := x.issuer, airport := x.airport, runway := x.runway, action := x.action }

def SelectionChoice.set (s : SelectionChoice) (r : Record) : Record :=
  { r with
    selector := s.selector
    delegation := s.delegation
    affected := s.affected
    coordinated := s.coordinated
    competing := s.competing
    windFirst := s.windFirst
    compliant := s.compliant }

def setSafety (i : Fin 7) (a : Assessment) (r : Record) : Record :=
  { r with safety := fun j => if j = i then a else r.safety j }

theorem report_group (o : Observation) :
    (∀ r, Fits o r → ReportChoice.of r ∈ reportChoices o) ∧
      (∀ x ∈ reportChoices o, ∀ r, Fits o r → Fits o (x.set r)) ∧
      ∀ x r, ReportChoice.of (x.set r) = x := by
  refine ⟨fun r f => (mem_reportChoices o _).mpr ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1⟩,
    fun x m r f => ?_, fun _ _ => rfl⟩
  obtain ⟨hi, ha, hw, hx⟩ := (mem_reportChoices o x).mp m
  exact ⟨hi, ha, hw, hx, f.2.2.2.2⟩

theorem selection_group (o : Observation) :
    (∀ r, Fits o r → SelectionChoice.of r ∈ selectionChoices o) ∧
      (∀ s ∈ selectionChoices o, ∀ r, Fits o r → Fits o (s.set r)) ∧
      ∀ s r, SelectionChoice.of (s.set r) = s := by
  refine ⟨fun r f => (mem_selectionChoices o _).mpr ?_, fun s m r f => ?_, fun _ _ => rfl⟩
  · obtain ⟨-, -, -, -, -, h⟩ := f
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := (mem_selectionChoices o s).mp m
    obtain ⟨f₁, f₂, f₃, f₄, f₅, -, -, -, -, -, -, -, f₁₃⟩ := f
    exact ⟨f₁, f₂, f₃, f₄, f₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, f₁₃⟩

/-! The safety review. -/

theorem categoryWord_one (o : Observation) (i : Fin 7) :
    categoryWord o i = 1 ↔ ∀ a ∈ categoryChoices o i, categoryCode i a = 1 := by
  rw [categoryWord, fuse_one, List.forall_mem_map]

theorem categoryChoices_ne (o : Observation) (i : Fin 7) : categoryChoices o i ≠ [] := by
  intro e
  have := (mem_categoryChoices o i _).mpr (Observed.admits_pick .considered (o.safety i))
  rw [e] at this
  exact List.not_mem_nil this

theorem categoryWord_two (o : Observation) (i : Fin 7) :
    categoryWord o i = 2 ↔ ∀ a ∈ categoryChoices o i, categoryCode i a = 2 := by
  rw [categoryWord, fuse_two, List.forall_mem_map]
  intro e
  rw [List.map_eq_nil_iff] at e
  exact categoryChoices_ne o i e

theorem safetyWord_one (o : Observation) : safetyWord o = 1 ↔ ∀ i, categoryWord o i = 1 := by
  unfold safetyWord
  by_cases h : ((List.finRange 7).all fun i => categoryWord o i == 1) = true
  · simp only [h, ↓reduceIte, true_iff]
    simpa using h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro e
      split at e <;> exact absurd e (by decide)
    · intro all
      exact absurd (by simpa using all) h

theorem safetyWord_two (o : Observation) : safetyWord o = 2 ↔ ∃ i, categoryWord o i = 2 := by
  unfold safetyWord
  by_cases h : ((List.finRange 7).all fun i => categoryWord o i == 1) = true
  · simp only [h, ↓reduceIte]
    constructor
    · intro e
      exact absurd e (by decide)
    · rintro ⟨i, two⟩
      have one : categoryWord o i = 1 := by simpa using List.all_eq_true.mp h i (by simp)
      rw [one] at two
      exact absurd two (by decide)
  · by_cases g : ((List.finRange 7).any fun i => categoryWord o i == 2) = true
    · simp only [h, g, Bool.false_eq_true, ↓reduceIte, true_iff]
      simpa using g
    · simp only [h, g, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun e => absurd e (by decide), fun some => absurd (by simpa using some) g⟩

theorem safetyWord_range (o : Observation) : 1 ≤ safetyWord o ∧ safetyWord o ≤ 4 := by
  unfold safetyWord
  split
  · decide
  · split <;> decide

theorem setSafety_fits {o : Observation} {r : Record} (f : Fits o r) {i : Fin 7} {a : Assessment}
    (m : a ∈ categoryChoices o i) : Fits o (setSafety i a r) := by
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₁, f₁₂, f₁₃⟩ := f
  refine ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₁, f₁₂, fun j => ?_⟩
  simp only [setSafety]
  split
  · rename_i e
    subst e
    exact (mem_categoryChoices o _ a).mp m
  · exact f₁₃ j

/-- The safety review's word has the `Fused` meaning: 1 exactly when every fitting record has
every factor result, and 2 exactly when none has. -/
theorem safety_fused (o : Observation) : Fused (Fitting o) FactorsResult (safetyWord o) := by
  obtain ⟨r₀, f₀⟩ := exists_fits o
  have meets : (∀ e, Fitting o e → FactorsResult e) ↔ ∀ i, categoryWord o i = 1 := by
    simp only [categoryWord_one]
    constructor
    · intro h i a m
      have := (factors_link _).mp (h _ ⟨setSafety i a r₀, setSafety_fits f₀ m, rfl⟩) i
      simpa [setSafety] using this
    · rintro h _ ⟨r, f, rfl⟩
      exact (factors_link r).mpr fun i =>
        h i _ ((mem_categoryChoices o i _).mpr (f.2.2.2.2.2.2.2.2.2.2.2.2 i))
  have fails : (∀ e, Fitting o e → ¬ FactorsResult e) ↔ ∃ i, categoryWord o i = 2 := by
    simp only [categoryWord_two]
    constructor
    · intro h
      refine Classical.byContradiction fun none => ?_
      have ok (i : Fin 7) : ∃ a ∈ categoryChoices o i, categoryCode i a = 1 := by
        refine Classical.byContradiction fun n => none ⟨i, fun a m => ?_⟩
        rcases categoryCode_valid i a with e | e
        · exact absurd ⟨a, m, e⟩ n
        · exact e
      let r : Record := { r₀ with safety := fun i => Classical.choose (ok i) }
      have fr : Fits o r := by
        obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₁, f₁₂, -⟩ := f₀
        exact ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₁, f₁₂, fun i =>
          (mem_categoryChoices o i _).mp (Classical.choose_spec (ok i)).1⟩
      exact h _ ⟨r, fr, rfl⟩ ((factors_link r).mpr fun i => (Classical.choose_spec (ok i)).2)
    · rintro ⟨i, all⟩ _ ⟨r, f, rfl⟩ res
      have one := (factors_link r).mp res i
      have two := all _ ((mem_categoryChoices o i _).mpr (f.2.2.2.2.2.2.2.2.2.2.2.2 i))
      rw [one] at two
      exact absurd two (by decide)
  exact ⟨(safetyWord_one o).trans meets.symm, (safetyWord_two o).trans fails.symm,
    safetyWord_range o⟩

/-! The meaning of the computed findings. -/

/-- For any actual record that fits the observation, the computed words meet `FusedFindings`
over the evidence of the fitting records. -/
theorem input_fused (o : Observation) (version : UInt64) (actual : Record)
    (fit : Fits o actual) :
    FusedFindings (Fitting o) actual.evidence 1 1 version (inputFindings o version) := by
  obtain ⟨rm, rf, rg⟩ := report_group o
  obtain ⟨sm, sf, sg⟩ := selection_group o
  refine ⟨⟨actual, fit, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, safety_fused o⟩
  · exact fused_group rm rf rg (fun r _ => authority_link r) authorityCode_valid
  · refine fused_group rm rf rg (fun r f => ?_) (matchingCode_valid version o.reported)
    rw [matching_link, f.2.2.2.2.1]
  · exact fused_group sm sf sg (fun r _ => selector_link r) fun s => (selectionReply_valid s).1
  · exact fused_group sm sf sg (fun r _ => coordination_link r)
      fun s => (selectionReply_valid s).2.1
  · exact fused_group sm sf sg (fun r _ => wind_link r) fun s => (selectionReply_valid s).2.2.1
  · exact fused_group sm sf sg (fun r _ => procedures_link r)
      fun s => (selectionReply_valid s).2.2.2

/-- The reopening call on the computed words forwards exactly when the runway is recorded
closed, the proposed version is newer, and every complete record that fits the observation has
every positive result. -/
theorem input_code (c v version : UInt64) (o : Observation) :
    (step c v 4 version (inputFindings o version).authority (inputFindings o version).matching
        (inputFindings o version).selector (inputFindings o version).coordination
        (inputFindings o version).wind (inputFindings o version).procedures
        (inputFindings o version).factors).code = 1 ↔
      c = 1 ∧ v < version ∧ ∀ r, Fits o r → Positive 1 1 version r.evidence := by
  obtain ⟨a, fa⟩ := exists_fits o
  rw [fused_iff c v 1 1 version (Fitting o) a.evidence _ (input_fused o version a fa)]
  constructor
  · rintro ⟨c1, lt, all⟩
    exact ⟨c1, lt, fun r f => all _ ⟨r, f, rfl⟩⟩
  · rintro ⟨c1, lt, all⟩
    exact ⟨c1, lt, fun _ ⟨r, f, e⟩ => e ▸ all r f⟩

/-- A forwarded reopening on the computed words has every positive result for the actual record
when the actual record fits the observation. -/
theorem input_sound {c v version : UInt64} {o : Observation} {actual : Record}
    (fit : Fits o actual)
    (code : (step c v 4 version (inputFindings o version).authority
      (inputFindings o version).matching (inputFindings o version).selector
      (inputFindings o version).coordination (inputFindings o version).wind
      (inputFindings o version).procedures (inputFindings o version).factors).code = 1) :
    Positive 1 1 version actual.evidence :=
  ((input_code c v version o).mp code).2.2 actual fit

/-- With a closure word 0 or 1, the reopening call on the computed words is never malformed. -/
theorem input_valid {c : UInt64} (v version : UInt64) (o : Observation) (hc : c ≤ 1) :
    (step c v 4 version (inputFindings o version).authority (inputFindings o version).matching
        (inputFindings o version).selector (inputFindings o version).coordination
        (inputFindings o version).wind (inputFindings o version).procedures
        (inputFindings o version).factors).code ≠ 0 := by
  obtain ⟨a, fa⟩ := exists_fits o
  obtain ⟨-, ha, hm, hs, ho, hw, hr, hf⟩ := input_fused o version a fa
  rw [Ne, (code_iff _ _ _ _ _ _ _ _ _ _ _).1]
  refine fun bad => bad ⟨hc, by decide, by decide, fun x m => ?_⟩
  have five (w : UInt64) (h : 1 ≤ w ∧ w ≤ 4) : 1 ≤ w ∧ w ≤ 5 :=
    ⟨h.1, UInt64.le_trans h.2 (by decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact five _ ha.2.2
  · exact five _ hm.2.2
  · exact five _ hs.2.2
  · exact five _ ho.2.2
  · exact five _ hw.2.2
  · exact five _ hr.2.2
  · exact five _ hf.2.2

/-! The typed reading. -/

/-- `Positive` for a record is `Acceptable`. -/
theorem positive_iff (version : UInt64) (r : Record) :
    Positive 1 1 version r.evidence ↔ Acceptable version r := by
  rw [Positive, authority_link, matching_link, selector_link, coordination_link, wind_link,
    procedures_link, factors_link, authorityCode_eq, matchingCode_eq, selectionReply_a,
    selectionReply_b, selectionReply_c, selectionReply_d]
  simp only [categoryCode_eq, ReportChoice.of, SelectionChoice.of, Acceptable, and_assoc]

/-- The reopening call on the computed words in the typed vocabulary. -/
theorem input_code_typed (c v version : UInt64) (o : Observation) :
    (step c v 4 version (inputFindings o version).authority (inputFindings o version).matching
        (inputFindings o version).selector (inputFindings o version).coordination
        (inputFindings o version).wind (inputFindings o version).procedures
        (inputFindings o version).factors).code = 1 ↔
      c = 1 ∧ v < version ∧ ∀ r, Fits o r → Acceptable version r := by
  rw [input_code]
  simp only [positive_iff]

/-! Coverage of the categories. -/

/-- The evidence of every record has one factor call for each category 1 to 7, in order, each
with identity word 1. -/
theorem factors_cover (r : Record) :
    r.evidence.factors.map (fun x => x.2.1) = [1, 2, 3, 4, 5, 6, 7] ∧
      ∀ x ∈ r.evidence.factors, x.1 = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [Record.evidence, List.map_map]
    show ((List.finRange 7).map fun i => UInt64.ofNat (i.val + 1)) = _
    decide
  · simp [Record.evidence]

/-- Evidence that lacks a factor call for some category 1 to 7, an empty list included, is the
evidence of no record, so of no fitting record. -/
theorem missing_category {e : Evidence} {c : UInt64} (hc : c ∈ [1, 2, 3, 4, 5, 6, 7])
    (miss : ∀ x ∈ e.factors, x.2.1 ≠ c) : ¬ ∃ r : Record, r.evidence = e := by
  rintro ⟨r, rfl⟩
  have items := (factors_cover r).1
  have : c ∈ r.evidence.factors.map (fun x => x.2.1) := by rw [items]; exact hc
  obtain ⟨x, m, e⟩ := List.mem_map.mp this
  exact miss x m e

end Demos.ATC.Reopening.Input
