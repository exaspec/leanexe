module

public import Demos.ATC.Rescue
public import Demos.ATC.RescueWords
public import Demos.ATC.IssuedProof

@[expose] public section

/-! The word steps against the specification over arbitrary records.

* Each outcome of `Over` is exclusive when the cases are not empty (`over_iff`), so a criterion has
  one outcome, `judge`.
* The operational record: the conditions word after any record gives each condition's evidence
  in force (`conditions_run`).  Its reply to a condition is the outcome of `Ready`, to an operation
  the outcome of `Operation` with the conditions in force, and to an emergency the outcome of
  `Emergency` (`capability_reply`).
* The record of a loss: the state after any record is contradictory exactly when the record is
  `Broken`, and otherwise it is the state that the record gives each field (`lossRun_spec`).  The
  words after any record, from four zeros, are that state's words (`loss_words`), and their
  outcome words are the codes of `Response`, `Restoration`, and `Restriction`
  (`loss_words_findings`).
* The demonstration record: each listed vehicle's view after any record of valid events is the
  view that the demonstration in progress gives (`watch_run`).  The tally of the views of a roster
  of nonzero keys and the roster's completeness give the code of `Demo` (`demo_verdict`), and the
  same holds of the words that the calls of `drill`, `tally`, and `verdict` return
  (`verdict_words`). -/

namespace Demos.ATC.Rescue

open Demos.ATC.Rescue.Words

/-! ## One outcome -/

def Outcome.code : Outcome → UInt64
  | .met => 1
  | .failed => 2
  | .pending => 3
  | .unknown => 4
  | .inconsistent => 5

theorem Outcome.code_inj {o o' : Outcome} : o.code = o'.code ↔ o = o' := by
  cases o <;> cases o' <;> decide

/-- The outcome of a criterion over nonempty cases. -/
def judge {α : Type} (cases : List α) (P : α → Prop) [DecidablePred P] : Outcome :=
  if Over cases P .met then .met else if Over cases P .failed then .failed else .unknown

theorem over_judge {α : Type} (cases : List α) (P : α → Prop) [DecidablePred P] :
    Over cases P (judge cases P) := by
  unfold judge
  by_cases hm : Over cases P .met
  · rw [ite_eq_left hm]
    exact hm
  · rw [ite_eq_right hm]
    by_cases hf : Over cases P .failed
    · rw [ite_eq_left hf]
      exact hf
    · rw [ite_eq_right hf]
      refine ⟨Classical.byContradiction fun h => hf fun x m px => h ⟨x, m, px⟩, ?_⟩
      exact Classical.byContradiction fun h =>
        hm fun x m => Classical.byContradiction fun npx => h ⟨x, m, npx⟩

theorem over_unique {α : Type} {cases : List α} (ne : cases ≠ []) {P : α → Prop} {o o' : Outcome}
    (h : Over cases P o) (h' : Over cases P o') : o = o' := by
  obtain ⟨c, mc⟩ := List.exists_mem_of_ne_nil cases ne
  cases o <;> cases o' <;> simp only [Over] at h h'
  all_goals first
    | rfl
    | exact absurd (h c mc) (h' c mc)
    | exact absurd (h' c mc) (h c mc)
    | (obtain ⟨-, y, my, ny⟩ := h'; exact absurd (h y my) ny)
    | (obtain ⟨-, y, my, ny⟩ := h; exact absurd (h' y my) ny)
    | (obtain ⟨⟨y, my, py⟩, -⟩ := h'; exact absurd py (h y my))
    | (obtain ⟨⟨y, my, py⟩, -⟩ := h; exact absurd py (h' y my))

theorem over_iff {α : Type} {cases : List α} (ne : cases ≠ []) (P : α → Prop) [DecidablePred P]
    (o : Outcome) : Over cases P o ↔ judge cases P = o :=
  ⟨fun h => over_unique ne (over_judge cases P) h, fun h => h ▸ over_judge cases P⟩

/-! ## The operational record -/

/-- The word of an Index, 0 when unknown. -/
def indexWord : Option Nat → UInt64
  | none => 0
  | some n => n.toUInt64

/-- The word of a provided Index: 0 unknown, 6 below Index A. -/
def provisionWord : Option Nat → UInt64
  | none => 0
  | some 0 => 6
  | some n => n.toUInt64

def truthWord : Option Bool → UInt64
  | none => 0
  | some true => 1
  | some false => 2

def evidenceWord : Evidence → UInt64
  | .unknown => 0
  | .established => 1
  | .absent => 2

def Condition.index : Condition → UInt64
  | .procedures => 0
  | .recall => 1
  | .published => 2
  | .informed => 3

/-- The words of an item of the operational record: its tag and three values. -/
def Change.words : Change → UInt64 × UInt64 × UInt64 × UInt64
  | .condition c e => (c.index + 1, evidenceWord e, 0, 0)
  | .operation r l p => (5, indexWord r, indexWord l, provisionWord p)
  | .emergency a b c => (6, truthWord a, truthWord b, truthWord c)

/-- A required Index and a group from 1 to 5 or unknown, and a provided Index from 0 to 5 or
unknown. -/
def Change.Valid : Change → Prop
  | .operation r l p => (∀ n ∈ [r, l], ∀ x ∈ n, 1 ≤ x ∧ x ≤ 5) ∧ ∀ x ∈ p, x ≤ 5
  | _ => True

/-- The conditions word after the items of a record, from 0. -/
def conditionsRun (rs : List Change) : UInt64 :=
  rs.foldl (fun s x => (capability s x.words.1 x.words.2.1 x.words.2.2.1 x.words.2.2.2).1) 0

/-- The table of the fields of every conditions word below 256 after setting a field. -/
def fieldTable : Bool :=
  (List.range 256).all fun n => (List.range 4).all fun i => (List.range 3).all fun v =>
    let s := n.toUInt64
    !fieldsOk s || (fieldsOk (setField s i.toUInt64 v.toUInt64) &&
      (List.range 4).all fun j =>
        field (setField s i.toUInt64 v.toUInt64) j.toUInt64 ==
          if j == i then v.toUInt64 else field s j.toUInt64)

theorem fieldTable_eq : fieldTable = true := by decide +kernel

theorem all_lt {n : Nat} {f : UInt64 → Bool} (h : ((List.range n).all fun i => f i.toUInt64) = true)
    {j : UInt64} (lt : j.toNat < n) : f j = true := by
  have := List.all_eq_true.mp h j.toNat (List.mem_range.mpr lt)
  simpa using this

theorem field_set {s i v : UInt64} (ok : fieldsOk s = true) (hi : i < 4) (hv : v ≤ 2) :
    fieldsOk (setField s i v) = true ∧
      ∀ j < 4, field (setField s i v) j = if j = i then v else field s j := by
  have hs : s.toNat < 256 := by
    simp only [fieldsOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    simpa [UInt64.lt_iff_toNat_lt] using ok.1.1.1.1
  have row := all_lt (f := fun s => (List.range 4).all fun i => (List.range 3).all fun v =>
    !fieldsOk s || (fieldsOk (setField s i.toUInt64 v.toUInt64) &&
      (List.range 4).all fun j =>
        field (setField s i.toUInt64 v.toUInt64) j.toUInt64 ==
          if j == i then v.toUInt64 else field s j.toUInt64)) fieldTable_eq hs
  have hi' : i.toNat < 4 := by simpa [UInt64.lt_iff_toNat_lt] using hi
  have hv' : v.toNat < 3 := by
    have := (UInt64.le_iff_toNat_le).mp hv
    simp at this
    omega
  have r1 := List.all_eq_true.mp row i.toNat (List.mem_range.mpr hi')
  have r2 := List.all_eq_true.mp r1 v.toNat (List.mem_range.mpr hv')
  simp only [UInt64.ofNat_toNat, ok, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Nat.toUInt64_eq] at r2
  refine ⟨r2.1, fun j hj => ?_⟩
  have hj' : j.toNat < 4 := by simpa [UInt64.lt_iff_toNat_lt] using hj
  have r3 := List.all_eq_true.mp r2.2 j.toNat (List.mem_range.mpr hj')
  simp only [UInt64.ofNat_toNat, beq_iff_eq] at r3
  rw [r3]
  by_cases e : j = i
  · subst e
    simp
  · have : ¬j.toNat = i.toNat := fun h => e (UInt64.toNat_inj.mp h)
    simp [e, this]

theorem fields_zero : fieldsOk 0 = true ∧ ∀ j < 4, field 0 j = 0 := by
  refine ⟨by decide, fun j _ => ?_⟩
  simp [field]

theorem Condition.index_lt (c : Condition) : c.index < 4 := by cases c <;> decide

theorem Condition.index_inj {c c' : Condition} : c.index = c'.index ↔ c = c' := by
  cases c <;> cases c' <;> decide

theorem evidenceWord_le (e : Evidence) : evidenceWord e ≤ 2 := by cases e <;> decide

theorem status_snoc (c : Condition) (rs : List Change) (x : Change) :
    status c (rs ++ [x]) =
      match x with
      | .condition c' e => if c' = c then e else status c rs
      | _ => status c rs := by
  cases x with
  | condition c' e =>
    by_cases h : c' = c
    · simp [status, List.filterMap_append, h]
    · simp [status, List.filterMap_append, h]
  | operation r l p => simp [status, List.filterMap_append]
  | emergency a b d => simp [status, List.filterMap_append]

/-- After any record, the conditions word is valid and its field of each condition is the word of
the evidence in force. -/
theorem conditions_run (rs : List Change) :
    fieldsOk (conditionsRun rs) = true ∧
      ∀ c : Condition, field (conditionsRun rs) c.index = evidenceWord (status c rs) := by
  induction rs using Issued.concat_induction with
  | nil =>
    refine ⟨fields_zero.1, fun c => ?_⟩
    rw [show conditionsRun [] = 0 from rfl, fields_zero.2 _ (Condition.index_lt c)]
    rfl
  | concat rs x ih =>
    obtain ⟨ok, fs⟩ := ih
    have run : conditionsRun (rs ++ [x]) =
        (capability (conditionsRun rs) x.words.1 x.words.2.1 x.words.2.2.1
          x.words.2.2.2).1 := by
      simp [conditionsRun, List.foldl_append]
    rw [run]
    generalize conditionsRun rs = s at ok fs
    cases x with
    | condition c' e =>
      have set := field_set ok (Condition.index_lt c') (evidenceWord_le e)
      have reply : (capability s (Change.condition c' e).words.1 (Change.condition c' e).words.2.1
          (Change.condition c' e).words.2.2.1 (Change.condition c' e).words.2.2.2).1 =
          setField s c'.index (evidenceWord e) := by
        cases c' <;> cases e <;> simp [capability, Change.words, ok, Condition.index,
          evidenceWord]
      rw [reply]
      refine ⟨set.1, fun c => ?_⟩
      rw [set.2 _ (Condition.index_lt c), status_snoc]
      by_cases h : c' = c
      · subst h
        simp
      · have : ¬c.index = c'.index := fun e => h (Condition.index_inj.mp e).symm
        simp [this, h, fs c]
    | operation r l p =>
      have keep : (capability s (Change.operation r l p).words.1 (Change.operation r l p).words.2.1
          (Change.operation r l p).words.2.2.1 (Change.operation r l p).words.2.2.2).1 = s := by
        unfold capability
        repeat' split
        all_goals simp_all [Change.words]
      rw [keep]
      exact ⟨ok, fun c => by rw [fs c, status_snoc]⟩
    | emergency a b d =>
      have keep : (capability s (Change.emergency a b d).words.1 (Change.emergency a b d).words.2.1
          (Change.emergency a b d).words.2.2.1 (Change.emergency a b d).words.2.2.2).1 = s := by
        unfold capability
        repeat' split
        all_goals simp_all [Change.words]
      rw [keep]
      exact ⟨ok, fun c => by rw [fs c, status_snoc]⟩

def readyOf (a b c d : Evidence) : Option Bool :=
  if a = .established ∧ b = .established ∧ c = .established ∧ d = .established then some true
  else if a = .absent ∨ b = .absent ∨ c = .absent ∨ d = .absent then some false else none

theorem ready_eq (rs : List Change) :
    ready rs = readyOf (status .procedures rs) (status .recall rs) (status .published rs)
      (status .informed rs) := by
  simp only [ready, readyOf, conditions, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    Bool.and_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

def readinessOf (a b c d : UInt64) : UInt64 :=
  if a == 1 && b == 1 && c == 1 && d == 1 then 1
  else if a == 2 || b == 2 || c == 2 || d == 2 then 2 else 4

theorem readiness_table (a b c d : Evidence) :
    readinessOf (evidenceWord a) (evidenceWord b) (evidenceWord c) (evidenceWord d) =
      (judge (truths (readyOf a b c d)) (· = true)).code := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The reply that the conditions word gives to the conditions of (d) after any record is the code
of the outcome of `Ready`. -/
theorem readiness_run (rs : List Change) :
    readiness (conditionsRun rs) = (judge (truths (ready rs)) (· = true)).code := by
  have fs := (conditions_run rs).2
  have e : readiness (conditionsRun rs) = readinessOf (field (conditionsRun rs) 0)
      (field (conditionsRun rs) 1) (field (conditionsRun rs) 2) (field (conditionsRun rs) 3) :=
    rfl
  rw [e, show (0 : UInt64) = Condition.procedures.index from rfl,
    show (1 : UInt64) = Condition.recall.index from rfl,
    show (2 : UInt64) = Condition.published.index from rfl,
    show (3 : UInt64) = Condition.informed.index from rfl, fs, fs, fs, fs, readiness_table,
    ready_eq]

def validIndices : List (Option Nat) := [none, some 1, some 2, some 3, some 4, some 5]

def validProvisions : List (Option Nat) := none :: (List.range 6).map some

def operationCases (r l p : Option Nat) (d : Option Bool) : List (Nat × Nat × Nat × Bool) :=
  (indices r).flatMap fun r => (indices l).flatMap fun l =>
    (provisions p).flatMap fun p => (truths d).map fun d => (r, l, p, d)

def operationTable : Bool :=
  [some true, some false, none].all fun d => validIndices.all fun r => validIndices.all fun l =>
    validProvisions.all fun p =>
      operation (judge (truths d) (· = true)).code (indexWord r) (indexWord l) (provisionWord p) ==
        (judge (operationCases r l p d) fun x => Covered x.1 x.2.1 x.2.2.1 x.2.2.2).code

theorem operationTable_eq : operationTable = true := by decide +kernel

def emergencyCases (a b c : Option Bool) : List (Bool × Bool × Bool) :=
  (truths a).flatMap fun a => (truths b).flatMap fun b => (truths c).map fun c => (a, b, c)

def emergencyTable : Bool :=
  [some true, some false, none].all fun a => [some true, some false, none].all fun b =>
    [some true, some false, none].all fun c =>
      emergency (truthWord a) (truthWord b) (truthWord c) ==
        (judge (emergencyCases a b c) fun x => Responded x.1 x.2.1 x.2.2).code

theorem emergencyTable_eq : emergencyTable = true := by decide +kernel

theorem valid_mem {n : Option Nat} (h : ∀ x ∈ n, 1 ≤ x ∧ x ≤ 5) : n ∈ validIndices := by
  cases n with
  | none => simp [validIndices]
  | some x =>
    have := h x rfl
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [validIndices]

theorem provision_mem {n : Option Nat} (h : ∀ x ∈ n, x ≤ 5) : n ∈ validProvisions := by
  cases n with
  | none => simp [validProvisions]
  | some x =>
    have := h x rfl
    simp only [validProvisions, List.mem_cons, Option.some.injEq, List.mem_map, List.mem_range,
      reduceCtorEq, false_or]
    exact ⟨x, by omega, rfl⟩

theorem provisionWord_le {n : Option Nat} (h : ∀ x ∈ n, x ≤ 5) : provisionWord n ≤ 6 := by
  have := provision_mem h
  simp only [validProvisions, List.range, List.range.loop, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem truth_mem (b : Option Bool) : b ∈ [some true, some false, none] := by
  rcases b with _ | _ | _ <;> simp

theorem cases_ne_nil (r l p : Option Nat) (d : Option Bool) : operationCases r l p d ≠ [] := by
  rcases r with _ | r <;> rcases l with _ | l <;> rcases p with _ | p <;>
    rcases d with _ | _ | _ <;> simp [operationCases, indices, provisions, truths]

theorem emergency_ne_nil (a b c : Option Bool) : emergencyCases a b c ≠ [] := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases c with _ | _ | _ <;>
    simp [emergencyCases, truths]

theorem indexWord_le {n : Option Nat} (h : ∀ x ∈ n, 1 ≤ x ∧ x ≤ 5) : indexWord n ≤ 5 := by
  have := valid_mem h
  simp only [validIndices, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem truthWord_le (b : Option Bool) : truthWord b ≤ 2 := by
  rcases b with _ | _ | _ <;> decide

/-- The replies of the operational record after any record: to the evidence of a condition, the
outcome of `Ready` with it; to an operation with valid Index values, the outcome of `Operation`
with the conditions in force; and to an emergency, the outcome of `Emergency`. -/
theorem capability_reply (rs : List Change) (x : Change) (valid : x.Valid) (o : Outcome) :
    (capability (conditionsRun rs) x.words.1 x.words.2.1 x.words.2.2.1 x.words.2.2.2).2 =
        o.code ↔
      match x with
      | .condition _ _ => Ready (rs ++ [x]) o
      | .operation r l p => Operation r l p (ready rs) o
      | .emergency a b c => Emergency a b c o := by
  have ok := (conditions_run rs).1
  cases x with
  | condition c e =>
    have next : (capability (conditionsRun rs) (Change.condition c e).words.1
        (Change.condition c e).words.2.1 (Change.condition c e).words.2.2.1
        (Change.condition c e).words.2.2.2) =
        (conditionsRun (rs ++ [.condition c e]),
          readiness (conditionsRun (rs ++ [.condition c e]))) := by
      have run : conditionsRun (rs ++ [.condition c e]) =
          (capability (conditionsRun rs) (Change.condition c e).words.1
            (Change.condition c e).words.2.1 (Change.condition c e).words.2.2.1
            (Change.condition c e).words.2.2.2).1 := by
        simp [conditionsRun, List.foldl_append]
      rw [run]
      cases c <;> cases e <;> simp [capability, Change.words, ok, Condition.index, evidenceWord]
    rw [next, readiness_run, Outcome.code_inj]
    exact (over_iff (by cases ready (rs ++ [.condition c e]) <;> simp [truths]) _ o).symm
  | operation r l p =>
    simp only [Change.Valid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at valid
    obtain ⟨⟨vr, vl⟩, vp⟩ := valid
    have valid : _ ∧ _ ∧ _ := ⟨vr, vl, vp⟩
    have reply : (capability (conditionsRun rs) (Change.operation r l p).words.1
        (Change.operation r l p).words.2.1 (Change.operation r l p).words.2.2.1
        (Change.operation r l p).words.2.2.2).2 =
        operation (readiness (conditionsRun rs)) (indexWord r) (indexWord l) (provisionWord p) := by
      have hr := indexWord_le valid.1
      have hl := indexWord_le valid.2.1
      have hp := provisionWord_le valid.2.2
      simp [capability, Change.words, ok, hr, hl, hp]
    rw [reply, readiness_run]
    have row := List.all_eq_true.mp operationTable_eq (ready rs) (truth_mem _)
    have row := List.all_eq_true.mp row r (valid_mem valid.1)
    have row := List.all_eq_true.mp row l (valid_mem valid.2.1)
    have row := List.all_eq_true.mp row p (provision_mem valid.2.2)
    rw [beq_iff_eq.mp row, Outcome.code_inj]
    exact (over_iff (cases_ne_nil r l p (ready rs)) _ o).symm
  | emergency a b c =>
    have reply : (capability (conditionsRun rs) (Change.emergency a b c).words.1
        (Change.emergency a b c).words.2.1 (Change.emergency a b c).words.2.2.1
        (Change.emergency a b c).words.2.2.2).2 =
        emergency (truthWord a) (truthWord b) (truthWord c) := by
      have ha := truthWord_le a
      have hb := truthWord_le b
      have hc := truthWord_le c
      simp [capability, Change.words, ok, ha, hb, hc]
    rw [reply]
    have row := List.all_eq_true.mp emergencyTable_eq a (truth_mem _)
    have row := List.all_eq_true.mp row b (truth_mem _)
    have row := List.all_eq_true.mp row c (truth_mem _)
    rw [beq_iff_eq.mp row, Outcome.code_inj]
    exact (over_iff (emergency_ne_nil a b c) _ o).symm

/-! ## Timed records -/

section Timed

variable {α : Type}

/-- The time of the last event, 0 for an empty record. -/
def lastTime (rs : List (α × UInt64)) : UInt64 := (rs.getLast?.map (·.2)).getD 0

theorem kinds_snoc (rs : List (α × UInt64)) (x : α × UInt64) :
    kinds (rs ++ [x]) = kinds rs ++ [x.1] := by
  simp [kinds]

theorem mem_kinds_snoc {a : α} {rs : List (α × UInt64)} {x : α × UInt64} :
    a ∈ kinds (rs ++ [x]) ↔ a ∈ kinds rs ∨ a = x.1 := by
  simp [kinds_snoc]

theorem lastTime_snoc (rs : List (α × UInt64)) (x : α × UInt64) :
    lastTime (rs ++ [x]) = x.2 := by
  simp [lastTime]

theorem ordered_snoc {rs : List (α × UInt64)} {x : α × UInt64} :
    Ordered (rs ++ [x]) ↔ Ordered rs ∧ ∀ y ∈ rs, y.2.toNat ≤ x.2.toNat := by
  simp [Ordered, List.pairwise_append]

theorem ordered_prefix {rs w : List (α × UInt64)} (h : Ordered (rs ++ w)) : Ordered rs :=
  (List.pairwise_append.mp h).1

theorem ordered_last {rs : List (α × UInt64)} (h : Ordered rs) :
    ∀ y ∈ rs, y.2.toNat ≤ (lastTime rs).toNat := by
  induction rs using Issued.concat_induction with
  | nil => simp
  | concat rs x ih =>
    rw [lastTime_snoc]
    obtain ⟨o, le⟩ := ordered_snoc.mp h
    intro y m
    rcases List.mem_append.mp m with m | m
    · exact le y m
    · rw [List.mem_singleton] at m
      rw [m]
      exact Nat.le_refl _

theorem last_mem {rs : List (α × UInt64)} (ne : rs ≠ []) : ∃ y ∈ rs, y.2 = lastTime rs := by
  obtain ⟨rs', x, rfl⟩ := List.eq_nil_or_concat rs |>.resolve_left ne
  refine ⟨x, by simp, ?_⟩
  simp [lastTime]

/-- In an ordered record, every event is at most a time exactly when the last one is. -/
theorem ordered_snoc_iff {rs : List (α × UInt64)} (h : Ordered rs) (x : α × UInt64) :
    Ordered (rs ++ [x]) ↔ (rs = [] ∨ (lastTime rs).toNat ≤ x.2.toNat) := by
  rw [ordered_snoc]
  constructor
  · rintro ⟨-, le⟩
    by_cases ne : rs = []
    · exact .inl ne
    · obtain ⟨y, m, e⟩ := last_mem ne
      exact .inr (e ▸ le y m)
  · rintro (rfl | le)
    · simp [Ordered]
    · exact ⟨h, fun y m => Nat.le_trans (ordered_last h y m) le⟩

theorem someSplit_snoc {l : List α} {x : α} {P : List α → α → List α → Prop} :
    SomeSplit (l ++ [x]) P ↔ SomeSplit l (fun u y w => P u y (w ++ [x])) ∨ P l x [] := by
  constructor
  · rintro ⟨u, y, w, eq, h⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', z, rfl⟩
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
      exact .inr h
    · have eq' : l ++ [x] = (u ++ y :: w') ++ [z] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact .inl ⟨u, y, w', rfl, by simpa using h⟩
  · rintro (⟨u, y, w, rfl, h⟩ | h)
    · exact ⟨u, y, w ++ [x], by simp, h⟩
    · exact ⟨l, x, [], rfl, h⟩

end Timed

theorem past_iff (a t d : UInt64) : past a t d = true ↔ a.toNat + d.toNat < t.toNat := by
  simp only [past, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  constructor
  · rintro ⟨lt, gt⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt lt)] at gt
    omega
  · intro h
    have lt : a.toNat < t.toNat := by omega
    refine ⟨lt, ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt (UInt64.lt_iff_toNat_lt.mpr lt))]
    omega

theorem soon_iff (a t d : UInt64) : soon a t d = true ↔ t.toNat ≤ a.toNat + d.toNat := by
  simp only [soon, Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  constructor
  · rintro (le | le)
    · omega
    · by_cases h : t.toNat ≤ a.toNat
      · omega
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at le
        omega
  · intro h
    by_cases h' : t.toNat ≤ a.toNat
    · exact .inl h'
    · right
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega

/-! ## The record of one loss -/

def Lapse.tag : Lapse → UInt64
  | .lost => 1 | .restored => 2 | .available => 3 | .unavailable => 4 | .regional => 5
  | .carriers _ => 6 | .due => 7 | .authorized => 8 | .operation _ => 9 | .clock => 10

def Lapse.value : Lapse → UInt64
  | .carriers each => if each then 1 else 0
  | .operation c => truthWord c
  | _ => 0

/-- The response phase that the record gives: 1 answered before the boundary, 2 failed, 3 unknown,
and 0 pending. -/
def respCode (rs : List (Lapse × UInt64)) : UInt64 :=
  if Answered (beforeDue rs) then 1
  else if Passed rs then (if MayAnswer (beforeDue rs) then 3 else 2) else 0

def restCode (rs : List (Lapse × UInt64)) : UInt64 :=
  if RestoredIn rs then 1 else if Closed rs then 2 else 0

def restrCode (rs : List (Lapse × UInt64)) : UInt64 :=
  if Violated rs (some false) then 1 else if Violated rs none then 2 else 0

/-- The state that the record gives each field of `Loss`. -/
def specLoss (rs : List (Lapse × UInt64)) : Loss :=
  ⟨start rs, lastTime rs, !rs.isEmpty, decide (.restored ∈ kinds rs),
    decide (.available ∈ kinds rs), decide (.unavailable ∈ kinds rs),
    decide (.regional ∈ kinds rs), decide (.carriers true ∈ kinds rs ∨ .carriers false ∈ kinds rs),
    decide (.carriers true ∈ kinds rs), decide (.authorized ∈ kinds rs), false, respCode rs,
    restCode rs, restrCode rs⟩

/-- The state after the events of a record, from the state words 0. -/
def lossRun (rs : List (Lapse × UInt64)) : Loss :=
  rs.foldl (fun s x => lossStep s x.1.tag x.2 x.1.value) (unpackLoss 0 0 0 0)

theorem lossRun_snoc (rs : List (Lapse × UInt64)) (x : Lapse × UInt64) :
    lossRun (rs ++ [x]) = lossStep (lossRun rs) x.1.tag x.2 x.1.value := by
  simp [lossRun, List.foldl_append]

theorem start_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    start (rs ++ [x]) = start rs := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil ne
  rfl

theorem exists_first {α : Type} {a : α} {rs : List (α × UInt64)} (h : a ∈ kinds rs) :
    ∃ u t w, rs = u ++ (a, t) :: w ∧ a ∉ kinds u := by
  induction rs with
  | nil => simp [kinds] at h
  | cons y ys ih =>
    by_cases e : y.1 = a
    · exact ⟨[], y.2, ys, by simp [← e], by simp [kinds]⟩
    · have : a ∈ kinds ys := by
        simp only [kinds, List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨u, t, w, rfl, n⟩ := ih this
      exact ⟨y :: u, t, w, rfl, by simp [kinds, Ne.symm e]; simpa [kinds] using n⟩

theorem takeWhile_snoc {β : Type} (p : β → Bool) (l : List β) (x : β) :
    (l ++ [x]).takeWhile p = if l.all p then l ++ [x].takeWhile p else l.takeWhile p := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    by_cases hy : p y = true
    · simp only [List.cons_append, List.takeWhile_cons, hy, ↓reduceIte, ih, List.all_cons,
        Bool.true_and]
      split <;> simp
    · simp [hy]

theorem takeWhile_self {β : Type} (p : β → Bool) :
    ∀ l : List β, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | y :: ys, h => by
    simp [h y (by simp), takeWhile_self p ys (fun x m => h x (by simp [m]))]

/-- An event that closes the response: the boundary event or an event after the window. -/
def Closes (t0 : UInt64) (x : Lapse × UInt64) : Prop := x.1 = .due ∨ Late t0 x.2

instance (t0 : UInt64) (x : Lapse × UInt64) : Decidable (Closes t0 x) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem open_iff (t0 : UInt64) (x : Lapse × UInt64) :
    (x.1 != .due && !decide (t0.toNat + window < x.2.toNat)) = true ↔ ¬Closes t0 x := by
  simp [Closes, Late]

theorem passed_all (rs : List (Lapse × UInt64)) :
    ¬Passed rs ↔
      (rs.all fun x => x.1 != .due && !decide ((start rs).toNat + window < x.2.toNat)) = true := by
  rw [List.all_eq_true]
  simp only [open_iff, Closes, not_or, Passed, not_exists, not_and]
  constructor
  · rintro ⟨nd, nl⟩ y m
    exact ⟨fun e => nd (by simp only [kinds, List.mem_map]; exact ⟨y, m, e⟩), nl y m⟩
  · intro h
    refine ⟨fun d => ?_, fun y m => (h y m).2⟩
    obtain ⟨y, m, e⟩ := List.mem_map.mp d
    exact (h y m).1 e

theorem beforeDue_self {rs : List (Lapse × UInt64)} (np : ¬Passed rs) : beforeDue rs = rs := by
  unfold beforeDue
  exact takeWhile_self _ rs (List.all_eq_true.mp ((passed_all rs).mp np))

theorem passed_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    Passed (rs ++ [x]) ↔ Passed rs ∨ Closes (start rs) x := by
  simp only [Passed, Closes, start_snoc ne, mem_kinds_snoc, List.mem_append, List.mem_singleton]
  constructor
  · rintro ((d | d) | ⟨y, m | rfl, l⟩)
    · exact .inl (.inl d)
    · exact .inr (.inl d.symm)
    · exact .inl (.inr ⟨y, m, l⟩)
    · exact .inr (.inr l)
  · rintro ((d | ⟨y, m, l⟩) | (d | l))
    · exact .inl (.inl d)
    · exact .inr ⟨y, .inl m, l⟩
    · exact .inl (.inr d.symm)
    · exact .inr ⟨x, .inr rfl, l⟩

theorem beforeDue_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    beforeDue (rs ++ [x]) =
      if Passed rs then beforeDue rs else if Closes (start rs) x then rs else rs ++ [x] := by
  unfold beforeDue
  rw [start_snoc ne, takeWhile_snoc]
  by_cases p : Passed rs
  · have : ¬(rs.all fun x => x.1 != .due &&
        !decide ((start rs).toNat + window < x.2.toNat)) = true :=
      fun h => ((passed_all rs).mpr h) p
    simp only [this, Bool.false_eq_true, ↓reduceIte, p]
  · have all := (passed_all rs).mp p
    have self := beforeDue_self p
    unfold beforeDue at self
    simp only [all, ↓reduceIte, p]
    by_cases c : Closes (start rs) x
    · have : ¬(x.1 != .due && !decide ((start rs).toNat + window < x.2.toNat)) = true :=
        fun h => (open_iff _ x).mp h c
      simp [this, c]
    · have : (x.1 != .due && !decide ((start rs).toNat + window < x.2.toNat)) = true :=
        (open_iff _ x).mpr c
      simp [this, c]

theorem respCode_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    respCode (rs ++ [x]) =
      if Passed rs then respCode rs
      else if Closes (start rs) x then (if Answered rs then 1 else if MayAnswer rs then 3 else 2)
      else if Answered (rs ++ [x]) then 1 else 0 := by
  unfold respCode
  rw [beforeDue_snoc ne]
  simp only [passed_snoc ne]
  by_cases p : Passed rs
  · simp [p]
  · rw [beforeDue_self p]
    by_cases c : Closes (start rs) x
    · simp [p, c]
    · have np : ¬Passed (rs ++ [x]) := by
        rw [passed_snoc ne]
        exact fun h => h.elim p c
      simp [p, c]

theorem restoredIn_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    RestoredIn (rs ++ [x]) ↔ RestoredIn rs ∨ (x.1 = .restored ∧ ¬Late (start rs) x.2) := by
  simp only [RestoredIn, start_snoc ne, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨y, m | rfl, h⟩
    · exact .inl ⟨y, m, h⟩
    · exact .inr h
  · rintro (⟨y, m, h⟩ | h)
    · exact ⟨y, .inl m, h⟩
    · exact ⟨x, .inr rfl, h⟩

theorem closed_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    Closed (rs ++ [x]) ↔ Closed rs ∨ (.restored ∉ kinds rs ∧ Late (start rs) x.2) := by
  simp only [Closed, start_snoc ne]
  rw [someSplit_snoc]

theorem violated_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64)
    (c : Option Bool) :
    Violated (rs ++ [x]) c ↔ Violated rs c ∨ (x.1 = .operation c ∧ Late (start rs) x.2 ∧
      .restored ∉ kinds rs ∧ .authorized ∉ kinds rs) := by
  simp only [Violated, start_snoc ne]
  rw [someSplit_snoc]

theorem late_mono {t0 t t' : UInt64} (h : Late t0 t) (le : t.toNat ≤ t'.toNat) : Late t0 t' := by
  unfold Late at *
  omega

/-- A restoration within the window comes before every event after it, so the window cannot also
close; the restoration code is the outcome of exactly one of the two. -/
theorem restored_not_closed {rs : List (Lapse × UInt64)} (o : Ordered rs) (r : RestoredIn rs) :
    ¬Closed rs := by
  rintro ⟨u, y, w, rfl, nu, late⟩
  obtain ⟨z, mz, zr, nl⟩ := r
  rcases List.mem_append.mp mz with mu | mw
  · exact nu (by simp only [kinds, List.mem_map]; exact ⟨z, mu, zr⟩)
  · rcases List.mem_cons.mp mw with rfl | mw
    · exact nl late
    · have : y.2.toNat ≤ z.2.toNat := by
        have := (List.pairwise_append.mp o).2.1
        have p := List.pairwise_cons.mp this
        exact p.1 z mw
      exact nl (late_mono late this)

theorem restCode_zero {rs : List (Lapse × UInt64)} (h : restCode rs = 0) :
    .restored ∉ kinds rs := by
  intro m
  obtain ⟨u, t, w, rfl, nu⟩ := exists_first m
  unfold restCode at h
  by_cases late : Late (start (u ++ (.restored, t) :: w)) t
  · have : Closed (u ++ (.restored, t) :: w) := ⟨u, _, w, rfl, nu, late⟩
    by_cases ri : RestoredIn (u ++ (.restored, t) :: w) <;> simp_all
  · have : RestoredIn (u ++ (.restored, t) :: w) := ⟨(.restored, t), by simp, rfl, late⟩
    simp_all

theorem restCode_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) {x : Lapse × UInt64}
    (o : Ordered (rs ++ [x])) :
    restCode (rs ++ [x]) =
      if restCode rs = 0 then
        (if Late (start rs) x.2 then 2 else if x.1 = .restored then 1 else 0)
      else restCode rs := by
  have o' := ordered_prefix o
  by_cases z : restCode rs = 0
  · have nr := restCode_zero z
    have ni : ¬RestoredIn rs := fun r => by unfold restCode at z; simp [r] at z
    have nc : ¬Closed rs := fun c => by
      unfold restCode at z
      by_cases r : RestoredIn rs <;> simp_all
    rw [ite_eq_left z]
    unfold restCode
    simp only [restoredIn_snoc ne, closed_snoc ne]
    by_cases late : Late (start rs) x.2
    · simp [ni, nc, nr, late]
    · by_cases e : x.1 = .restored <;> simp [ni, nc, nr, late, e]
  · rw [ite_eq_right z]
    unfold restCode at z ⊢
    by_cases r : RestoredIn rs
    · simp [restoredIn_snoc ne, r]
    · have c : Closed rs := by by_cases c : Closed rs <;> simp_all
      have late : Late (start rs) x.2 := by
        obtain ⟨u, y, w, eq, -, l⟩ := c
        apply late_mono l
        have := (ordered_snoc.mp o).2 y (by rw [eq]; simp)
        exact this
      simp [restoredIn_snoc ne, closed_snoc ne, r, c, late]

theorem restrCode_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    restrCode (rs ++ [x]) =
      if Late (start rs) x.2 ∧ .restored ∉ kinds rs ∧ .authorized ∉ kinds rs then
        (if x.1 = .operation (some false) then 1
          else if x.1 = .operation none ∧ restrCode rs = 0 then 2 else restrCode rs)
      else restrCode rs := by
  unfold restrCode
  simp only [violated_snoc ne]
  by_cases a : Late (start rs) x.2 ∧ .restored ∉ kinds rs ∧ .authorized ∉ kinds rs
  · rw [ite_eq_left a]
    by_cases f : x.1 = .operation (some false)
    · simp [f, a]
    · by_cases n : x.1 = .operation none
      · have vf : ¬(x.1 = .operation (some false)) := f
        by_cases v1 : Violated rs (some false) <;> by_cases v2 : Violated rs none <;>
          simp [n, a, v1, v2]
      · by_cases v1 : Violated rs (some false) <;> by_cases v2 : Violated rs none <;>
          simp [f, n, a, v1, v2]
  · rw [ite_eq_right a]
    have na : ∀ c, ¬(x.1 = .operation c ∧ Late (start rs) x.2 ∧ .restored ∉ kinds rs ∧
        .authorized ∉ kinds rs) := fun c ⟨_, h⟩ => a h
    simp only [na, or_false]

theorem broken_mono {rs : List (Lapse × UInt64)} (b : Broken rs) (x : Lapse × UInt64) :
    Broken (rs ++ [x]) := by
  refine ⟨by simp, fun ⟨bg, o⟩ => b.2 ⟨?_, ordered_prefix o⟩⟩
  obtain ⟨y, ys, eq⟩ := List.exists_cons_of_ne_nil b.1
  subst eq
  simp only [List.cons_append, Begins] at bg ⊢
  exact ⟨bg.1, fun m => bg.2 (by rw [kinds_snoc]; exact List.mem_append_left _ m)⟩

theorem broken_snoc_iff {rs : List (Lapse × UInt64)} (nb : ¬Broken rs) (x : Lapse × UInt64) :
    Broken (rs ++ [x]) ↔ (rs = [] ∧ x.1 ≠ .lost) ∨
      (rs ≠ [] ∧ (x.1 = .lost ∨ x.2.toNat < (lastTime rs).toNat)) := by
  by_cases e : rs = []
  · subst e
    obtain ⟨k, t⟩ := x
    cases k <;> simp [Broken, Begins, Ordered, kinds]
  · have f : Begins rs ∧ Ordered rs := by simpa [Broken, e] using nb
    obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil e
    have o := (ordered_snoc_iff f.2 x)
    simp only [Broken, List.cons_append, ne_eq, not_false_eq_true, true_and,
      List.cons_ne_nil, false_and, false_or] at f ⊢
    simp only [List.cons_append] at o
    rw [o]
    simp only [Begins, kinds, List.map_cons, List.map_append, List.map_nil, List.mem_cons,
      List.mem_append] at f ⊢
    obtain ⟨⟨yl, nl⟩, -⟩ := f
    by_cases kl : x.1 = .lost <;> by_cases lt : x.2.toNat < (lastTime (y :: ys)).toNat <;>
      simp_all <;> grind

theorem tag_one (k : Lapse) : k.tag = 1 ↔ k = .lost := by cases k <;> simp [Lapse.tag]

theorem specLoss_nil : specLoss [] = unpackLoss 0 0 0 0 := by decide

theorem single_split {β : Type} {y : β} {u w : List β} {x : β} (eq : [y] = u ++ x :: w) :
    u = [] ∧ x = y ∧ w = [] := by
  rcases u with _ | ⟨z, u⟩
  · simp only [List.nil_append, List.cons.injEq] at eq
    exact ⟨rfl, eq.1.symm, eq.2.symm⟩
  · simp at eq

theorem specLoss_lost (t : UInt64) :
    specLoss [(.lost, t)] = ⟨t, t, true, false, false, false, false, false, false, false, false,
      0, 0, 0⟩ := by
  have nl : ¬Late t t := by unfold Late; omega
  have nc : ¬Closed [(.lost, t)] := by
    rintro ⟨u, x, w, eq, -, late⟩
    obtain ⟨-, rfl, -⟩ := single_split eq
    exact nl late
  have nv : ∀ c, ¬Violated [(.lost, t)] c := by
    rintro c ⟨u, x, w, eq, op, -⟩
    obtain ⟨-, rfl, -⟩ := single_split eq
    cases op
  have nr : ¬RestoredIn [(.lost, t)] := by simp [RestoredIn]
  have np : ¬Passed [(.lost, t)] := by
    simp only [Passed, kinds, start, List.map_cons, List.map_nil, List.mem_cons, reduceCtorEq,
      List.not_mem_nil, or_false, false_or, List.head?_cons, Option.map_some, Option.getD_some,
      exists_eq_left]
    exact nl
  rw [show specLoss [(.lost, t)] = ⟨t, t, true, false, false, false, false, false, false, false,
    false, respCode [(.lost, t)], restCode [(.lost, t)], restrCode [(.lost, t)]⟩ by
      simp [specLoss, start, lastTime, kinds]]
  rw [respCode, beforeDue_self np]
  simp [restCode, restrCode, Answered, kinds, nc, nv, nr, np]

theorem loss_eq {a b : Loss} (h1 : a.start = b.start) (h2 : a.last = b.last)
    (h3 : a.started = b.started) (h4 : a.restored = b.restored) (h5 : a.available = b.available)
    (h6 : a.unavailable = b.unavailable) (h7 : a.regional = b.regional)
    (h8 : a.someCarriers = b.someCarriers) (h9 : a.eachCarrier = b.eachCarrier)
    (h10 : a.authorized = b.authorized) (h11 : a.conflict = b.conflict)
    (h12 : a.response = b.response) (h13 : a.restoration = b.restoration)
    (h14 : a.restriction = b.restriction) : a = b := by
  cases a
  cases b
  simp_all

theorem respCode_passed {rs : List (Lapse × UInt64)} (p : Passed rs) : respCode rs ≠ 0 := by
  unfold respCode
  by_cases a : Answered (beforeDue rs)
  · simp [a]
  · by_cases m : MayAnswer (beforeDue rs) <;> simp [a, p, m]

theorem respCode_free {rs : List (Lapse × UInt64)} (np : ¬Passed rs) :
    respCode rs = if Answered rs then 1 else 0 := by
  unfold respCode
  rw [beforeDue_self np]
  simp [np]

theorem answered_mono {rs : List (Lapse × UInt64)} (a : Answered rs) (x : Lapse × UInt64) :
    Answered (rs ++ [x]) := by
  simp only [Answered, mem_kinds_snoc] at a ⊢
  rcases a with a | ⟨a, b, c⟩
  · exact .inl (.inl a)
  · exact .inr ⟨.inl a, .inl b, .inl c⟩

theorem isEmpty_snoc {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (x : Lapse × UInt64) :
    rs.isEmpty = (rs ++ [x]).isEmpty := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil ne
  rfl

/-- One step of a started record without a contradiction, for an event other than a loss at a
time not before the latest, field by field. -/
def stepped (s : Loss) (tag t v : UInt64) : Loss :=
  let late := past s.start t 172800
  let restored := s.restored || tag == 2
  let unavailable := s.unavailable || tag == 4
  let regional := s.regional || tag == 5
  let eachCarrier := s.eachCarrier || (tag == 6 && v == 1)
  let r1 := if s.restoration == 0 && !s.restored && late then 2 else s.restoration
  let q0 := if s.response == 0 && late then (if mayAnswer s then 3 else 2) else s.response
  let q1 := if tag == 7 && q0 == 0 then (if mayAnswer s then 3 else 2) else q0
  ⟨s.start, t, s.started, restored, s.available || tag == 3, unavailable, regional,
    s.someCarriers || tag == 6, eachCarrier, s.authorized || tag == 8, s.conflict,
    if q1 == 0 && (restored || (unavailable && regional && eachCarrier)) then 1 else q1,
    if tag == 2 && r1 == 0 && !late then 1 else r1,
    if tag == 9 && late && !s.restored && !s.authorized then
      (if v == 2 then 1 else if v == 0 && s.restriction == 0 then 2 else s.restriction)
    else s.restriction⟩

theorem lossStep_stepped {s : Loss} {tag t v : UInt64} (c : s.conflict = false)
    (st : s.started = true) (t1 : tag ≠ 1) (nlt : ¬t < s.last) :
    lossStep s tag t v = stepped s tag t v := by
  have t1' : (tag == 1) = false := by simpa using t1
  unfold lossStep
  simp only [c, st, t1', nlt, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or,
    decide_false]
  unfold lossEvent stepped
  by_cases h2 : tag = 2
  · subst h2
    by_cases l : past s.start t 172800 = true <;> simp [l, answered, mayAnswer]
  by_cases h3 : tag = 3
  · subst h3
    by_cases l : past s.start t 172800 = true <;> simp [l, answered, mayAnswer]
  by_cases h4 : tag = 4
  · subst h4
    by_cases l : past s.start t 172800 = true <;> simp [l, answered, mayAnswer]
  by_cases h5 : tag = 5
  · subst h5
    by_cases l : past s.start t 172800 = true <;> simp [l, answered, mayAnswer]
  by_cases h6 : tag = 6
  · subst h6
    by_cases l : past s.start t 172800 = true <;> simp [l, answered, mayAnswer]
  by_cases h7 : tag = 7
  · subst h7
    by_cases l : past s.start t 172800 = true <;> simp [l, answered, mayAnswer]
  by_cases h8 : tag = 8
  · subst h8
    by_cases l : past s.start t 172800 = true <;> simp [l, answered, mayAnswer]
  by_cases h9 : tag = 9
  · subst h9
    by_cases l : past s.start t 172800 = true <;>
      by_cases ra : s.restored = true <;> by_cases au : s.authorized = true <;>
      simp [l, ra, au, answered, mayAnswer]
  · by_cases l : past s.start t 172800 = true <;>
      simp [l, answered, mayAnswer, h2, h3, h4, h5, h6, h7, h8, h9]

theorem late_iff (a t : UInt64) : past a t 172800 = true ↔ Late a t := by
  rw [past_iff]
  rfl

theorem closes_iff (rs : List (Lapse × UInt64)) (k : Lapse) (t : UInt64) :
    Closes (start rs) (k, t) ↔ k = .due ∨ Late (start rs) t := Iff.rfl

theorem response_stepped {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (k : Lapse) (t : UInt64) :
    (stepped (specLoss rs) k.tag t k.value).response = respCode (rs ++ [(k, t)]) := by
  rw [respCode_snoc ne]
  have st : (specLoss rs).start = start rs := rfl
  have ma : mayAnswer (specLoss rs) = decide (MayAnswer rs) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp [mayAnswer, specLoss, MayAnswer, and_assoc]
  have an : ((decide (Lapse.restored ∈ kinds rs) || k.tag == 2) ||
      ((decide (Lapse.unavailable ∈ kinds rs) || k.tag == 4) &&
        (decide (Lapse.regional ∈ kinds rs) || k.tag == 5) &&
        (decide (Lapse.carriers true ∈ kinds rs) || (k.tag == 6 && k.value == 1)))) =
      decide (Answered (rs ++ [(k, t)])) := by
    rw [Bool.eq_iff_iff]
    cases k with
    | carriers b => cases b <;> simp [Answered, mem_kinds_snoc, Lapse.tag, Lapse.value, and_assoc]
    | operation c => rcases c with _ | _ | _ <;>
        simp [Answered, mem_kinds_snoc, Lapse.tag, Lapse.value, truthWord, and_assoc]
    | _ => simp [Answered, mem_kinds_snoc, Lapse.tag, Lapse.value, and_assoc]
  have due : (k.tag == 7) = decide (k = .due) := by cases k <;> simp [Lapse.tag]
  simp only [stepped, st]
  simp only [ma]
  simp only [specLoss]
  simp only [an, due]
  by_cases p : Passed rs
  · have z := respCode_passed p
    simp [p, z]
  · have rf := respCode_free p
    by_cases a : Answered rs
    · simp only [a, ↓reduceIte] at rf
      simp [p, a, rf, answered_mono a]
    · simp only [a, ↓reduceIte] at rf
      by_cases l : Late (start rs) t
      · have l' : past (start rs) t 172800 = true := (late_iff _ _).mpr l
        by_cases m : MayAnswer rs <;> simp [p, a, l, l', m, rf, Closes]
      · have l' : past (start rs) t 172800 = false := by
          cases h : past (start rs) t 172800
          · rfl
          · exact absurd ((late_iff _ _).mp h) l
        by_cases d : k = .due
        · subst d
          by_cases m : MayAnswer rs <;> simp [p, a, l, l', m, rf, Closes]
        · simp [p, l, l', d, rf, Closes]

theorem restoration_stepped {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (k : Lapse) (t : UInt64)
    (ord : Ordered (rs ++ [(k, t)])) :
    (stepped (specLoss rs) k.tag t k.value).restoration = restCode (rs ++ [(k, t)]) := by
  rw [restCode_snoc ne ord]
  have st : (specLoss rs).start = start rs := rfl
  have two : (k.tag == 2) = decide (k = .restored) := by cases k <;> simp [Lapse.tag]
  simp only [stepped, specLoss]
  rw [two]
  by_cases z : restCode rs = 0
  · have nr := restCode_zero z
    by_cases l : Late (start rs) t
    · have l' : past (start rs) t 172800 = true := (late_iff _ _).mpr l
      simp [z, nr, l, l']
    · have l' : past (start rs) t 172800 = false := by
        cases h : past (start rs) t 172800
        · rfl
        · exact absurd ((late_iff _ _).mp h) l
      by_cases r : k = .restored <;> simp [z, nr, l, l', r]
  · simp [z]

theorem restriction_stepped {rs : List (Lapse × UInt64)} (ne : rs ≠ []) (k : Lapse) (t : UInt64) :
    (stepped (specLoss rs) k.tag t k.value).restriction = restrCode (rs ++ [(k, t)]) := by
  rw [restrCode_snoc ne]
  have st : (specLoss rs).start = start rs := rfl
  simp only [stepped, specLoss]
  by_cases g : Late (start rs) t ∧ Lapse.restored ∉ kinds rs ∧ Lapse.authorized ∉ kinds rs
  · have l' : past (start rs) t 172800 = true := (late_iff _ _).mpr g.1
    rw [ite_eq_left g]
    cases k with
    | operation c => rcases c with _ | _ | _ <;> simp [Lapse.tag, Lapse.value, truthWord, l', g]
    | _ => simp [Lapse.tag]
  · rw [ite_eq_right g]
    have : ¬((k.tag == 9 && past (start rs) t 172800 && !decide (Lapse.restored ∈ kinds rs) &&
        !decide (Lapse.authorized ∈ kinds rs)) = true) := by
      intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact g ⟨(late_iff _ _).mp h.1.1.2, h.1.2, h.2⟩
    exact ite_eq_right this

/-- From the state of an unbroken record, one event gives a contradictory state exactly when the
longer record is broken, and otherwise the state of the longer record. -/
theorem lossStep_spec {rs : List (Lapse × UInt64)} (nb : ¬Broken rs) (x : Lapse × UInt64) :
    (lossStep (specLoss rs) x.1.tag x.2 x.1.value).conflict = decide (Broken (rs ++ [x])) ∧
      (¬Broken (rs ++ [x]) →
        lossStep (specLoss rs) x.1.tag x.2 x.1.value = specLoss (rs ++ [x])) := by
  obtain ⟨k, t⟩ := x
  have bi := broken_snoc_iff nb (k, t)
  by_cases e : rs = []
  · subst e
    simp only [List.nil_append, true_and, ne_eq, not_true_eq_false, false_and, or_false] at bi ⊢
    rw [specLoss_nil]
    by_cases kl : k = .lost
    · subst kl
      have : ¬Broken [(Lapse.lost, t)] := by simp [bi]
      refine ⟨by simp [this, lossStep, unpackLoss, Lapse.tag], fun _ => ?_⟩
      rw [specLoss_lost]
      simp [lossStep, unpackLoss, Lapse.tag]
    · have b : Broken [(k, t)] := bi.mpr kl
      refine ⟨?_, fun nb' => absurd b nb'⟩
      have : k.tag ≠ 1 := fun h => kl ((tag_one k).mp h)
      simp [lossStep, unpackLoss, this, b]
  · have f : Begins rs ∧ Ordered rs := by simpa [Broken, e] using nb
    simp only [e, false_and, false_or, ne_eq, not_false_eq_true, true_and] at bi
    have started : (specLoss rs).started = true := by simp [specLoss, e]
    have conflict : (specLoss rs).conflict = false := rfl
    by_cases kl : k = .lost
    · subst kl
      have b : Broken (rs ++ [(Lapse.lost, t)]) := bi.mpr (.inl rfl)
      exact ⟨by simp [lossStep, conflict, started, Lapse.tag, b], fun nb' => absurd b nb'⟩
    · have tag1 : k.tag ≠ 1 := fun h => kl ((tag_one k).mp h)
      by_cases lt : t.toNat < (lastTime rs).toNat
      · have b : Broken (rs ++ [(k, t)]) := bi.mpr (.inr lt)
        have lt' : t < (specLoss rs).last := UInt64.lt_iff_toNat_lt.mpr lt
        exact ⟨by simp [lossStep, conflict, started, tag1, lt', b], fun nb' => absurd b nb'⟩
      · have ord : Ordered (rs ++ [(k, t)]) :=
          (ordered_snoc_iff f.2 _).mpr (.inr (by simp only; omega))
        have lt' : ¬t < (specLoss rs).last := fun h => lt (UInt64.lt_iff_toNat_lt.mp h)
        have nb' : ¬Broken (rs ++ [(k, t)]) := fun b => (bi.mp b).elim kl lt
        rw [lossStep_stepped conflict started tag1 lt']
        refine ⟨by simp [stepped, conflict, nb'], fun _ => ?_⟩
        apply loss_eq
        · exact (start_snoc e _).symm
        · simp [stepped, specLoss, lastTime_snoc]
        · simp only [stepped, specLoss]
          exact congrArg (!·) (isEmpty_snoc e _)
        · cases k <;> simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
        · cases k <;> simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
        · cases k <;> simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
        · cases k <;> simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
        · cases k with
          | carriers b => cases b <;> simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
          | _ => simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
        · cases k with
          | carriers b => cases b <;> simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag,
              Lapse.value]
          | _ => simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
        · cases k <;> simp [stepped, specLoss, mem_kinds_snoc, Lapse.tag]
        · simp [stepped, specLoss]
        · exact response_stepped e k t
        · exact restoration_stepped e k t ord
        · exact restriction_stepped e k t

theorem lossRun_spec (rs : List (Lapse × UInt64)) :
    (lossRun rs).conflict = decide (Broken rs) ∧ (¬Broken rs → lossRun rs = specLoss rs) := by
  induction rs using Issued.concat_induction with
  | nil => exact ⟨by simp [lossRun, unpackLoss, Broken], fun _ => by simp [lossRun, specLoss_nil]⟩
  | concat rs x ih =>
    by_cases b : Broken rs
    · have b' := broken_mono b x
      have c : (lossRun rs).conflict = true := by simpa [b] using ih.1
      exact ⟨by simp [lossRun_snoc, lossStep, c, b'], fun nb => absurd b' nb⟩
    · rw [lossRun_snoc, ih.2 b]
      exact lossStep_spec b x

theorem mem_beforeDue {a : Lapse} {rs : List (Lapse × UInt64)} (h : a ∈ kinds (beforeDue rs)) :
    a ∈ kinds rs := by
  unfold beforeDue at h
  rw [← List.takeWhile_append_dropWhile (l := rs)
    (p := fun x => x.1 != .due && !decide ((start rs).toNat + window < x.2.toNat))]
  simp only [kinds, List.map_append, List.mem_append] at h ⊢
  exact .inl h

theorem answered_may {rs : List (Lapse × UInt64)} (nc : ¬Contradicted rs)
    (a : Answered (beforeDue rs)) : MayAnswer (beforeDue rs) := by
  rcases a with r | ⟨u, g, c⟩
  · exact .inl r
  · exact .inr ⟨fun av => nc ⟨mem_beforeDue av, mem_beforeDue u⟩, g, .inl c⟩

/-- The findings of the loss record: response, restoration within 48 hours, and restriction. -/
theorem loss_findings (rs : List (Lapse × UInt64)) (o : Outcome) :
    ((lossFindings (lossRun rs)).1 = o.code ↔ Response rs o) ∧
      ((lossFindings (lossRun rs)).2.1 = o.code ↔ Restoration rs o) ∧
      ((lossFindings (lossRun rs)).2.2 = o.code ↔ Restriction rs o) := by
  have run := lossRun_spec rs
  by_cases b : Broken rs
  · have c : (lossRun rs).conflict = true := by simpa [b] using run.1
    cases o <;> simp [lossFindings, c, b, Response, Restoration, Restriction, Outcome.code]
  · rw [run.2 b]
    have ord : Ordered rs := by
      by_cases e : rs = []
      · subst e
        exact List.Pairwise.nil
      · exact (by simpa [Broken, e] using b : Begins rs ∧ Ordered rs).2
    refine ⟨?_, ?_, ?_⟩
    · simp only [lossFindings, specLoss, respCode]
      by_cases ct : Contradicted rs
      · obtain ⟨av, un⟩ := ct
        cases o <;> simp [av, un, Response, b, Contradicted, Outcome.code]
      · have av' : Lapse.available ∈ kinds rs → Lapse.unavailable ∉ kinds rs :=
          fun av un => ct ⟨av, un⟩
        have flag : (decide (Lapse.available ∈ kinds rs) &&
            decide (Lapse.unavailable ∈ kinds rs)) = false := by
          by_cases av : Lapse.available ∈ kinds rs
          · simp [av, av' av]
          · simp [av]
        simp only [flag, Bool.false_eq_true, ↓reduceIte]
        by_cases a : Answered (beforeDue rs)
        · have m := answered_may ct a
          cases o <;> simp [a, m, Response, b, ct, Outcome.code]
        · by_cases d : Passed rs
          · by_cases m : MayAnswer (beforeDue rs) <;> cases o <;>
              simp [a, d, m, Response, b, ct, Outcome.code]
          · cases o <;> simp [a, d, Response, b, ct, Outcome.code]
    · simp only [lossFindings, specLoss, restCode]
      by_cases ri : RestoredIn rs
      · have nc := restored_not_closed ord ri
        cases o <;> simp [ri, nc, Restoration, b, Outcome.code]
      · by_cases c : Closed rs <;> cases o <;> simp [ri, c, Restoration, b, Outcome.code]
    · simp only [lossFindings, specLoss, restrCode]
      by_cases v1 : Violated rs (some false)
      · cases o <;> simp [v1, Restriction, b, Outcome.code]
      · by_cases v0 : Violated rs none
        · cases o <;> simp [v1, v0, Restriction, b, Outcome.code]
        · by_cases r : Lapse.restored ∈ kinds rs <;> by_cases au : Lapse.authorized ∈ kinds rs <;>
            cases o <;> simp [v1, v0, r, au, Restriction, b, Outcome.code]

/-! ## The words of the loss record -/

/-- The phase fields in range: response at most 3, restoration and restriction at most 2. -/
def Fits (s : Loss) : Prop := s.response ≤ 3 ∧ s.restoration ≤ 2 ∧ s.restriction ≤ 2

theorem fits_ite {c : Prop} [Decidable c] {a b : Loss} (ha : Fits a) (hb : Fits b) :
    Fits (if c then a else b) := by
  split <;> assumption

theorem le_ite {c : Prop} [Decidable c] {a b k : UInt64} (ha : a ≤ k) (hb : b ≤ k) :
    (if c then a else b) ≤ k := by
  split <;> assumption

theorem fits_event {s : Loss} (h : Fits s) (tag t v : UInt64) : Fits (lossEvent s tag t v) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold lossEvent
  dsimp only
  repeat' apply fits_ite
  all_goals (refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;>
    repeat' (first | apply le_ite | assumption | decide))

theorem fits_step {s : Loss} (h : Fits s) (tag t v : UInt64) : Fits (lossStep s tag t v) := by
  have e := fits_event h tag t v
  unfold lossStep
  split
  · exact h
  split
  · split
    · exact h
    · exact h
  split
  · exact h
  · refine ⟨?_, e.2.1, e.2.2⟩
    dsimp only
    split
    · decide
    · exact e.1

theorem flags_round : ∀ a b c d e f g h i : Bool,
    let w := bit a 1 + bit b 2 + bit c 4 + bit d 8 + bit e 16 + bit f 32 + bit g 64 + bit h 128 +
      bit i 256
    (w &&& 1 != 0) = a ∧ (w &&& 2 != 0) = b ∧ (w &&& 4 != 0) = c ∧ (w &&& 8 != 0) = d ∧
      (w &&& 16 != 0) = e ∧ (w &&& 32 != 0) = f ∧ (w &&& 64 != 0) = g ∧ (w &&& 128 != 0) = h ∧
      (w &&& 256 != 0) = i ∧ w < 512 := by
  decide +kernel

def phaseTable : Bool :=
  (List.range 4).all fun r => (List.range 3).all fun q => (List.range 3).all fun w =>
    let p := r.toUInt64 + q.toUInt64 * 4 + w.toUInt64 * 16
    p &&& 3 == r.toUInt64 && (p >>> 2) &&& 3 == q.toUInt64 && (p >>> 4) &&& 3 == w.toUInt64 &&
      p < 64

theorem phaseTable_eq : phaseTable = true := by decide +kernel

theorem toNat_lt_of_le {x k : UInt64} (h : x ≤ k) : x.toNat < k.toNat + 1 := by
  have := UInt64.le_iff_toNat_le.mp h
  omega

theorem unpack_pack {n : Loss} (h : Fits n) :
    unpackLoss n.start n.last (packFlags n) (packPhase n) = n ∧
      lossOk (packFlags n) (packPhase n) = true := by
  obtain ⟨st, la, a, b, c, d, e, f, g, hh, i, r, q, w⟩ := n
  obtain ⟨hr, hq, hw⟩ := h
  have fl := flags_round a b c d e f g hh i
  have pr : r.toNat < 4 := toNat_lt_of_le hr
  have pq : q.toNat < 3 := toNat_lt_of_le hq
  have pw : w.toNat < 3 := toNat_lt_of_le hw
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp phaseTable_eq _
    (List.mem_range.mpr pr)) _ (List.mem_range.mpr pq)) _ (List.mem_range.mpr pw)
  simp only [UInt64.ofNat_toNat, Nat.toUInt64_eq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at row
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, p4⟩ := row
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := fl
  simp only [unpackLoss, packFlags, packPhase, lossOk] at *
  simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, p1, p2, p3]
  simp [f10, p4, hq, hw]

theorem lapse_ok (k : Lapse) : (k.tag == 0 || k.tag > 10 || (k.tag == 6 && k.value > 1) ||
    (k.tag == 9 && k.value > 2) || (k.tag != 6 && k.tag != 9 && k.value != 0)) = false := by
  cases k with
  | carriers b => cases b <;> decide
  | operation c => rcases c with _ | _ | _ <;> decide
  | _ => decide

theorem loss_step_words {n : Loss} (h : Fits n) (k : Lapse) (t : UInt64) :
    loss n.start n.last (packFlags n) (packPhase n) k.tag t k.value =
      ((lossStep n k.tag t k.value).start, (lossStep n k.tag t k.value).last,
        packFlags (lossStep n k.tag t k.value), packPhase (lossStep n k.tag t k.value),
        lossFindings (lossStep n k.tag t k.value)) := by
  obtain ⟨u, ok⟩ := unpack_pack h
  unfold loss
  simp only [ok, Bool.not_true, Bool.false_or, lapse_ok k, Bool.false_eq_true, ↓reduceIte, u]

/-- The words after each event of a record, from the state words 0, with the findings of the
empty record. -/
def lossWords (rs : List (Lapse × UInt64)) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  rs.foldl (fun w x => loss w.1 w.2.1 w.2.2.1 w.2.2.2.1 x.1.tag x.2 x.1.value)
    (0, 0, 0, 0, lossFindings (unpackLoss 0 0 0 0))

theorem fits_run (rs : List (Lapse × UInt64)) : Fits (lossRun rs) := by
  induction rs using Issued.concat_induction with
  | nil =>
    show Fits (unpackLoss 0 0 0 0)
    unfold Fits
    decide
  | concat rs x ih =>
    rw [lossRun_snoc]
    exact fits_step ih _ _ _

theorem loss_words (rs : List (Lapse × UInt64)) :
    lossWords rs = ((lossRun rs).start, (lossRun rs).last, packFlags (lossRun rs),
      packPhase (lossRun rs), lossFindings (lossRun rs)) := by
  induction rs using Issued.concat_induction with
  | nil => decide
  | concat rs x ih =>
    have e : lossWords (rs ++ [x]) =
        loss (lossWords rs).1 (lossWords rs).2.1 (lossWords rs).2.2.1 (lossWords rs).2.2.2.1
          x.1.tag x.2 x.1.value := by
      simp [lossWords, List.foldl_append]
    rw [e, ih, lossRun_snoc]
    exact loss_step_words (fits_run rs) x.1 x.2

/-- The findings that the words give after any record: the codes of the response,
the restoration within 48 hours, and the restriction. -/
theorem loss_words_findings (rs : List (Lapse × UInt64)) (o : Outcome) :
    ((lossWords rs).2.2.2.2.1 = o.code ↔ Response rs o) ∧
      ((lossWords rs).2.2.2.2.2.1 = o.code ↔ Restoration rs o) ∧
      ((lossWords rs).2.2.2.2.2.2 = o.code ↔ Restriction rs o) := by
  rw [loss_words]
  exact loss_findings rs o

/-! ## The demonstration record -/

def Drill.tag : Drill UInt64 → UInt64
  | .alarm => 1 | .arrive _ => 2 | .apply _ => 3 | .clock => 4

def Drill.value : Drill UInt64 → UInt64
  | .arrive v => v.getD 0 | .apply v => v.getD 0 | _ => 0

/-- An event that the words carry: an identified vehicle has a key other than 0. -/
def Drill.Valid (x : Drill UInt64) : Prop := x ≠ .arrive (some 0) ∧ x ≠ .apply (some 0)

/-- The view of the listed vehicle `k` after the events of a record, from the state words 0. -/
def watchRun (k : UInt64) (rs : List (Drill UInt64 × UInt64)) : Watch :=
  rs.foldl (fun s x => drillStep k s x.1.tag x.1.value x.2) (unpackWatch 0 0 0)

theorem watchRun_snoc (k : UInt64) (rs : List (Drill UInt64 × UInt64)) (x : Drill UInt64 × UInt64) :
    watchRun k (rs ++ [x]) = drillStep k (watchRun k rs) x.1.tag x.1.value x.2 := by
  simp [watchRun, List.foldl_append]

/-- The view that a record with no alarm gives. -/
def idleWatch (rs : List (Drill UInt64 × UInt64)) (k : UInt64) : Watch :=
  ⟨0, lastTime rs, false, decide (Stray rs [k]), false, false, false, false, false, false, false,
    false⟩

/-- The view that the demonstration in progress gives. -/
def segWatch (rs prev : List (Drill UInt64 × UInt64)) (a : UInt64)
    (seg : List (Drill UInt64 × UInt64)) (k : UInt64) : Watch :=
  ⟨a, lastTime rs, true, decide (¬Ordered (prev ++ (.alarm, a) :: seg) ∨ Unmatched seg k),
    decide (Unidentified seg a 180), decide (Unidentified seg a 240),
    decide (.arrive (some k) ∈ kinds seg),
    decide (Applies seg k fun _ => True), decide (Within seg a k 180), decide (Within seg a k 240),
    decide (Covers seg a 180), decide (Covers seg a 240)⟩

def WatchInv (k : UInt64) (rs : List (Drill UInt64 × UInt64)) (w : Watch) : Prop :=
  (.alarm ∉ kinds rs → w = idleWatch rs k) ∧
    ∀ prev a seg, Current rs prev a seg → w = segWatch rs prev a seg k

section Demo

variable {ν : Type}

theorem nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ l' b, l = l' ++ [b] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', b, h⟩
  · exact .inl h
  · exact .inr ⟨l', b, by simp [h]⟩

theorem mem_kinds_cons {a : ν} {x : ν × UInt64} {l : List (ν × UInt64)} :
    a ∈ kinds (x :: l) ↔ a = x.1 ∨ a ∈ kinds l := by
  simp only [kinds, List.map_cons, List.mem_cons]

theorem mem_kinds_append {a : ν} {l l' : List (ν × UInt64)} :
    a ∈ kinds (l ++ l') ↔ a ∈ kinds l ∨ a ∈ kinds l' := by
  simp only [kinds, List.map_append, List.mem_append]

theorem current_alarm {rs prev seg : List (Drill ν × UInt64)} {a : UInt64}
    (h : Current rs prev a seg) : Drill.alarm ∈ kinds rs := by
  obtain ⟨u, rfl, -, -⟩ := h
  simp [mem_kinds_append, mem_kinds_cons]

theorem current_snoc_alarm {rs prev seg : List (Drill ν × UInt64)} {a t : UInt64} :
    Current (rs ++ [(.alarm, t)]) prev a seg ↔ prev = rs.getLast?.toList ∧ a = t ∧ seg = [] := by
  constructor
  · rintro ⟨u, eq, na, rfl⟩
    rcases nil_or_snoc seg with rfl | ⟨seg', z, rfl⟩
    · obtain ⟨rfl, e⟩ := List.append_singleton_inj.mp eq
      simp only [Prod.mk.injEq, true_and] at e
      exact ⟨rfl, e.symm, rfl⟩
    · have eq' : rs ++ [(Drill.alarm, t)] = (u ++ (Drill.alarm, a) :: seg') ++ [z] := by
        simpa using eq
      obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp eq'
      exact absurd (by simp [mem_kinds_append, mem_kinds_cons]) na
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rs, rfl, by simp [kinds], rfl⟩

theorem current_snoc_other {rs prev seg : List (Drill ν × UInt64)} {a : UInt64}
    {x : Drill ν × UInt64} (hx : x.1 ≠ .alarm) :
    Current (rs ++ [x]) prev a seg ↔ ∃ s, seg = s ++ [x] ∧ Current rs prev a s := by
  constructor
  · rintro ⟨u, eq, na, rfl⟩
    rcases nil_or_snoc seg with rfl | ⟨seg', z, rfl⟩
    · obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp eq
      exact absurd rfl hx
    · have eq' : rs ++ [x] = (u ++ (Drill.alarm, a) :: seg') ++ [z] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      exact ⟨seg', rfl, u, rfl, fun m => na (mem_kinds_snoc.mpr (.inl m)), rfl⟩
  · rintro ⟨s, rfl, u, rfl, na, rfl⟩
    refine ⟨u, by simp, ?_, rfl⟩
    rw [mem_kinds_snoc]
    rintro (m | e)
    · exact na m
    · exact hx e.symm

theorem current_exists {rs : List (Drill ν × UInt64)} (h : Drill.alarm ∈ kinds rs) :
    ∃ prev a seg, Current rs prev a seg := by
  induction rs using Issued.concat_induction with
  | nil => simp [kinds] at h
  | concat rs x ih =>
    obtain ⟨d, t⟩ := x
    by_cases e : d = .alarm
    · subst e
      exact ⟨_, _, _, current_snoc_alarm.mpr ⟨rfl, rfl, rfl⟩⟩
    · have m : Drill.alarm ∈ kinds rs := by
        rcases mem_kinds_snoc.mp h with m | m
        · exact m
        · exact absurd m.symm e
      obtain ⟨prev, a, seg, c⟩ := ih m
      exact ⟨prev, a, seg ++ [(d, t)], (current_snoc_other e).mpr ⟨seg, rfl, c⟩⟩

theorem current_unique {rs prev prev' seg seg' : List (Drill ν × UInt64)} {a a' : UInt64}
    (h : Current rs prev a seg) (h' : Current rs prev' a' seg') :
    prev = prev' ∧ a = a' ∧ seg = seg' := by
  induction rs using Issued.concat_induction generalizing seg seg' with
  | nil =>
    have := current_alarm h
    simp [kinds] at this
  | concat rs x ih =>
    obtain ⟨d, t⟩ := x
    by_cases e : d = .alarm
    · subst e
      obtain ⟨r1, r2, r3⟩ := current_snoc_alarm.mp h
      obtain ⟨r1', r2', r3'⟩ := current_snoc_alarm.mp h'
      exact ⟨r1.trans r1'.symm, r2.trans r2'.symm, r3.trans r3'.symm⟩
    · obtain ⟨s, rfl, c⟩ := (current_snoc_other e).mp h
      obtain ⟨s', rfl, c'⟩ := (current_snoc_other e).mp h'
      obtain ⟨r1, r2, rfl⟩ := ih c c'
      exact ⟨r1, r2, rfl⟩

theorem first_unique {a : ν} {u : List (ν × UInt64)} :
    ∀ {u' w w' : List (ν × UInt64)} {y y' : ν × UInt64}, u ++ y :: w = u' ++ y' :: w' →
      y.1 = a → y'.1 = a → a ∉ kinds u → a ∉ kinds u' → u = u' ∧ y = y' ∧ w = w' := by
  induction u with
  | nil =>
    intro u' w w' y y' eq ya ya' _ nu'
    rcases u' with _ | ⟨z, u'⟩
    · simp only [List.nil_append, List.cons.injEq] at eq
      exact ⟨rfl, eq.1, eq.2⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      exact absurd (mem_kinds_cons.mpr (.inl (by rw [← eq.1, ya]))) nu'
  | cons z u ih =>
    intro u' w w' y y' eq ya ya' nu nu'
    rcases u' with _ | ⟨z', u'⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      exact absurd (mem_kinds_cons.mpr (.inl (by rw [eq.1, ya']))) nu
    · simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, e⟩ := eq
      obtain ⟨r1, r2, r3⟩ := ih e ya ya' (fun m => nu (mem_kinds_cons.mpr (.inr m)))
        (fun m => nu' (mem_kinds_cons.mpr (.inr m)))
      exact ⟨by rw [r1], r2, r3⟩

theorem someSplit_nil {α : Type} {P : List α → α → List α → Prop} : ¬SomeSplit [] P := by
  rintro ⟨u, x, w, eq, -⟩
  simp at eq

/-- A first occurrence in a list: some split puts `a` at its first position. -/
theorem first_iff {a : ν} {l : List (ν × UInt64)} :
    (SomeSplit l fun u y _ => y.1 = a ∧ a ∉ kinds u) ↔ a ∈ kinds l := by
  constructor
  · rintro ⟨u, y, w, rfl, ya, -⟩
    exact mem_kinds_append.mpr (.inr (mem_kinds_cons.mpr (.inl ya.symm)))
  · intro m
    obtain ⟨u, t, w, rfl, n⟩ := exists_first m
    exact ⟨u, (a, t), w, rfl, rfl, n⟩

theorem unidentified_snoc {seg : List (Drill ν × UInt64)} {x : Drill ν × UInt64} {a : UInt64}
    {d : Nat} :
    Unidentified (seg ++ [x]) a d ↔ Unidentified seg a d ∨
      ((x.1 = .arrive none ∨ x.1 = .apply none) ∧ x.2.toNat ≤ a.toNat + d) := by
  simp only [Unidentified, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨y, m | rfl, h⟩
    · exact .inl ⟨y, m, h⟩
    · exact .inr h
  · rintro (⟨y, m, h⟩ | h)
    · exact ⟨y, .inl m, h⟩
    · exact ⟨x, .inr rfl, h⟩

theorem covers_snoc {seg : List (Drill ν × UInt64)} {x : Drill ν × UInt64} {a : UInt64} {d : Nat} :
    Covers (seg ++ [x]) a d ↔ Covers seg a d ∨ a.toNat + d < x.2.toNat := by
  simp only [Covers, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨y, m | rfl, h⟩
    · exact .inl ⟨y, m, h⟩
    · exact .inr h
  · rintro (⟨y, m, h⟩ | h)
    · exact ⟨y, .inl m, h⟩
    · exact ⟨x, .inr rfl, h⟩

theorem unmatched_snoc {seg : List (Drill ν × UInt64)} {x : Drill ν × UInt64} {k : ν} :
    Unmatched (seg ++ [x]) k ↔
      Unmatched seg k ∨ (x.1 = .apply (some k) ∧ .arrive (some k) ∉ kinds seg) := by
  unfold Unmatched
  rw [someSplit_snoc]

theorem applies_true {seg : List (Drill ν × UInt64)} {k : ν} :
    Applies seg k (fun _ => True) ↔ SomeSplit seg fun u y w => y.1 = .arrive (some k) ∧
      .arrive (some k) ∉ kinds u ∧ .apply (some k) ∈ kinds w := by
  unfold Applies
  constructor
  · rintro ⟨u, y, w, eq, ya, nu, h⟩
    refine ⟨u, y, w, eq, ya, nu, ?_⟩
    obtain ⟨u', z, w', rfl, za, -, -⟩ := h
    exact mem_kinds_append.mpr (.inr (mem_kinds_cons.mpr (.inl za.symm)))
  · rintro ⟨u, y, w, eq, ya, nu, m⟩
    obtain ⟨u', t, w', rfl, n⟩ := exists_first m
    exact ⟨u, y, _, eq, ya, nu, u', (.apply (some k), t), w', rfl, rfl, n, trivial⟩

theorem applies_true_of {seg : List (Drill ν × UInt64)} {k : ν} {P : UInt64 → Prop}
    (h : Applies seg k P) : Applies seg k (fun _ => True) := by
  obtain ⟨u, y, w, eq, ya, nu, u', z, w', eq', za, nz, -⟩ := h
  exact ⟨u, y, w, eq, ya, nu, u', z, w', eq', za, nz, trivial⟩

theorem applies_snoc {seg : List (Drill ν × UInt64)} {x : Drill ν × UInt64} {k : ν}
    {P : UInt64 → Prop} :
    Applies (seg ++ [x]) k P ↔ Applies seg k P ∨
      (x.1 = .apply (some k) ∧ .arrive (some k) ∈ kinds seg ∧
        ¬Applies seg k (fun _ => True) ∧ P x.2) := by
  constructor
  · rintro ⟨u, y, w, eq, ya, nu, h⟩
    rcases nil_or_snoc w with rfl | ⟨w', z, rfl⟩
    · obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp eq
      exact absurd h someSplit_nil
    · have eq' : seg ++ [x] = (u ++ y :: w') ++ [z] := by simpa using eq
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq'
      rcases someSplit_snoc.mp h with h | ⟨za, nz, pz⟩
      · exact .inl ⟨u, y, w', rfl, ya, nu, h⟩
      · refine .inr ⟨za, mem_kinds_append.mpr (.inr (mem_kinds_cons.mpr (.inl ya.symm))), ?_, pz⟩
        intro ap
        obtain ⟨u2, y2, w2, eq2, ya2, nu2, m2⟩ := applies_true.mp ap
        obtain ⟨-, -, e⟩ := first_unique eq2 ya ya2 nu nu2
        exact nz (e ▸ m2)
  · rintro (⟨u, y, w, rfl, ya, nu, h⟩ | ⟨xa, m, na, px⟩)
    · exact ⟨u, y, w ++ [x], by simp, ya, nu, someSplit_snoc.mpr (.inl h)⟩
    · obtain ⟨u, t, w, rfl, n⟩ := exists_first m
      refine ⟨u, (.arrive (some k), t), w ++ [x], by simp, rfl, n,
        someSplit_snoc.mpr (.inr ⟨xa, ?_, px⟩)⟩
      intro aw
      exact na (applies_true.mpr ⟨u, _, w, rfl, rfl, n, aw⟩)

theorem lastTime_split (l s : List (ν × UInt64)) (y : ν × UInt64) :
    lastTime (l ++ y :: s) = lastTime (y :: s) := by
  rcases nil_or_snoc s with rfl | ⟨s', z, rfl⟩
  · simp [lastTime]
  · rw [show l ++ y :: (s' ++ [z]) = (l ++ y :: s') ++ [z] by simp,
      show y :: (s' ++ [z]) = (y :: s') ++ [z] by simp, lastTime_snoc, lastTime_snoc]

end Demo

theorem drill_alarm (k : UInt64) (s : Watch) (t : UInt64) :
    drillStep k s Drill.alarm.tag Drill.alarm.value t =
      ⟨t, t, true, t < s.last, false, false, false, false, false, false, false, false⟩ := by
  simp [drillStep, Drill.tag]

theorem watchInv_last {k : UInt64} {rs : List (Drill UInt64 × UInt64)} {w : Watch}
    (h : WatchInv k rs w) : w.last = lastTime rs := by
  by_cases m : Drill.alarm ∈ kinds rs
  · obtain ⟨prev, a, seg, c⟩ := current_exists m
    rw [h.2 prev a seg c]
    rfl
  · rw [h.1 m]
    rfl

theorem ordered_prev (rs : List (Drill UInt64 × UInt64)) (t : UInt64) :
    Ordered (rs.getLast?.toList ++ [(Drill.alarm, t)]) ↔ ¬t < lastTime rs := by
  rcases nil_or_snoc rs with rfl | ⟨rs', z, rfl⟩
  · simp [Ordered, lastTime]
  · simp [Ordered, lastTime, UInt64.lt_iff_toNat_lt]

theorem watch_alarm {k : UInt64} {rs : List (Drill UInt64 × UInt64)} {w : Watch}
    (h : WatchInv k rs w) (t : UInt64) :
    WatchInv k (rs ++ [(.alarm, t)]) (drillStep k w Drill.alarm.tag Drill.alarm.value t) := by
  refine ⟨fun n => absurd (mem_kinds_snoc.mpr (.inr rfl)) n, ?_⟩
  intro prev a seg c
  obtain ⟨rfl, rfl, rfl⟩ := current_snoc_alarm.mp c
  rw [drill_alarm, watchInv_last h]
  have o := ordered_prev rs a
  simp only [segWatch, lastTime_snoc] at o ⊢
  simp [o, Unmatched, Unidentified, Applies, Within, Covers, kinds, someSplit_nil]

theorem stray_snoc {rs : List (Drill UInt64 × UInt64)} {x : Drill UInt64 × UInt64} {k : UInt64} :
    Stray (rs ++ [x]) [k] ↔ Stray rs [k] ∨ (x.1 = .arrive none ∨ x.1 = .apply none ∨
      x.1 = .arrive (some k) ∨ x.1 = .apply (some k)) := by
  simp only [Stray, List.mem_append, List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨y, m | rfl, h⟩
    · exact .inl ⟨y, m, h⟩
    · exact .inr h
  · rintro (⟨y, m, h⟩ | h)
    · exact ⟨y, .inl m, h⟩
    · exact ⟨x, .inr rfl, h⟩

/-- The test of `drillStep` before an alarm names the listed vehicle or an unidentified one. -/
theorem stray_word {d : Drill UInt64} (valid : d.Valid) {k : UInt64} :
    ((d.tag == 2 || d.tag == 3) && (d.value == k || d.value == 0)) =
      decide (d = .arrive none ∨ d = .apply none ∨ d = .arrive (some k) ∨
        d = .apply (some k)) := by
  obtain ⟨v1, v2⟩ := valid
  cases d with
  | alarm => simp [Drill.tag]
  | clock => simp [Drill.tag]
  | arrive v =>
    rcases v with _ | j
    · simp [Drill.tag, Drill.value]
    · have : j ≠ 0 := fun e => v1 (by rw [e])
      by_cases e : j = k
      · simp [Drill.tag, Drill.value, e]
      · simp [Drill.tag, Drill.value, e, this]
  | apply v =>
    rcases v with _ | j
    · simp [Drill.tag, Drill.value]
    · have : j ≠ 0 := fun e => v2 (by rw [e])
      by_cases e : j = k
      · simp [Drill.tag, Drill.value, e]
      · simp [Drill.tag, Drill.value, e, this]

theorem watch_idle {k : UInt64} {rs : List (Drill UInt64 × UInt64)}
    {x : Drill UInt64 × UInt64} (hx : x.1 ≠ .alarm)
    (valid : x.1.Valid) :
    drillStep k (idleWatch rs k) x.1.tag x.1.value x.2 = idleWatch (rs ++ [x]) k := by
  have t1 : x.1.tag ≠ 1 := by
    obtain ⟨d, t⟩ := x
    cases d <;> simp_all [Drill.tag]
  have sw := stray_word (k := k) valid
  simp only [drillStep, idleWatch, lastTime_snoc, beq_iff_eq, t1, ↓reduceIte, Bool.not_false,
    stray_snoc]
  rw [sw]
  simp

theorem watch_step_idle {k : UInt64} {rs : List (Drill UInt64 × UInt64)} {w : Watch}
    (h : WatchInv k rs w) (n : Drill.alarm ∉ kinds rs) {x : Drill UInt64 × UInt64}
    (hx : x.1 ≠ .alarm) (valid : x.1.Valid) :
    WatchInv k (rs ++ [x]) (drillStep k w x.1.tag x.1.value x.2) := by
  rw [h.1 n]
  have n' : Drill.alarm ∉ kinds (rs ++ [x]) := by
    rw [mem_kinds_snoc]
    rintro (m | e)
    · exact n m
    · exact hx e.symm
  refine ⟨fun _ => watch_idle hx valid, fun prev a seg c => ?_⟩
  exact absurd (current_alarm c) n'

theorem watch_ext {a b : Watch} (h1 : a.alarm = b.alarm) (h2 : a.last = b.last)
    (h3 : a.alarmed = b.alarmed) (h4 : a.conflict = b.conflict)
    (h5 : a.unidentified3 = b.unidentified3) (h5' : a.unidentified4 = b.unidentified4)
    (h6 : a.arrived = b.arrived)
    (h7 : a.applied = b.applied) (h8 : a.within3 = b.within3) (h9 : a.within4 = b.within4)
    (h10 : a.covers3 = b.covers3) (h11 : a.covers4 = b.covers4) : a = b := by
  cases a
  cases b
  simp_all

theorem not_ordered_snoc {α : Type} {P : List (α × UInt64)} (ne : P ≠ []) (x : α × UInt64) :
    ¬Ordered (P ++ [x]) ↔ ¬Ordered P ∨ x.2 < lastTime P := by
  by_cases o : Ordered P
  · rw [ordered_snoc_iff o]
    simp [ne, o, UInt64.lt_iff_toNat_lt]
  · exact ⟨fun _ => .inl o, fun _ h => o (ordered_prefix h)⟩

theorem within_snoc {seg : List (Drill UInt64 × UInt64)} {x : Drill UInt64 × UInt64}
    {a k : UInt64} {d : Nat} :
    Within (seg ++ [x]) a k d ↔ Within seg a k d ∨
      (x.1 = .apply (some k) ∧ .arrive (some k) ∈ kinds seg ∧
        ¬Applies seg k (fun _ => True) ∧ x.2.toNat ≤ a.toNat + d) :=
  applies_snoc

theorem past_eq (a t d : UInt64) : past a t d = decide (a.toNat + d.toNat < t.toNat) := by
  rw [Bool.eq_iff_iff, past_iff, decide_eq_true_eq]

theorem soon_eq (a t d : UInt64) : soon a t d = decide (t.toNat ≤ a.toNat + d.toNat) := by
  rw [Bool.eq_iff_iff, soon_iff, decide_eq_true_eq]

theorem watch_seg {k : UInt64} (nk : k ≠ 0) {rs prev s : List (Drill UInt64 × UInt64)}
    {a : UInt64} (c : Current rs prev a s) {x : Drill UInt64 × UInt64} (hx : x.1 ≠ .alarm)
    (valid : x.1.Valid) :
    drillStep k (segWatch rs prev a s k) x.1.tag x.1.value x.2 =
      segWatch (rs ++ [x]) prev a (s ++ [x]) k := by
  obtain ⟨u, rfl, na, rfl⟩ := c
  have ne : u.getLast?.toList ++ (Drill.alarm, a) :: s ≠ [] := by simp
  have lt : lastTime (u.getLast?.toList ++ (Drill.alarm, a) :: s) =
      lastTime (u ++ (Drill.alarm, a) :: s) := by
    rw [lastTime_split, lastTime_split]
  have no := not_ordered_snoc ne x
  rw [lt] at no
  have e1 : u.getLast?.toList ++ (Drill.alarm, a) :: (s ++ [x]) =
      (u.getLast?.toList ++ (Drill.alarm, a) :: s) ++ [x] := by simp
  rw [← e1] at no
  generalize u.getLast?.toList = pv at no
  have conf : (¬Ordered (pv ++ (Drill.alarm, a) :: (s ++ [x])) ∨ Unmatched (s ++ [x]) k) ↔
      ((¬Ordered (pv ++ (Drill.alarm, a) :: s) ∨ Unmatched s k) ∨
        x.2 < lastTime (u ++ (Drill.alarm, a) :: s)) ∨
        (x.1 = .apply (some k) ∧ .arrive (some k) ∉ kinds s) := by
    rw [no, unmatched_snoc]
    constructor
    · rintro ((o | l) | (m | m'))
      · exact .inl (.inl (.inl o))
      · exact .inl (.inr l)
      · exact .inl (.inl (.inr m))
      · exact .inr m'
    · rintro (((o | m) | l) | m')
      · exact .inl (.inl o)
      · exact .inr (.inl m)
      · exact .inl (.inr l)
      · exact .inr (.inr m')
  have ht : lastTime (u ++ (Drill.alarm, a) :: (s ++ [x])) = x.2 := by
    rw [show u ++ (Drill.alarm, a) :: (s ++ [x]) = (u ++ (Drill.alarm, a) :: s) ++ [x] by simp,
      lastTime_snoc]
  obtain ⟨d, t⟩ := x
  obtain ⟨v1, v2⟩ := valid
  simp only at hx conf v1 v2 ht ⊢
  cases d with
  | alarm => exact absurd rfl hx
  | clock =>
    apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
      unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc, covers_snoc, past_eq, ht]
  | arrive v =>
    rcases v with _ | j
    · apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
        unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc, covers_snoc, past_eq,
        soon_eq, ht]
    · have j0 : j ≠ 0 := fun e => v1 (by rw [e])
      by_cases jk : j = k
      · subst jk
        apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
          unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc, covers_snoc, past_eq,
          ht, j0]
      · apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
          unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc, covers_snoc, past_eq,
          ht, j0, jk, Ne.symm jk]
  | apply v =>
    rcases v with _ | j
    · apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
        unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc, covers_snoc, past_eq,
        soon_eq, ht]
    · have j0 : j ≠ 0 := fun e => v2 (by rw [e])
      by_cases jk : j = k
      · subst jk
        by_cases ar : Drill.arrive (some j) ∈ kinds s
        · by_cases ap : Applies s j (fun _ => True)
          · apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
               unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc,
              covers_snoc, past_eq, ht, j0, ar, ap]
          · have w3 : ¬Within s a j 180 := fun h => ap (applies_true_of h)
            have w4 : ¬Within s a j 240 := fun h => ap (applies_true_of h)
            apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
               unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc,
              covers_snoc, past_eq, soon_eq, ht, j0, ar, ap, w3, w4]
        · apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
             unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc,
            covers_snoc, past_eq, ht, j0, ar]
      · apply watch_ext <;> simp [drillStep, segWatch, Drill.tag, Drill.value, conf,
          unidentified_snoc, mem_kinds_snoc, within_snoc, applies_snoc, covers_snoc, past_eq,
          ht, j0, jk]

theorem watch_step {k : UInt64} (nk : k ≠ 0) {rs : List (Drill UInt64 × UInt64)} {w : Watch}
    (h : WatchInv k rs w) (x : Drill UInt64 × UInt64) (valid : x.1.Valid) :
    WatchInv k (rs ++ [x]) (drillStep k w x.1.tag x.1.value x.2) := by
  obtain ⟨d, t⟩ := x
  by_cases e : d = .alarm
  · subst e
    exact watch_alarm h t
  · by_cases m : Drill.alarm ∈ kinds rs
    · obtain ⟨prev, a, seg, c⟩ := current_exists m
      rw [h.2 prev a seg c]
      refine ⟨fun n => absurd (mem_kinds_snoc.mpr (.inl m)) n, fun prev' a' seg' c' => ?_⟩
      obtain ⟨s', rfl, c''⟩ := (current_snoc_other e).mp c'
      obtain ⟨rfl, rfl, rfl⟩ := current_unique c c''
      exact watch_seg nk c e valid
    · exact watch_step_idle h m e valid

/-- The view of every listed vehicle after any record of valid events. -/
theorem watch_run {k : UInt64} (nk : k ≠ 0) (rs : List (Drill UInt64 × UInt64))
    (valid : ∀ x ∈ rs, x.1.Valid) : WatchInv k rs (watchRun k rs) := by
  induction rs using Issued.concat_induction with
  | nil =>
    refine ⟨fun _ => ?_, fun prev a seg c => absurd (current_alarm c) (by simp [kinds])⟩
    simp [watchRun, unpackWatch, idleWatch, lastTime, Stray]
  | concat rs x ih =>
    rw [watchRun_snoc]
    exact watch_step nk (ih fun y m => valid y (by simp [m])) x (valid x (by simp))

/-- The tally of the views of the listed vehicles, from the tally words 0. -/
def tallyRun (ws : List Watch) : Tally := ws.foldl tallyStep (unpackTally 0 0 0)

theorem tally_fold (acc : Tally) (some : acc.some = true) (ws : List Watch)
    (sh : ∀ w ∈ ws, w.alarm = acc.alarm ∧ w.last = acc.last ∧ w.alarmed = acc.alarmed ∧
      w.unidentified3 = acc.unidentified3 ∧ w.unidentified4 = acc.unidentified4 ∧
      w.covers3 = acc.covers3 ∧ w.covers4 = acc.covers4) :
    ws.foldl tallyStep acc = { acc with
      conflict := acc.conflict || ws.any (·.conflict)
      anyWithin3 := acc.anyWithin3 || ws.any (·.within3)
      allWithin4 := acc.allWithin4 && ws.all (·.within4) } := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons]
    obtain ⟨a1, a2, a3, a4, a4', a5, a6⟩ := sh w (by simp)
    have step : tallyStep acc w = { acc with
        conflict := acc.conflict || w.conflict
        anyWithin3 := acc.anyWithin3 || w.within3
        allWithin4 := acc.allWithin4 && w.within4 } := by
      simp [tallyStep, some, a1, a2, a3, a4, a4', a5, a6]
    rw [step, ih]
    · simp [Bool.or_assoc, Bool.and_assoc]
    · exact some
    · exact fun v m => sh v (by simp [m])

/-- The tally of views that agree on the record's shared fields. -/
theorem tally_views (w0 : Watch) (ws : List Watch)
    (sh : ∀ w ∈ ws, w.alarm = w0.alarm ∧ w.last = w0.last ∧ w.alarmed = w0.alarmed ∧
      w.unidentified3 = w0.unidentified3 ∧ w.unidentified4 = w0.unidentified4 ∧
      w.covers3 = w0.covers3 ∧ w.covers4 = w0.covers4) :
    tallyRun (w0 :: ws) = ⟨w0.alarm, w0.last, true, w0.alarmed, (w0 :: ws).any (·.conflict),
      w0.unidentified3, w0.unidentified4, w0.covers3, w0.covers4, (w0 :: ws).any (·.within3),
      (w0 :: ws).all (·.within4)⟩ := by
  have first : tallyStep (unpackTally 0 0 0) w0 = ⟨w0.alarm, w0.last, true, w0.alarmed,
      w0.conflict, w0.unidentified3, w0.unidentified4, w0.covers3, w0.covers4, w0.within3,
      w0.within4⟩ := by
    simp [tallyStep, unpackTally]
  simp only [tallyRun, List.foldl_cons, first]
  rw [tally_fold _ rfl ws sh]
  simp

theorem stray_any {rs : List (Drill UInt64 × UInt64)} {roster : List UInt64} (ne : roster ≠ []) :
    Stray rs roster ↔ ∃ k ∈ roster, Stray rs [k] := by
  obtain ⟨k0, m0⟩ := List.exists_mem_of_ne_nil roster ne
  constructor
  · rintro ⟨x, m, h | h | ⟨k, mk, h⟩⟩
    · exact ⟨k0, m0, x, m, .inl h⟩
    · exact ⟨k0, m0, x, m, .inr (.inl h)⟩
    · exact ⟨k, mk, x, m, .inr (.inr ⟨k, by simp, h⟩)⟩
  · rintro ⟨k, mk, x, m, h | h | ⟨k', mk', h⟩⟩
    · exact ⟨x, m, .inl h⟩
    · exact ⟨x, m, .inr (.inl h)⟩
    · rw [List.mem_singleton] at mk'
      subst mk'
      exact ⟨x, m, .inr (.inr ⟨k', mk, h⟩)⟩

/-- The verdict that the views of the listed vehicles give. -/
def demoVerdict (rs : List (Drill UInt64 × UInt64)) (roster : List UInt64) (complete : Bool) :
    UInt64 :=
  verdictOf (tallyRun (roster.map fun k => watchRun k rs)) complete

theorem verdict_idle {rs : List (Drill UInt64 × UInt64)} (valid : ∀ x ∈ rs, x.1.Valid)
    {k0 : UInt64} {ks : List UInt64} (keys : ∀ k ∈ k0 :: ks, k ≠ 0) (complete : Bool)
    (n : Drill.alarm ∉ kinds rs) (o : Outcome) :
    demoVerdict rs (k0 :: ks) complete = o.code ↔ Demo rs (k0 :: ks) complete o := by
  have views : (k0 :: ks).map (fun k => watchRun k rs) = (k0 :: ks).map (idleWatch rs) :=
    List.map_congr_left fun k m => (watch_run (keys k m) rs valid).1 n
  have nc : ∀ prev a seg, ¬Current rs prev a seg := fun _ _ _ c => n (current_alarm c)
  have conflict : Conflict rs (k0 :: ks) ↔ ∃ k ∈ k0 :: ks, Stray rs [k] := by
    rw [← stray_any (by simp)]
    simp [Conflict, n, nc]
  have nf : ¬Fails rs (k0 :: ks) complete := fun ⟨_, _, _, c, _⟩ => nc _ _ _ c
  have nm : ¬Meets rs (k0 :: ks) complete := fun ⟨_, _, _, c, _⟩ => nc _ _ _ c
  have ne : ¬Elapsed rs := fun ⟨_, _, _, c, _⟩ => nc _ _ _ c
  have run := tally_views (idleWatch rs k0) (ks.map (idleWatch rs)) (by simp [idleWatch])
  simp only [demoVerdict, views, List.map_cons] at run ⊢
  rw [run]
  by_cases c : ∃ k ∈ k0 :: ks, Stray rs [k]
  · have c' : (Stray rs [k0] ∨ ∃ k ∈ ks, Stray rs [k]) := by simpa using c
    cases o <;> simp [verdictOf, idleWatch, Demo, conflict, c', Outcome.code]
  · have c1 : ¬Stray rs [k0] := fun h => c ⟨k0, by simp, h⟩
    have c2 : ¬∃ x, x ∈ ks ∧ Stray rs [x] := fun ⟨x, m, h⟩ => c ⟨x, by simp [m], h⟩
    cases o <;> simp [verdictOf, idleWatch, Demo, conflict, c1, c2, nf, nm, ne, Outcome.code]

theorem verdict_alarm {rs : List (Drill UInt64 × UInt64)} (valid : ∀ x ∈ rs, x.1.Valid)
    {k0 : UInt64} {ks : List UInt64} (keys : ∀ k ∈ k0 :: ks, k ≠ 0) (complete : Bool)
    (m : Drill.alarm ∈ kinds rs) (o : Outcome) :
    demoVerdict rs (k0 :: ks) complete = o.code ↔ Demo rs (k0 :: ks) complete o := by
  obtain ⟨prev, a, seg, c⟩ := current_exists m
  have views : (k0 :: ks).map (fun k => watchRun k rs) =
      (k0 :: ks).map (segWatch rs prev a seg) :=
    List.map_congr_left fun k mk => (watch_run (keys k mk) rs valid).2 prev a seg c
  have uniq : ∀ {P : List (Drill UInt64 × UInt64) → UInt64 → List (Drill UInt64 × UInt64) → Prop},
      (∃ prev' a' seg', Current rs prev' a' seg' ∧ P prev' a' seg') ↔ P prev a seg := by
    intro P
    constructor
    · rintro ⟨prev', a', seg', c', h⟩
      obtain ⟨rfl, rfl, rfl⟩ := current_unique c c'
      exact h
    · exact fun h => ⟨prev, a, seg, c, h⟩
  have conflict : Conflict rs (k0 :: ks) ↔
      ¬Ordered (prev ++ (.alarm, a) :: seg) ∨ ∃ k ∈ k0 :: ks, Unmatched seg k := by
    unfold Conflict
    rw [uniq]
    simp [m]
  have fails : Fails rs (k0 :: ks) complete ↔
      (Covers seg a 240 ∧ ¬Unidentified seg a 240 ∧ ¬∀ k ∈ k0 :: ks, Within seg a k 240) ∨
        (complete = true ∧ Covers seg a 180 ∧ ¬Unidentified seg a 180 ∧
          ¬∃ k ∈ k0 :: ks, Within seg a k 180) := by
    unfold Fails
    rw [uniq]
    constructor
    · rintro (⟨k, mk, nw, cv, nu⟩ | ⟨cp, h⟩)
      · exact .inl ⟨cv, nu, fun all => nw (all k mk)⟩
      · obtain ⟨-, cv, nu⟩ := h k0 (by simp)
        exact .inr ⟨cp, cv, nu, fun ⟨k, mk, w⟩ => (h k mk).1 w⟩
    · rintro (⟨cv, nu, nw⟩ | ⟨cp, cv, nu, nw⟩)
      · refine .inl ?_
        apply Classical.byContradiction
        intro hn
        exact nw fun k mk => Classical.byContradiction fun w => hn ⟨k, mk, w, cv, nu⟩
      · exact .inr ⟨cp, fun k mk => ⟨fun w => nw ⟨k, mk, w⟩, cv, nu⟩⟩
  have meets : Meets rs (k0 :: ks) complete ↔
      complete = true ∧ (∃ k ∈ k0 :: ks, Within seg a k 180) ∧
      ∀ k ∈ k0 :: ks, Within seg a k 240 := by
    unfold Meets
    rw [uniq]
  have elapsed : Elapsed rs ↔ Covers seg a 240 := by
    unfold Elapsed
    rw [uniq]
  have hc : ((k0 :: ks).map (segWatch rs prev a seg)).any (·.conflict) =
      decide (¬Ordered (prev ++ (.alarm, a) :: seg) ∨ ∃ k ∈ k0 :: ks, Unmatched seg k) := by
    rw [List.any_map, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    simp only [Function.comp_apply, segWatch, decide_eq_true_eq]
    constructor
    · rintro ⟨k, mk, o | u⟩
      · exact .inl o
      · exact .inr ⟨k, mk, u⟩
    · rintro (o | ⟨k, mk, u⟩)
      · exact ⟨k0, by simp, .inl o⟩
      · exact ⟨k, mk, .inr u⟩
  have h3 : ((k0 :: ks).map (segWatch rs prev a seg)).any (·.within3) =
      decide (∃ k ∈ k0 :: ks, Within seg a k 180) := by
    rw [List.any_map, Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    simp only [Function.comp_apply, segWatch, decide_eq_true_eq]
  have h4 : ((k0 :: ks).map (segWatch rs prev a seg)).all (·.within4) =
      decide (∀ k ∈ k0 :: ks, Within seg a k 240) := by
    rw [List.all_map, Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
    simp only [Function.comp_apply, segWatch, decide_eq_true_eq]
  have tally : tallyRun ((k0 :: ks).map (segWatch rs prev a seg)) =
      ⟨a, lastTime rs, true, true,
        decide (¬Ordered (prev ++ (.alarm, a) :: seg) ∨ ∃ k ∈ k0 :: ks, Unmatched seg k),
        decide (Unidentified seg a 180), decide (Unidentified seg a 240),
        decide (Covers seg a 180), decide (Covers seg a 240),
        decide (∃ k ∈ k0 :: ks, Within seg a k 180),
        decide (∀ k ∈ k0 :: ks, Within seg a k 240)⟩ := by
    rw [List.map_cons, tally_views _ _ (by simp [segWatch]), ← List.map_cons, hc, h3, h4]
    rfl
  simp only [demoVerdict, views, tally, verdictOf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]
  by_cases C : ¬Ordered (prev ++ (.alarm, a) :: seg) ∨ ∃ k ∈ k0 :: ks, Unmatched seg k
  · cases o <;> simp only [Demo, conflict, eq_true C, ↓reduceIte] <;> simp [Outcome.code]
  have C' := eq_false C
  by_cases F : (Covers seg a 240 ∧ ¬Unidentified seg a 240 ∧
        ¬∀ k ∈ k0 :: ks, Within seg a k 240) ∨
      (complete = true ∧ Covers seg a 180 ∧ ¬Unidentified seg a 180 ∧
        ¬∃ k ∈ k0 :: ks, Within seg a k 180)
  · have nM : ¬(complete = true ∧ (∃ k ∈ k0 :: ks, Within seg a k 180) ∧
        ∀ k ∈ k0 :: ks, Within seg a k 240) := by
      rintro ⟨-, ex, all⟩
      rcases F with ⟨-, -, nw⟩ | ⟨-, -, -, nw⟩
      · exact nw all
      · exact nw ex
    cases o <;> simp only [Demo, conflict, fails, meets, C', eq_true F, eq_false nM, ↓reduceIte] <;>
      simp [Outcome.code]
  have F' := eq_false F
  by_cases M : complete = true ∧ (∃ k ∈ k0 :: ks, Within seg a k 180) ∧
      ∀ k ∈ k0 :: ks, Within seg a k 240
  · cases o <;> simp only [Demo, conflict, fails, meets, C', F', eq_true M, ↓reduceIte] <;>
      simp [Outcome.code]
  have M' := eq_false M
  by_cases E : Covers seg a 240
  · cases o <;> simp only [Demo, conflict, fails, meets, elapsed, C', F', M', ↓reduceIte] <;>
      simp only [eq_true E, ↓reduceIte] <;> simp [Outcome.code]
  · cases o <;> simp only [Demo, conflict, fails, meets, elapsed, C', F', M', ↓reduceIte] <;>
      simp only [eq_false E, ↓reduceIte] <;> simp [Outcome.code]

/-- The outcome of the demonstration in progress that the views of the listed vehicles give, for
any record of valid events and any roster of nonzero keys. -/
theorem demo_verdict (rs : List (Drill UInt64 × UInt64)) (valid : ∀ x ∈ rs, x.1.Valid)
    (roster : List UInt64) (keys : ∀ k ∈ roster, k ≠ 0) (complete : Bool) (o : Outcome) :
    demoVerdict rs roster complete = o.code ↔ Demo rs roster complete o := by
  rcases roster with _ | ⟨k0, ks⟩
  · cases o <;> simp [demoVerdict, tallyRun, verdictOf, unpackTally, Demo, Outcome.code]
  · by_cases m : Drill.alarm ∈ kinds rs
    · exact verdict_alarm valid keys complete m o
    · exact verdict_idle valid keys complete m o

/-! ## The words of the demonstration record -/

theorem flags_round10 : ∀ a b c d e f g h i j : Bool,
    let w := bit a 1 + bit b 2 + bit c 4 + bit d 8 + bit e 16 + bit f 32 + bit g 64 + bit h 128 +
      bit i 256 + bit j 512
    (w &&& 1 != 0) = a ∧ (w &&& 2 != 0) = b ∧ (w &&& 4 != 0) = c ∧ (w &&& 8 != 0) = d ∧
      (w &&& 16 != 0) = e ∧ (w &&& 32 != 0) = f ∧ (w &&& 64 != 0) = g ∧ (w &&& 128 != 0) = h ∧
      (w &&& 256 != 0) = i ∧ (w &&& 512 != 0) = j ∧ w < 1024 := by
  decide +kernel

theorem unpack_packWatch (w : Watch) :
    unpackWatch w.alarm w.last (packWatch w) = w ∧ packWatch w < 1024 := by
  obtain ⟨al, la, a, b, c, d, e, f, g, h, i, j⟩ := w
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := flags_round10 a b c d e f g h i j
  simp only [unpackWatch, packWatch] at *
  exact ⟨by simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10], f11⟩

theorem unpack_packTally (T : Tally) :
    unpackTally T.alarm T.last (packTally T) = T ∧ packTally T < 512 := by
  obtain ⟨al, la, a, b, c, d, e, f, g, h, i⟩ := T
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := flags_round a b c d e f g h i
  simp only [unpackTally, packTally] at *
  exact ⟨by simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9], f10⟩

theorem drill_ok (d : Drill UInt64) : (d.tag == 0 || d.tag > 4 ||
    ((d.tag == 1 || d.tag == 4) && d.value != 0)) = false := by
  cases d <;> simp [Drill.tag, Drill.value]

theorem drill_step_words {k : UInt64} (nk : k ≠ 0) (w : Watch) (x : Drill UInt64 × UInt64) :
    drill k w.alarm w.last (packWatch w) x.1.tag x.1.value x.2 =
      ((drillStep k w x.1.tag x.1.value x.2).alarm, (drillStep k w x.1.tag x.1.value x.2).last,
        packWatch (drillStep k w x.1.tag x.1.value x.2), 1) := by
  obtain ⟨u, lt⟩ := unpack_packWatch w
  have nlt : ¬packWatch w ≥ 1024 := by
    simp only [ge_iff_le, UInt64.not_le]
    exact lt
  have ok := drill_ok x.1
  simp only [Bool.or_eq_false_iff] at ok
  unfold drill
  simp [nk, nlt, ok.1.1, ok.1.2, ok.2, u]

/-- The state words of the listed vehicle `k` after each event of a record, from the words 0. -/
def drillWords (k : UInt64) (rs : List (Drill UInt64 × UInt64)) : UInt64 × UInt64 × UInt64 :=
  rs.foldl (fun w x =>
      let r := drill k w.1 w.2.1 w.2.2 x.1.tag x.1.value x.2
      (r.1, r.2.1, r.2.2.1))
    (0, 0, 0)

theorem drill_words {k : UInt64} (nk : k ≠ 0) (rs : List (Drill UInt64 × UInt64)) :
    drillWords k rs = ((watchRun k rs).alarm, (watchRun k rs).last, packWatch (watchRun k rs)) := by
  induction rs using Issued.concat_induction with
  | nil => simp [drillWords, watchRun, unpackWatch, packWatch, bit]
  | concat rs x ih =>
    have e : drillWords k (rs ++ [x]) =
        let r := drill k (drillWords k rs).1 (drillWords k rs).2.1 (drillWords k rs).2.2 x.1.tag
          x.1.value x.2
        (r.1, r.2.1, r.2.2.1) := by
      simp [drillWords, List.foldl_append]
    rw [e, ih, drill_step_words nk, watchRun_snoc]

/-- The tally words of a roster's views, folded in the roster's order from the words 0. -/
def tallyWords (roster : List UInt64) (rs : List (Drill UInt64 × UInt64)) :
    UInt64 × UInt64 × UInt64 :=
  roster.foldl (fun T k => let w := drillWords k rs; tally T.1 T.2.1 T.2.2 w.1 w.2.1 w.2.2)
    (0, 0, 0)

theorem tally_step_words (T : Tally) (w : Watch) :
    tally T.alarm T.last (packTally T) w.alarm w.last (packWatch w) =
      ((tallyStep T w).alarm, (tallyStep T w).last, packTally (tallyStep T w)) := by
  obtain ⟨ut, lt⟩ := unpack_packTally T
  obtain ⟨uw, lw⟩ := unpack_packWatch w
  have n1 : ¬packTally T ≥ 512 := by
    simp only [ge_iff_le, UInt64.not_le]
    exact lt
  have n2 : ¬packWatch w ≥ 1024 := by
    simp only [ge_iff_le, UInt64.not_le]
    exact lw
  unfold tally
  simp [n1, n2, ut, uw]

theorem tally_words_fold {roster : List UInt64} (keys : ∀ k ∈ roster, k ≠ 0)
    (rs : List (Drill UInt64 × UInt64)) (T : Tally) :
    roster.foldl (fun T k => let w := drillWords k rs; tally T.1 T.2.1 T.2.2 w.1 w.2.1 w.2.2)
        (T.alarm, T.last, packTally T) =
      let n := (roster.map fun k => watchRun k rs).foldl tallyStep T
      (n.alarm, n.last, packTally n) := by
  induction roster generalizing T with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [drill_words (keys k (by simp)), tally_step_words]
    exact ih (fun k' m => keys k' (by simp [m])) _

theorem tally_words {roster : List UInt64} (keys : ∀ k ∈ roster, k ≠ 0)
    (rs : List (Drill UInt64 × UInt64)) :
    tallyWords roster rs = ((tallyRun (roster.map fun k => watchRun k rs)).alarm,
      (tallyRun (roster.map fun k => watchRun k rs)).last,
      packTally (tallyRun (roster.map fun k => watchRun k rs))) := by
  have z := tally_words_fold keys rs (unpackTally 0 0 0)
  have e : ((unpackTally 0 0 0).alarm, (unpackTally 0 0 0).last, packTally (unpackTally 0 0 0)) =
      ((0 : UInt64), (0 : UInt64), (0 : UInt64)) := by decide
  rw [e] at z
  exact z

/-- The verdict word after the views of a roster's listed vehicles: the code of the outcome of
the demonstration in progress. -/
theorem verdict_words (rs : List (Drill UInt64 × UInt64)) (valid : ∀ x ∈ rs, x.1.Valid)
    (roster : List UInt64) (keys : ∀ k ∈ roster, k ≠ 0) (complete : Bool) (o : Outcome) :
    verdict (tallyWords roster rs).1 (tallyWords roster rs).2.1 (tallyWords roster rs).2.2
        (if complete then 1 else 0) = o.code ↔ Demo rs roster complete o := by
  rw [tally_words keys]
  obtain ⟨u, lt⟩ := unpack_packTally (tallyRun (roster.map fun k => watchRun k rs))
  have n1 : ¬packTally (tallyRun (roster.map fun k => watchRun k rs)) ≥ 512 := by
    simp only [ge_iff_le, UInt64.not_le]
    exact lt
  have c : ((if complete then (1 : UInt64) else 0) > 1) = False := by cases complete <;> decide
  have c1 : ((if complete then (1 : UInt64) else 0) == 1) = complete := by cases complete <;> decide
  unfold verdict
  simp only [n1, c, c1, u, decide_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte]
  exact demo_verdict rs valid roster keys complete o

end Demos.ATC.Rescue
