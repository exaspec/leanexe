module

public import Demos.ATC.Model

@[expose] public section

/-! Each row checks a duty in all complete histories consistent with the
input.  The caller supplies those histories and a common order of rows.
An empty collection means inconsistent evidence. -/

namespace Demos.ATC.Findings

inductive Outcome where
  | met | failed | pending
  deriving DecidableEq, Repr

def code : Outcome → UInt64
  | .met => 1
  | .failed => 2
  | .pending => 3

def Uniform (xs : List Outcome) (x : Outcome) : Prop :=
  xs ≠ [] ∧ ∀ y ∈ xs, y = x

def Disagree (xs : List Outcome) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b

/-- 4 means unknown, 5 inconsistent, 0 malformed.  The initial state 5
represents the empty collection before the first history is considered. -/
def combine (prior observation : UInt64) : UInt64 :=
  if prior = 0 || prior > 5 || observation = 0 || observation > 3 then 0
  else if prior = 5 || prior == observation then observation
  else 4

def result (xs : List Outcome) : UInt64 :=
  xs.foldl (fun prior x => combine prior (code x)) 5

theorem code_small (x : Outcome) : 1 ≤ code x ∧ code x ≤ 3 := by
  cases x <;> decide

theorem code_inj {x y : Outcome} : code x = code y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem accumulate (x : Outcome) (v : UInt64) (bounds : 1 ≤ v ∧ v ≤ 5) :
    1 ≤ combine v (code x) ∧ combine v (code x) ≤ 4 ∧
    ∀ y, combine v (code x) = code y ↔ x = y ∧ (v = 5 ∨ v = code y) := by
  have small := code_small x
  have valid : v ≠ 0 ∧ ¬v > 5 ∧ code x ≠ 0 ∧ ¬code x > 3 := by grind
  simp only [combine, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  split
  · grind
  split
  · grind [code_inj]
  · constructor
    · decide
    refine ⟨by decide, fun y => ?_⟩
    have := code_small y
    grind

def Exact (xs : List Outcome) (v : UInt64) : Prop :=
  1 ≤ v ∧ v ≤ 5 ∧ (v = 5 ↔ xs = []) ∧ ∀ y, v = code y ↔ Uniform xs y

theorem uniform_append (xs : List Outcome) (x y : Outcome) :
    Uniform (xs ++ [x]) y ↔ x = y ∧ (xs = [] ∨ Uniform xs y) := by
  constructor
  · rintro ⟨_, all⟩
    refine ⟨all x (by simp), ?_⟩
    by_cases h : xs = []
    · exact .inl h
    exact .inr ⟨h, fun a ha => all a (List.mem_append_left _ ha)⟩
  · rintro ⟨rfl, h⟩
    refine ⟨by simp, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with left | right
    · rcases h with empty | u
      · simp [empty] at left
      exact u.2 a left
    simpa using right

theorem Exact.append {xs : List Outcome} {v : UInt64} (h : Exact xs v) (x : Outcome) :
    Exact (xs ++ [x]) (combine v (code x)) := by
  obtain ⟨lo, hi, same⟩ := accumulate x v ⟨h.1, h.2.1⟩
  refine ⟨lo, UInt64.le_trans hi (by decide), ?_, fun y => ?_⟩
  · simp
    exact fun eq => absurd (eq ▸ hi : (5 : UInt64) ≤ 4) (by decide)
  rw [same y, h.2.2.1, h.2.2.2 y, uniform_append]

theorem characterize (xs : List Outcome) : Exact xs (result xs) := by
  suffices ∀ s : List Outcome, ∀ v, Exact s v →
      Exact (s ++ xs) (xs.foldl (fun prior x => combine prior (code x)) v) by
    simpa [result] using this [] 5
      ⟨by decide, by decide, by simp, fun y => by cases y <;> simp [Uniform, code]⟩
  induction xs with
  | nil => intro s v h; simpa
  | cons x xs ih =>
    intro s v h
    simpa using ih _ _ (h.append x)

theorem unknown_iff (xs : List Outcome) : result xs = 4 ↔ Disagree xs := by
  obtain ⟨lo, hi, empty, uniform⟩ := characterize xs
  constructor
  · intro u
    cases xs with
    | nil => contradiction
    | cons x tail =>
      apply Classical.byContradiction
      intro h
      have hw : Uniform (x :: tail) x := by
        refine ⟨by simp, fun y hy => ?_⟩
        apply Classical.byContradiction
        intro ne
        exact h ⟨y, hy, x, .head _, ne⟩
      have := (uniform x).mpr hw
      have := code_small x
      grind
  · rintro ⟨a, ha, b, hb, ne⟩
    have no : ∀ x, result xs ≠ code x := by
      intro x eq
      have all := ((uniform x).mp eq).2
      exact ne ((all a ha).trans (all b hb).symm)
    have nonempty : xs ≠ [] := List.ne_nil_of_mem ha
    have nm := no .met
    have nf := no .failed
    have np := no .pending
    simp only [code] at nm nf np
    grind

/-- A binary decision over findings.  1 endorses, 2 withholds, and 0
indicates a malformed word.  An optional row cannot authorize a proposal. -/
def requireRow (prior required finding : UInt64) : UInt64 :=
  if prior = 0 || prior > 2 || required > 1 || finding = 0 || finding > 5 then 0
  else if prior = 1 && (required = 0 || finding = 1) then 1 else 2

structure Rule (α : Type) where
  required : Bool
  check : α → Outcome

def decision {α : Type} (worlds : List α) : List (Rule α) → UInt64
  | [] => if worlds.isEmpty then 2 else 1
  | r :: rs => requireRow (decision worlds rs) (if r.required then 1 else 0)
      (result (worlds.map r.check))

theorem endorse_iff {α : Type} (worlds : List α) (rs : List (Rule α)) :
    decision worlds rs = 1 ↔ worlds ≠ [] ∧
      ∀ r ∈ rs, r.required = true → ∀ w ∈ worlds, r.check w = .met := by
  induction rs with
  | nil => cases worlds <;> simp [decision]
  | cons r rs ih =>
    obtain ⟨lo, hi, _, meaning⟩ := characterize (worlds.map r.check)
    have met := meaning .met
    simp [Uniform, code] at met
    have valid : result (worlds.map r.check) ≠ 0 ∧ ¬result (worlds.map r.check) > 5 := by grind
    rw [decision]
    cases hr : r.required <;> simp [requireRow, valid.1, valid.2, hr, ih, met] <;> grind

/-- The opportunity closes after the inclusive deadline.  A report dated
later than the query cannot resolve an obligation at this prefix. -/
def deadline (now due present reported : UInt64) : UInt64 :=
  if present > 1 || (present = 0 && reported != 0) then 0
  else if present = 1 && reported ≤ now && reported ≤ due then 1
  else if now ≤ due then 3 else 2

theorem deadline_iff (now due present reported : UInt64)
    (valid : present ≤ 1 ∧ (present = 0 → reported = 0)) :
    (deadline now due present reported = 1 ↔ present = 1 ∧ reported ≤ now ∧ reported ≤ due) ∧
    (deadline now due present reported = 2 ↔ due < now ∧ (present = 0 ∨ due < reported)) ∧
    (deadline now due present reported = 3 ↔ now ≤ due ∧ (present = 0 ∨ now < reported)) := by
  simp only [deadline, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  repeat' split
  all_goals grind

end Demos.ATC.Findings
