module

public import Demos.ATC.Findings

@[expose] public section

namespace Demos.ATC.Assessment

def Reply (valid criterion : Prop) (r : UInt64) : Prop :=
  (r = 0 ↔ ¬valid) ∧ (r = 1 ↔ valid ∧ criterion) ∧ (r = 2 ↔ valid ∧ ¬criterion)

theorem evaluate {valid test criterion : Prop} [Decidable valid] [Decidable test]
    (h : valid → (test ↔ criterion)) :
    Reply valid criterion (if valid then if test then 1 else 2 else 0) := by
  by_cases hv : valid
  · by_cases ht : test <;> simp [Reply, hv, ht, ← h hv]
  · simp [Reply, hv]

/-- A list of requirements shares the same possible inputs.  Each returned
word must answer the corresponding predicate on that input. -/
structure Requirement (α : Type) where
  required : Bool
  property : α → Prop
  apply : α → UInt64
  exactResult : ∀ a, Reply True (property a) (apply a)

def Requirement.asRule {α : Type} (r : Requirement α) : Findings.Rule α :=
  ⟨r.required, fun x => if r.apply x = 1 then .met else .failed⟩

theorem approved {α : Type} (xs : List α) (rs : List (Requirement α)) :
    Findings.decision xs (rs.map Requirement.asRule) = 1 ↔
      xs ≠ [] ∧ ∀ r ∈ rs, r.required = true → ∀ x ∈ xs, r.property x := by
  have yes (r : Requirement α) (x : α) : r.apply x = 1 ↔ r.property x := by
    simpa using (r.exactResult x).2.1
  rw [Findings.endorse_iff]
  simp [Requirement.asRule, yes]

end Demos.ATC.Assessment
