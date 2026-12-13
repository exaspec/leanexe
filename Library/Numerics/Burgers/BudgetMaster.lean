module

public import Library.Numerics.Burgers.Compiled
public import Verified.Master

@[expose] public section

namespace Library.Numerics.Burgers

theorem burgersCheck_export :
    ({ name := "burgersCheck", funcIdx := 80 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem burgersCheckBudget_export :
    ({ name := "burgersCheckBudget", funcIdx := 81 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

abbrev BudgetInput := Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64 × Array Float × Array Float × Array Float

theorem burgersCheckBudget_bound (x : BudgetInput) : compiled.burgersCheckBudget.bound x = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := x
  exact compiled.burgersCheckBudget.bound_eq _ _ _ _ _ _ _ _ _ _ _ _

/-- The budget test uses natural arithmetic. An admitted call returns the original result,
including rejection of invalid coefficient data. -/
def BudgetResult (x : BudgetInput) (r : Result) : Prop :=
  let (nu, len, horizon, tol, K, n, nx, nt, budget, v, f, u0) := x
  r = if budgetDimensions K n nx nt then
    if reserved K.toNat n.toNat nx.toNat nt.toNat ≤ budget.toNat then
      burgersCheck nu len horizon tol K n nx nt v f u0
    else ⟨4, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

theorem burgersCheckBudget_master :
    Verified.Master compiled.module compiled.tables "burgersCheckBudget" (fun _ => 0)
      (fun _ : BudgetInput => True) BudgetResult :=
  .of_trapFree compiled.burgersCheckBudget.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    burgersCheckBudget_export (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [burgersCheckBudget_bound] at h)
    fun _ _ _ x _ _ => by
      obtain ⟨nu, len, horizon, tol, K, n, nx, nt, budget, v, f, u0⟩ := x
      by_cases h : budgetDimensions K n nx nt = true
      · simp only [BudgetResult, h, ite_true]
        exact budget_decision nu len horizon tol K n nx nt budget v f u0 h
      · simp only [BudgetResult, burgersCheckBudget, burgersCheckBudgetWith, h, Bool.false_eq_true, ite_false]

#print axioms burgersCheck_export
#print axioms burgersCheckBudget_master

end Library.Numerics.Burgers
