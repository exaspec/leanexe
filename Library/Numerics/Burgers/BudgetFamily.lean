module

public import Library.Numerics.Burgers.Budget
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

namespace Library.Numerics.Burgers

open Library.Numerics.Bounds

/-- Any successful finite-tolerance run witnesses the same certificate for every other finite
tolerance. Only the comparison that distinguishes statuses 0 and 2 can change. -/
theorem change_tolerance (nu len horizon t t' : Float) (K n nx nt : UInt64)
    (v f u0 : Array Float) (ht : finite t = true) (ht' : finite t' = true)
    (ok : (burgersCheck nu len horizon t K n nx nt v f u0).status = 0) :
    let r := burgersCheck nu len horizon t' K n nx nt v f u0
    (r.status = 0 ∨ r.status = 2) ∧
      r.bound = (burgersCheck nu len horizon t K n nx nt v f u0).bound := by
  simp only [burgersCheck, burgersCheckWith, valid, ht, ht'] at ok ⊢
  repeat' first | split at ok | split
  all_goals simp_all

/-- A spatially varying candidate on the unit period. The certificate exists for every finite
tolerance and every budget covering this grid. The PDE error statement still requires a solution. -/
theorem sine_family (tol : Float) (budget : UInt64) (ht : finite tol = true) (hb : 64 ≤ budget) :
    let r := burgersCheckBudget 0.5 1.0 1.0 tol 2 1 1 1 budget
      #[1.0, 0.0, 0.0, 0.00390625] #[0.0, 0.0, 0.0, 0.0] #[1.0, 0.0, 0.0, 0.0]
    (r.status = 0 ∨ r.status = 2) ∧ r.bound.toBits = 4600025243322875604 := by
  let v : Array Float := #[1.0, 0.0, 0.0, 0.00390625]
  let f : Array Float := #[0.0, 0.0, 0.0, 0.0]
  let u : Array Float := #[1.0, 0.0, 0.0, 0.0]
  have seed : (burgersCheck 0.5 1.0 1.0 0.5 2 1 1 1 v f u).status = 0 ∧
      (burgersCheck 0.5 1.0 1.0 0.5 2 1 1 1 v f u).bound.toBits = 4600025243322875604 := by
    decide +kernel
  have change := change_tolerance 0.5 1.0 1.0 0.5 tol 2 1 1 1 v f u (by decide +kernel) ht seed.1
  have fits : budgetCost 2 1 1 1 ≤ budget := hb
  have dims : budgetDimensions 2 1 1 1 = true := by decide
  simp only [burgersCheckBudget, burgersCheckBudgetWith, dims, fits, ite_true]
  exact ⟨change.1, (congrArg Float.toBits change.2).trans seed.2⟩

#print axioms change_tolerance
#print axioms sine_family

end Library.Numerics.Burgers
