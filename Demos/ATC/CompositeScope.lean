module

public import Demos.ATC.CompositeCases

@[expose] public section

namespace Demos.ATC.Composite

open Demos.ATC.Ledger Demos.ATC.Ledger.Words Wasm LeanExe.Pipeline

variable {κ ν α : Type}

/-- The host supplies group membership and the current period of each visit. -/
def InScope (op : Operation) (k : κ) (members : List κ) (period : κ → Nat)
    (inv : Inventory κ ν) : Prop :=
  ∀ o ∈ inv.keys, o.operation = op ∧ (o.visit = k ∨ o.visit ∈ members) ∧
    o.period = period o.visit

def Inventory.checked [DecidableEq κ] (inv : Inventory κ ν) (op : Operation)
    (k : κ) (members : List κ) (period : κ → Nat) : Inventory κ ν :=
  { inv with
    certified := inv.certified && inv.keys.all fun o =>
      decide (o.operation = op ∧ (o.visit = k ∨ o.visit ∈ members) ∧ o.period = period o.visit) }

theorem checked_iff [DecidableEq κ] (op : Operation) (k : κ) (members : List κ)
    (period : κ → Nat) (inv : Inventory κ ν) (js : List (Obligation κ ν × Result)) :
    AllMet (inv.checked op k members period) js ↔ InScope op k members period inv ∧
      AllMet inv js := by
  simp only [AllMet, Inventory.checked, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, InScope]
  exact ⟨fun ⟨⟨c, s⟩, t⟩ => ⟨s, c, t⟩, fun ⟨s, c, t⟩ => ⟨⟨c, s⟩, t⟩⟩

theorem scoped_calls [DecidableEq ν] (env : HostEnv Unit) (store : Store Unit)
    (bind : UInt64 → Visit Pair) (is : List (Instance α Pair UInt64 ν))
    (steps : List (Console α ν)) (k : UInt64) (ext members : List UInt64)
    (complete : Bool) (period : UInt64 → Nat) (inv : Inventory UInt64 ν) :
    let C := HostState.run bind is steps
    let L := labels bind (C.history bind)
    let js := specJudgments is C.seen
    ((C.tables.call bind (proposeInput bind is C k ext complete
        (inv.checked .grant k members period))).2 = 2 ↔
      (InScope .grant k members period inv ∧ AllMet inv js) ∧ ¬ Used L k ∧
      complete = true ∧ ¬ Active bind L (bind k).runway ∧
      ∀ j, (bind j).runway = (bind k).runway → ¬ Open L j) ∧
    ((C.tables.call bind (reconcileInput bind is C k
        (inv.checked .release k members period))).2 = 3 ↔
      (InScope .release k members period inv ∧ AllMet inv js) ∧ Outstanding L k) := by
  have h := (compositeSeries α ν env store bind is steps).2.2.2
  dsimp only
  constructor
  · rw [h.1, checked_iff]
  · rw [h.2, checked_iff]

#print axioms checks_exact
#print axioms judgments_spec
#print axioms checks_unrelated
#print axioms compositeSeries
#print axioms release_isolation
#print axioms host_exclusion
#print axioms Cases.example_series
#print axioms scoped_calls

end Demos.ATC.Composite
