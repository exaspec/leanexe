module

public import Demos.ATC.Reserve
public import Demos.ATC.LedgerCalls

@[expose] public section

/-! A tower reservation with the shared ledger as the external test.
The caller supplies the ledger words for the same runway and visit, the tally of
that runway's roster, and the required findings for this attempt. -/

namespace Demos.ATC.Reserve

open Tower
open Issued (Binding)
open Ledger.Words

theorem folded_one (codes : List UInt64) :
    codes.foldl gather 0 = 1 ↔ codes ≠ [] ∧ ∀ c ∈ codes, c = 1 := by
  rw [← fold_met]
  generalize codes.foldl gather 0 = a
  by_cases h : a = 0 <;> simp [worstOf, h]

theorem propose_two (k held owner slot complete duty acc : UInt64) :
    (propose k held owner slot complete duty acc).2.2.2 = 2 ↔
    held = 0 ∧ owner = 0 ∧ slot = 0 ∧ complete = 1 ∧ duty = 0 ∧ acc = 1 := by
  constructor
  · intro allowed
    obtain ⟨rfl, rfl, rfl, rfl, rfl, w⟩ := propose_granted allowed
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    by_cases h : acc = 0 <;> simp [worstOf, h] at w
    exact w
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

theorem reconcile_three (k held owner slot acc : UInt64) :
    (Ledger.Words.reconcile k held owner slot acc).2.2.2 = 3 ↔
    ownerOk held owner = true ∧ slotOk slot = true ∧
    (held = 1 ∧ owner = k ∨ slot = 3) ∧ acc = 1 := by
  by_cases high : acc > 5
  · have ne : acc ≠ 1 := by intro e; rw [e] at high; contradiction
    simp [Ledger.Words.reconcile, high, ne]
  by_cases ok : ownerOk held owner = true ∧ slotOk slot = true
  · obtain ⟨ho, hs⟩ := ok
    have code : 10 + worstOf acc ≠ 3 := by
      rcases acc_cases high with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have one : worstOf acc = 1 ↔ acc = 1 := by
      by_cases z : acc = 0 <;> simp [worstOf, z]
    simp only [Ledger.Words.reconcile, ho, hs, high]
    split_ifs <;> simp_all
    grind
  · rcases not_and_or.mp ok with no | no
    · simp [Ledger.Words.reconcile, no]
    · simp [Ledger.Words.reconcile, no]

/-- Both the tower record and the word ledger allow the reservation. -/
theorem reserve_iff (inputs : List Input) (b : Binding)
    (held owner slot complete duty : UInt64) (codes : List UInt64) :
    admits (grantedWord (console inputs).1 b)
      ((propose b.key held owner slot complete duty (codes.foldl gather 0)).2.2.2 == 2) = true ↔
    Grant (record inputs) b.visit ∧ held = 0 ∧ owner = 0 ∧ slot = 0 ∧ complete = 1 ∧ duty = 0 ∧
    codes ≠ [] ∧ ∀ c ∈ codes, c = 1 := by
  rw [(tests_spec inputs b _).1, beq_iff_eq, propose_two, folded_one]

/-- An open ledger duty can be reconciled without a grant once the tower has
recovered and the movement record has no remaining obligation. -/
theorem release_iff (inputs : List Input) (b : Binding)
    (held owner slot : UInt64) (codes : List UInt64) :
    frees ((Ledger.Words.reconcile b.key held owner slot (codes.foldl gather 0)).2.2.2 == 3)
      (console inputs).1.recovered (dutyWord (console inputs).1 b) = true ↔
    (ownerOk held owner = true ∧ slotOk slot = true ∧
      (held = 1 ∧ owner = b.key ∨ slot = 3) ∧ codes ≠ [] ∧ ∀ c ∈ codes, c = 1) ∧
    Recovered (record inputs) ∧ ¬ Obligated (record inputs) b.visit := by
  rw [(tests_spec inputs b _).2, beq_iff_eq, reconcile_three, folded_one]

end Demos.ATC.Reserve
