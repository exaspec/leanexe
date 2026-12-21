module

public import DirectX86.Infinite
public import DirectX86.StepSimulation

@[expose] public section

namespace LeanExe.X86.Execution
open Wasm Wasm.SmallStep

variable {α : Type} {m : Module} {im : Native.Image} {a : Source α} {n i : Nat}
    {path : Nat → Source α} {trace : Nat → List (Request α)}

def FirstOver (path : Nat → Source α) (budget i : Nat) :=
  budget < (path i).charges.sum ∧ ∀ j, j < i → (path j).charges.sum ≤ budget

theorem first_over (over : n < (path i).charges.sum) : ∃ j, FirstOver path n j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases earlier : ∃ k, k < i ∧ n < (path k).charges.sum
    · obtain ⟨k, lt, high⟩ := earlier
      exact ih k lt high
    exact ⟨i, over, fun j lt => Nat.le_of_not_gt fun bad => earlier ⟨j, lt, bad⟩⟩

theorem interval.snoc (start len : Nat) (trace : Nat → List (Request α)) :
    interval trace start (len+1) = interval trace start len ++ trace (start+len) := by
  induction len generalizing start with
  | zero => simp [interval]
  | succ len ih =>
    rw [interval.cons, ih, interval.cons, List.append_assoc, Nat.add_right_comm, Nat.add_assoc]

theorem Diverges.prefix (run : Diverges m im a path trace)
    (fits : ∀ j, j ≤ i → (path j).charges.sum ≤ n) :
    Prefix m im n a (interval trace 0 i) (path i) := by
  induction i with
  | zero =>
    rw [← run.1]
    exact .nil (fits 0 (Nat.le_refl _))
  | succ i ih =>
    rw [interval.snoc, Nat.zero_add]
    apply (ih (fun j hj => fits j (Nat.le_succ_of_le hj))).trans
    have last := Prefix.cons (fits i (Nat.le_succ _)) (run.2 i) (.nil (fits _ (Nat.le_refl _)))
    rwa [List.append_nil] at last

theorem Diverges.stopped (run : Diverges m im a path trace) (first : FirstOver path n i) :
    Stopped m im n a (interval trace 0 i) (path i).config.store.wasm := by
  cases i with
  | zero =>
    rw [← run.1]
    exact .inl ⟨first.1, rfl, rfl⟩
  | succ i =>
    have pathTo := run.prefix (i := i) (n := n) (fun j hj => first.2 j (by omega))
    have move := run.2 i
    have silent := (move.over pathTo.fits first.1).1
    have same := move.unchanged pathTo.fits first.1
    rw [interval.snoc, Nat.zero_add, silent, List.append_nil]
    rw [silent] at move
    exact .inr ⟨_, _, pathTo, move, first.1, same⟩

theorem Diverges.budget (run : Diverges m im a path trace) (n : Nat) :
    Infinite m im n a path trace ∨
      ∃ i, FirstOver path n i ∧ Stopped m im n a (interval trace 0 i) (path i).config.store.wasm := by
  by_cases over : ∃ j, n < (path j).charges.sum
  · obtain ⟨j, exceeds⟩ := over
    obtain ⟨i, first⟩ := first_over exceeds
    exact .inr ⟨i, first, run.stopped first⟩
  exact .inl ⟨run.1, fun j => ⟨Nat.le_of_not_gt fun h => over ⟨j, h⟩, run.2 j⟩⟩

#print axioms Diverges.budget

end LeanExe.X86.Execution
