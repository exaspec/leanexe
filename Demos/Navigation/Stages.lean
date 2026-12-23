module

public import Demos.Navigation.Pivot

@[expose] public section
namespace Demos.Navigation.Model

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

noncomputable section

variable (W : Mat 7 7) (r z : Array Float)

private theorem pivot_index {k : ℕ} (hk : k < 3) :
    (Fin.ofNat 10 k).val = k := Nat.mod_eq_of_lt (by omega)

theorem stages_matrix (k : ℕ) (hk : k ≤ 3) (i j : Fin 10)
    (hi : k ≤ i.val) (hj : k ≤ j.val) (ui : i.val < 9) (uj : j.val < 9) :
    stages W r z k i j = Gate.Model.elimA (joint W r) k i.val j.val := by
  induction k generalizing i j with
  | zero =>
    have a : i ≠ 9 := by omega
    have b : j ≠ 9 := by omega
    simp [stages, augmented, liftIndex, shiftBlock, joint, Gate.Model.elimA, a, b]
    split <;> simp_all
  | succ k ih =>
    let t := Fin.ofNat 10 k
    have ht : t.val = k := pivot_index hk
    rw [stages, pivot, Gate.Model.elimA_succ hi hj]
    rw [ih (by omega) i j (by omega) (by omega) ui uj,
      ih (by omega) i t (by omega) (by omega) ui (by omega),
      ih (by omega) t t (by omega) (by omega) (by omega) (by omega),
      ih (by omega) j t (by omega) (by omega) uj (by omega), ht]

theorem stages_rhs (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (k : ℕ) (hk : k ≤ 3) (i : Fin 10) (hi : k ≤ i.val) (ui : i.val < 9) :
    stages W r z k i 9 = Gate.Model.elimR (joint W r) (rhs W z) k i.val := by
  induction k generalizing i with
  | zero =>
    have a : i ≠ 9 := by omega
    simp [stages, augmented, liftIndex, shiftBlock, rhs, Gate.Model.elimR, a]
    split <;> simp_all [sub_eq_add_neg]
  | succ k ih =>
    let t := Fin.ofNat 10 k
    have ht : t.val = k := pivot_index hk
    have swap : stages W r z k 9 t = stages W r z k t 9 :=
      congrArg (fun M : Mat 10 10 => M t 9) (stages_sym s sr k)
    rw [stages, pivot, Gate.Model.elimR_succ hi, swap]
    rw [ih (by omega) i (by omega) ui,
      stages_matrix W r z k (by omega) i t (by omega) (by omega) ui (by omega),
      stages_matrix W r z k (by omega) t t (by omega) (by omega) (by omega) (by omega),
      ih (by omega) t (by omega) (by omega), ht]

theorem stages_corner (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (k : ℕ) (hk : k ≤ 3) :
    stages W r z k 9 9 = W 6 6 - Gate.Model.quad (joint W r) (rhs W z) k := by
  induction k with
  | zero =>
    simp [stages, augmented, liftIndex, shiftBlock, Gate.Model.quad]
  | succ k ih =>
    let t := Fin.ofNat 10 k
    have ht : t.val = k := pivot_index hk
    have swap : stages W r z k 9 t = stages W r z k t 9 :=
      congrArg (fun M : Mat 10 10 => M t 9) (stages_sym s sr k)
    rw [stages, pivot, swap, ih (by omega), Gate.Model.quad,
      stages_matrix W r z k (by omega) t t (by omega) (by omega) (by omega) (by omega),
      stages_rhs W r z s sr k (by omega) t (by omega) (by omega), ht]
    ring

def trail (i : Fin 7) : Fin 10 := ⟨i.val + 3, by omega⟩

theorem corrected_eq (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z) :
    corrected W r z = (stages W r z 3).submatrix trail trail := by
  ext i j
  rw [submatrix_apply, corrected]
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact (stages_corner W r z s sr 3 le_rfl).symm
  · rename_i h
    split
    · rename_i hi
      subst i
      have swap : stages W r z 3 (trail 6) (trail j) = stages W r z 3 (trail j) 9 :=
        congrArg (fun M : Mat 10 10 => M (trail j) 9) (stages_sym s sr 3)
      rw [swap]
      exact (stages_rhs W r z s sr 3 le_rfl (trail j) (by simp [trail]) (by simp [trail]; omega)).symm
    · split
      · rename_i hj
        subst j
        exact (stages_rhs W r z s sr 3 le_rfl (trail i) (by simp [trail]) (by simp [trail]; omega)).symm
      · exact (stages_matrix W r z 3 le_rfl (trail i) (trail j)
          (by simp [trail]) (by simp [trail]) (by simp [trail]; omega) (by simp [trail]; omega)).symm

theorem corrected_sym (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z) :
    (corrected W r z)ᵀ = corrected W r z := by
  rw [corrected_eq W r z s sr, transpose_submatrix, stages_sym s sr]

/-- Comparing the joint matrices also compares the mean and the distance
accumulator. The lower endpoint alone needs certified positive pivots. -/
theorem corrected_mono {B : Mat 7 7} (h : Below W B)
    (s : Wᵀ = W) (b : Bᵀ = B) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (hp : ∀ k < 3, 0 < Gate.Model.elimA (joint W r) k k k) :
    Below (corrected W r z) (corrected B r z) := by
  rw [corrected_eq W r z s sr, corrected_eq B r z b sr]
  apply restrict_order
  apply stages_mono h s b sr
  intro k hk
  have eq := pivot_index hk
  rw [stages_matrix W r z _ hk.le _ _ (by omega) (by omega) (by omega) (by omega), eq]
  exact hp k hk

theorem pivot_positive {B : Mat 7 7} (h : Below W B)
    (s : Wᵀ = W) (b : Bᵀ = B) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (hp : ∀ k < 3, 0 < Gate.Model.elimA (joint W r) k k k) :
    ∀ k < 3, 0 < Gate.Model.elimA (joint B r) k k k := by
  intro k hk
  have sm := stages_mono h s b sr k (fun l hl => by
    have hl' := lt_trans hl hk
    have eq := pivot_index hl'
    rw [stages_matrix W r z _ hl'.le _ _ (by omega) (by omega) (by omega) (by omega), eq]
    exact hp l hl')
  have eq := pivot_index hk
  have d := diag_mono sm (Fin.ofNat 10 k)
  rw [stages_matrix W r z _ hk.le _ _ (by omega) (by omega) (by omega) (by omega),
      stages_matrix B r z _ hk.le _ _ (by omega) (by omega) (by omega) (by omega), eq] at d
  exact lt_of_lt_of_le (hp k hk) d

end
#print axioms corrected_eq
#print axioms corrected_mono
end Demos.Navigation.Model
