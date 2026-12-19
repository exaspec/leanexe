module

public import Demos.Navigation.Stages
public import Demos.Gate.Mahalanobis

@[expose] public section
namespace Demos.Navigation.Model

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

noncomputable section

variable (W : Mat 7 7) (r z : Array Float)


def fixRow (j : Fin 3) : Fin 10 := ⟨j.val, by omega⟩

def innovationBlock : Mat 3 3 := (augmented W r z).submatrix fixRow fixRow

def crossBlock : Mat 7 3 := (augmented W r z).submatrix trail fixRow

def Pivots : Prop := ∀ k < 3, 0 < Gate.Model.elimA (joint W r) k k k

theorem joint_sym (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z) :
    Gate.Model.Symm (joint W r) := by
  intro i j
  have swap : W (coord9 j) (coord9 i) = W (coord9 i) (coord9 j) :=
    congrArg (fun M : Mat 7 7 => M (coord9 i) (coord9 j)) s
  unfold joint
  rw [swap]
  by_cases h : i < 3 ∧ j < 3
  · have a : shiftBlock r z ⟨j, by omega⟩ ⟨i, by omega⟩ =
        shiftBlock r z ⟨i, by omega⟩ ⟨j, by omega⟩ :=
      congrArg (fun M : Mat 10 10 => M ⟨i, by omega⟩ ⟨j, by omega⟩) sr
    simp only [shiftBlock, h.1, h.2, and_self, ite_true] at a ⊢
    rw [a]
  · rw [ite_eq_right h, ite_eq_right fun p => h ⟨p.2,p.1⟩]

theorem innovation_eq : innovationBlock W r z = Gate.Model.toMatrix 3 (joint W r) := by
  ext i j
  exact stages_matrix W r z 0 (by decide) (fixRow i) (fixRow j)
    (by omega) (by omega) (by simp [fixRow]; omega) (by simp [fixRow]; omega)

theorem distance_eq (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (hp : Pivots W r) :
    distance W r z = Gate.Model.mahalanobis (innovationBlock W r z)
      (fun i => rhs W z i.val) := by
  rw [innovation_eq]
  exact (Gate.Model.mahalanobis_eq (joint_sym W r z s sr) hp _).symm

/-- Subtract a fixed combination of the three measurement rows. When
the gain solves the innovation system, each pivot preserves this row. -/
def residual (K : Mat 7 3) (A : Mat 10 10) (i : Fin 7) (j : Fin 10) : ℝ :=
  A (trail i) j - ∑ l, K i l * A (fixRow l) j

theorem pivot_residual (K : Mat 7 3) (A : Mat 10 10) (i : Fin 7) (j k : Fin 10) :
    residual K (pivot A k) i j =
      residual K A i j - residual K A i k / A k k * A j k := by
  simp only [residual, pivot, mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv,
    sub_mul, Finset.sum_mul, mul_assoc]
  ring

theorem residual_fixed (K : Mat 7 3) (h : K * innovationBlock W r z = crossBlock W r z)
    (i : Fin 7) (k : ℕ) (hk : k ≤ 3) (j : Fin 10) :
    residual K (stages W r z k) i j = residual K (augmented W r z) i j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    let q : Fin 3 := ⟨k, by omega⟩
    have t : Fin.ofNat 10 k = fixRow q := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have eq : residual K (augmented W r z) i (fixRow q) = 0 :=
      sub_eq_zero.mpr (congrArg (fun M : Mat 7 3 => M i q) h.symm)
    rw [stages, pivot_residual, ih (by omega), ih (by omega), t, eq, zero_div, zero_mul, sub_zero]

theorem rows_zero (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (hp : Pivots W r) (k : ℕ) (hk : k ≤ 3) (i j : Fin 10) (hi : i.val < k) :
    stages W r z k i j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [stages, pivot]
    by_cases lt : i.val < k
    · rw [ih (by omega) _ lt, ih (by omega) _ lt, zero_div, zero_mul, sub_zero]
    have eq : Fin.ofNat 10 k = i := Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans (by omega))
    have p : 0 < stages W r z k i i := by
      rw [stages_matrix W r z k (by omega) i i (by omega) (by omega) (by omega) (by omega),
        show i.val = k by omega]
      exact hp k hk
    have swap : stages W r z k j i = stages W r z k i j :=
      congrArg (fun M : Mat 10 10 => M i j) (stages_sym s sr k)
    rw [eq, div_self p.ne', one_mul, swap, sub_self]

/-- The exact recursion used by the numerical proof is the full
block Kalman update, including the mean and the distance accumulator. -/
theorem corrected_schur (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (hp : Pivots W r) :
    corrected W r z = schur W (crossBlock W r z) (innovationBlock W r z) := by
  have pd : (innovationBlock W r z).PosDef := by
    rw [innovation_eq]
    exact Gate.Model.posDef_of_pivots (joint_sym W r z s sr) hp
  have solve := gain_solve (crossBlock W r z) (isUnit_iff_ne_zero.mpr pd.det_pos.ne')
  rw [corrected_eq W r z s sr]
  ext i j
  have eq := residual_fixed W r z _ solve i 3 le_rfl (trail j)
  have zero : ∀ l, stages W r z 3 (fixRow l) (trail j) = 0 :=
    fun l => rows_zero W r z s sr hp 3 le_rfl _ _ l.isLt
  have tail : augmented W r z (trail i) (trail j) = W i j := by
    have h : ∀ i, liftIndex (trail i) = i := by decide +kernel
    simp [augmented, h, shiftBlock, show ∀ i, ¬(trail i).val < 3 from fun _ => by simp [trail]]
  have swap : ∀ l, augmented W r z (fixRow l) (trail j) = crossBlock W r z j l :=
    fun l => congrArg (fun M : Mat 10 10 => M (trail j) (fixRow l)) (stages_sym s sr 0)
  simp only [residual, zero, mul_zero, Finset.sum_const_zero, sub_zero, tail, swap] at eq
  exact eq

end
#print axioms distance_eq
#print axioms corrected_schur
end Demos.Navigation.Model
