module

public import Demos.Navigation.Correction

@[expose] public section
namespace Demos.Navigation.Model

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

noncomputable section

variable {n m : ℕ}

def select (f : Fin m → Fin n) : Mat m n := fun i j => if f i = j then 1 else 0

theorem select_rows (f : Fin m → Fin n) (A : Mat n n) :
    select f * A * (select f)ᵀ = A.submatrix f f := by
  ext i j
  simp [Matrix.mul_apply, select]

theorem restrict_order {A B : Mat n n} (h : Below A B) (f : Fin m → Fin n) :
    Below (A.submatrix f f) (B.submatrix f f) := by
  have k := congruence h (select f)
  rw [select_rows, select_rows] at k
  exact k

def pivot (A : Mat n n) (k : Fin n) : Mat n n :=
  fun i j => A i j - A i k / A k k * A j k

theorem pivot_sym {A : Mat n n} (s : Aᵀ = A) (k : Fin n) :
    (pivot A k)ᵀ = pivot A k := by
  ext i j
  have eq : A j i = A i j := congrArg (fun M : Mat n n => M i j) s
  simp only [transpose_apply, pivot, eq]
  ring

private theorem pivot_eq (A : Mat n n) (k : Fin n) :
    update A (select (fun _ : Fin 1 => k)) 0 0 = pivot A k := by
  rw [update, innovation, select_rows, add_zero, add_zero]
  ext i j
  simp [pivot, schur, gain, Matrix.mul_apply, select, Matrix.inv_subsingleton,
    Ring.inverse_eq_inv, div_eq_mul_inv]

theorem diag_mono {A B : Mat n n} (h : Below A B) (k : Fin n) : A k k ≤ B k k := by
  have a := h (Pi.single k 1)
  simpa only [mulVec_single_one, single_dotProduct, one_mul, col_apply] using a

/-- A positive pivot in the lower endpoint suffices for monotonicity.
The whole matrix may be indefinite. -/
theorem pivot_mono {A B : Mat n n} (h : Below A B) (a : Aᵀ = A) (b : Bᵀ = B)
    (k : Fin n) (p : 0 < A k k) : Below (pivot A k) (pivot B k) := by
  have q := lt_of_lt_of_le p (diag_mono h k)
  rw [← pivot_eq, ← pivot_eq]
  apply update_mono h a b
  · ext i j
    rw [innovation, select_rows, add_zero]
    rfl
  · rw [innovation, select_rows, add_zero, Matrix.det_unique]
    exact isUnit_iff_ne_zero.mpr p.ne'
  · intro v
    rw [innovation, select_rows, add_zero]
    simp [dotProduct, Matrix.mulVec]
    nlinarith only [mul_nonneg p.le (sq_nonneg (v 0))]
  · rw [innovation, select_rows, add_zero, Matrix.det_unique]
    exact isUnit_iff_ne_zero.mpr q.ne'

/-- The tenth coordinate carries the shift of the right hand side and
the negative sum of squared innovation distances. -/
def liftIndex (i : Fin 10) : Fin 7 := if i = 9 then 6 else coord9 i.val

def shiftBlock (r z : Array Float) : Mat 10 10 := fun i j =>
  if i.val < 3 ∧ j.val < 3 then realOf r[3*i.val+j.val]!
  else if j = 9 ∧ i.val < 3 then -realOf z[i.val]!
  else if i = 9 ∧ j.val < 3 then -realOf z[j.val]!
  else 0

def augmented (W : Mat 7 7) (r z : Array Float) : Mat 10 10 :=
  W.submatrix liftIndex liftIndex + shiftBlock r z

def stages (W : Mat 7 7) (r z : Array Float) : ℕ → Mat 10 10
  | 0 => augmented W r z
  | k+1 => pivot (stages W r z k) (Fin.ofNat 10 k)

theorem stages_sym {W : Mat 7 7} {r z : Array Float}
    (s : Wᵀ = W) (sr : (shiftBlock r z)ᵀ = shiftBlock r z) (k : ℕ) :
    (stages W r z k)ᵀ = stages W r z k := by
  induction k with
  | zero => rw [stages, augmented, transpose_add, transpose_submatrix, s, sr]
  | succ k ih => exact pivot_sym ih _

theorem stages_mono {A B : Mat 7 7} {r z : Array Float}
    (h : Below A B) (a : Aᵀ = A) (b : Bᵀ = B) (sr : (shiftBlock r z)ᵀ = shiftBlock r z)
    (k : ℕ) (p : ∀ l < k, 0 < stages A r z l (Fin.ofNat 10 l) (Fin.ofNat 10 l)) :
    Below (stages A r z k) (stages B r z k) := by
  induction k with
  | zero =>
    intro v
    simp only [stages, augmented, Matrix.add_mulVec, dotProduct_add]
    exact add_le_add_left (restrict_order h liftIndex v) _
  | succ k ih =>
    exact pivot_mono (ih fun l hl => p l (by omega)) (stages_sym a sr k)
      (stages_sym b sr k) _ (p k (by omega))

end
#print axioms stages_mono
end Demos.Navigation.Model
