module

public import LeanExe.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Real matrix identities for a measurement block S and cross covariance C.
The order is by quadratic forms. It applies to the augmented state even
when its last diagonal entry is negative. -/

namespace Library.Numerics.LinearAlgebra.Symmetric
open Matrix

noncomputable section
variable {n m : ℕ}
abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

def Below (A B : Mat n n) := ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)

def gain (C : Mat n m) (S : Mat m m) := C * S⁻¹

def schur (P : Mat n n) (C : Mat n m) (S : Mat m m) :=
  P - gain C S * Cᵀ

/-- Error matrix of an arbitrary linear correction L. -/
def risk (P : Mat n n) (C : Mat n m) (S : Mat m m) (L : Mat n m) :=
  P - L * Cᵀ - C * Lᵀ + L * S * Lᵀ

theorem gain_solve (C : Mat n m) {S : Mat m m} (hi : IsUnit S.det) :
    gain C S * S = C := by
  rw [gain, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hi, Matrix.mul_one]

theorem risk_gap (P : Mat n n) (C : Mat n m) {S : Mat m m}
    (hs : Sᵀ = S) (hi : IsUnit S.det) (L : Mat n m) :
    risk P C S L = schur P C S + (L - gain C S) * S * (L - gain C S)ᵀ := by
  have h := gain_solve C hi
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, hs] at ht
  rw [risk, schur, Matrix.transpose_sub, Matrix.sub_mul, h, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc L S (gain C S)ᵀ, ht]
  have hc : gain C S * Cᵀ = C * (gain C S)ᵀ := by
    calc
      _ = gain C S * (S * (gain C S)ᵀ) := by rw [ht]
      _ = _ := by rw [← Matrix.mul_assoc, h]
  rw [hc]
  abel

theorem congruence {A B : Mat m m} (h : Below A B) (M : Mat n m) :
    Below (M * A * Mᵀ) (M * B * Mᵀ) := by
  intro v
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  rw [Matrix.dotProduct_mulVec v M, Matrix.dotProduct_mulVec v M]
  exact h _

theorem gain_optimal (P : Mat n n) (C : Mat n m) {S : Mat m m}
    (hs : Sᵀ = S) (hi : IsUnit S.det) (hp : Below 0 S) (L : Mat n m) :
    Below (schur P C S) (risk P C S L) := by
  rw [risk_gap P C hs hi]
  have h := congruence hp (L - gain C S)
  intro v
  have hv := h v
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero] at hv
  rw [Matrix.add_mulVec, dotProduct_add]
  exact le_add_of_nonneg_right hv

theorem optimal_risk (P : Mat n n) (C : Mat n m) {S : Mat m m}
    (hi : IsUnit S.det) : risk P C S (gain C S) = schur P C S := by
  rw [risk, gain_solve C hi, sub_add_cancel, schur]

/-- For two joint matrices ordered on all linear residuals, compare the
lower optimum with the upper optimum by using the same gain in both. -/
theorem schur_monotone {P P' : Mat n n} {C C' : Mat n m} {S S' : Mat m m}
    (hs : Sᵀ = S) (hi : IsUnit S.det) (hp : Below 0 S) (hi' : IsUnit S'.det)
    (ordered : ∀ L, Below (risk P C S L) (risk P' C' S' L)) :
    Below (schur P C S) (schur P' C' S') := by
  have h := ordered (gain C' S')
  rw [optimal_risk P' C' hi'] at h
  intro v
  exact (gain_optimal P C hs hi hp _ v).trans (h v)

theorem covariance_decreases (P : Mat n n) (C : Mat n m) {S : Mat m m}
    (hs : Sᵀ = S) (hi : IsUnit S.det) (hp : Below 0 S) :
    Below (schur P C S) P := by
  simpa [risk] using gain_optimal P C hs hi hp 0

/-- Joseph form, for arbitrary gains. -/
theorem joseph (P : Mat n n) (H : Mat m n) (R : Mat m m) (L : Mat n m) (h : Pᵀ = P) :
    risk P (P * Hᵀ) (H * P * Hᵀ + R) L =
      (1 - L * H) * P * (1 - L * H)ᵀ + L * R * Lᵀ := by
  simp only [risk, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Compare the same correction for two ordered priors. This proof uses
no definiteness of either prior, only their order and symmetry. -/
theorem risk_mono {P U : Mat n n} (h : Below P U) (p : Pᵀ = P) (u : Uᵀ = U)
    (H : Mat m n) (R : Mat m m) (L : Mat n m) :
    Below (risk P (P * Hᵀ) (H * P * Hᵀ + R) L)
      (risk U (U * Hᵀ) (H * U * Hᵀ + R) L) := by
  rw [joseph P H R L p, joseph U H R L u]
  intro v
  simp only [Matrix.add_mulVec, dotProduct_add]
  exact add_le_add_left (congruence h (1 - L * H) v) _

end

#print axioms gain_optimal
#print axioms schur_monotone
#print axioms covariance_decreases
#print axioms joseph
#print axioms risk_mono
end Library.Numerics.LinearAlgebra.Symmetric
