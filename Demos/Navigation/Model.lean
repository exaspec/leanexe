module

public import Library.Numerics.LinearAlgebra.Symmetric.Schur

@[expose] public section

/-! Prediction and measurement in the augmented matrix order. The last
row of Z holds minus the observation. The last column of H is zero.
Both maps work in any dimension. -/
namespace Demos.Navigation.Model

open Library.Numerics.LinearAlgebra.Symmetric Matrix

noncomputable section
variable {n m : ℕ}

def predict (W F Q : Mat n n) := F * W * Fᵀ + Q

def innovation (W : Mat n n) (H : Mat m n) (R : Mat m m) :=
  H * W * Hᵀ + R

def update (W : Mat n n) (H : Mat m n) (R : Mat m m) (Z : Mat n m) :=
  schur W (W * Hᵀ + Z) (innovation W H R)

theorem predict_mono {A B : Mat n n} (h : Below A B) (F Q : Mat n n) :
    Below (predict A F Q) (predict B F Q) := by
  intro v
  simp only [predict, Matrix.add_mulVec, dotProduct_add]
  exact add_le_add_left (congruence h F v) _

theorem shift (P : Mat n n) (C Z : Mat n m) (S : Mat m m) (L : Mat n m) :
    risk P (C + Z) S L = risk P C S L - L * Zᵀ - Z * Lᵀ := by
  simp only [risk, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  abel

/-- The shift by the measurement cancels in the comparison. There is no
positive definiteness requirement on the full augmented matrices. -/
theorem update_mono {A B : Mat n n} (h : Below A B) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (H : Mat m n) (R : Mat m m) (Z : Mat n m)
    (hs : (innovation A H R)ᵀ = innovation A H R)
    (hi : IsUnit (innovation A H R).det) (hp : Below 0 (innovation A H R))
    (hj : IsUnit (innovation B H R).det) :
    Below (update A H R Z) (update B H R Z) := by
  apply schur_monotone hs hi hp hj
  intro L v
  rw [shift, shift]
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  exact sub_le_sub (sub_le_sub (risk_mono h ha hb H R L v) le_rfl) le_rfl

/-- Relation of a calculated pair to the ideal matrix. -/
def Bracket (lo w hi : Mat n n) := Below lo w ∧ Below w hi

/-- A monotone step with outward endpoint errors preserves the relation.
The branch (update or prediction) must be shared by all three evaluations. -/
theorem bracket_step {lo w hi lo' hi' : Mat n n} (f : Mat n n → Mat n n)
    (b : Bracket lo w hi)
    (mono : ∀ a c, Below lo a → Below a c → Below c hi → Below (f a) (f c))
    (l : Below lo' (f lo)) (u : Below (f hi) hi') :
    Bracket lo' (f w) hi' :=
  ⟨fun v => (l v).trans (mono lo w (fun _ => le_rfl) b.1 b.2 v),
   fun v => (mono w hi b.1 b.2 (fun _ => le_rfl) v).trans (u v)⟩

/-- A pair of rectangular projections reads any block of a Schur complement.
For the augmented navigation matrix take A and B to be the state selector
or the final-coordinate selector. These choices yield respectively covariance,
mean and the change in the accumulated squared distance. -/
theorem project {i j : ℕ} (A : Mat i n) (B : Mat j n)
    (W : Mat n n) (C : Mat n m) (S : Mat m m) :
    A * schur W C S * Bᵀ = A * W * Bᵀ - gain (A * C) S * (B * C)ᵀ := by
  simp only [schur, gain, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- When the prior and noise have nonnegative quadratic forms, the exact
posterior does as well. The posterior may be singular. -/
theorem posterior_nonnegative {P : Mat n n} {R : Mat m m} (H : Mat m n)
    (hp : Below 0 P) (hr : Below 0 R) (hs : Pᵀ = P)
    (hi : IsUnit (innovation P H R).det) :
    Below 0 (update P H R 0) := by
  rw [update, add_zero, ← optimal_risk _ _ hi, innovation, joseph _ _ _ _ hs]
  let K := gain (P * Hᵀ) (H * P * Hᵀ + R)
  have a := congruence hp (1 - K * H)
  have b := congruence hr K
  intro v
  have ha := a v
  have hb := b v
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero] at ha hb
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.zero_mulVec, dotProduct_zero]
  exact add_nonneg ha hb

/-- Iteration over a schedule of maps with certified rounding at each end. -/
theorem bracket_run (lo w hi : ℕ → Mat n n) (f : ℕ → Mat n n → Mat n n)
    (start : Bracket (lo 0) (w 0) (hi 0))
    (trajectory : ∀ k, w (k+1) = f k (w k))
    (mono : ∀ k a c, Below (lo k) a → Below a c → Below c (hi k) → Below (f k a) (f k c))
    (lower : ∀ k, Below (lo (k+1)) (f k (lo k)))
    (upper : ∀ k, Below (f k (hi k)) (hi (k+1))) (k : ℕ) :
    Bracket (lo k) (w k) (hi k) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [trajectory k]
    exact bracket_step (f k) ih (mono k) (lower k) (upper k)

end

#print axioms predict_mono
#print axioms update_mono
#print axioms bracket_run
#print axioms project
#print axioms posterior_nonnegative
end Demos.Navigation.Model
