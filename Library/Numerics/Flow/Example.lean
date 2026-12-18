module

public import Library.Numerics.Flow.Chain
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
A horizon of two segments that meets the hypotheses of `chain` and attains its bounds.  The field
is `F(y) = (y₁, 1)` on `ℝ²`, whose Jacobian is the constant `A = [[0, 1], [0, 0]]`, and the
solution from `(0, c)` is `(c s + s²/2, c + s)`.  The candidate of each segment is the constant 0,
with the residual `(0, −1)`, and `M(s) = [[1, s], [0, 1]]` is the fundamental matrix of `A`.  The
segments have length 1 and order 2, for which the bound of a segment is `(s²/2, s)`.

The set of initial states holds the `(0, c)` with `|c| ≤ 1/2`: `ρ = (0, 1/2)`, and the first piece
has `L`, `C`, and `B` the identity and `δ = 0`.  The second piece has `L = M(1)` and
`δ = (1/2, 1)`, and the piece of the last knot has `L = M(1) M(1)` and `δ = (2, 2)`.  `certified`
proves the certificates and the tests of the two segments, `joined` the inequalities of the two
knots, and `inverts` the facts of the last knot, and `enclosed` applies `chain` to the solution
`x` from `(0, 1/2)`.  `attained` states that the bound of the first segment equals
`x(s) − p(s) − M(s) (x(0) − p(0))`, and `attained_last` that the bound of the remainder at the
last knot equals `x(2) − L r`.

`Cubic` uses a field with a varying Jacobian and a disturbance bounded on the tube.
-/

namespace Library.Numerics.Flow.Example

open Set Matrix

noncomputable section

/-- The field `F(y) = (y₁, 1)`. -/
def F (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![y 1, 1]

/-- The solution from `(0, 1/2)`. -/
def x (s : ℝ) : Fin 2 → ℝ := ![s / 2 + s ^ 2 / 2, 1 / 2 + s]

/-- The derivative of `x`. -/
def x' (s : ℝ) : Fin 2 → ℝ := ![1 / 2 + s, 1]

/-- The Jacobian of `F`. -/
def A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]

/-- The fundamental matrix of `A`. -/
def M (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, s], ![0, 1]]

/-- The bound of the residual of the candidate 0. -/
def d : Fin 2 → ℝ := ![0, 1]

/-- The box of the parameters. -/
def ρ : Fin 2 → ℝ := ![0, 1 / 2]

/-- The first piece. -/
def piece0 : Piece (Fin 2) (Fin 2) where
  p := fun _ => 0
  p' := fun _ => 0
  M := M
  M' := fun _ => A
  K := fun _ => {A}
  Abar := A
  rad := ![2, 2]
  m := ![1 / 2, 1 / 2]
  g := 0
  d := d
  w := 0
  L := 1
  C := 1
  B := 1
  δ := 0
  η := 0
  μ := 0

/-- The second piece. -/
def piece1 : Piece (Fin 2) (Fin 2) :=
  { piece0 with rad := ![4, 4], m := ![5 / 2, 3 / 2], L := M 1, δ := ![1 / 2, 1], μ := 1 }

/-- The piece of the knot at the end of the horizon. -/
def piece2 : Piece (Fin 2) (Fin 2) :=
  { piece1 with L := M 1 * M 1, δ := ![2, 2], μ := 2 }

/-- The pieces of the horizon. -/
def seg (k : ℕ) : Piece (Fin 2) (Fin 2) :=
  if k = 0 then piece0 else if k = 1 then piece1 else piece2

theorem mulVec_two (N : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (N *ᵥ v) i = N i 0 * v 0 + N i 1 * v 1 := by
  rw [mulVec_apply_eq_sum, Fin.sum_univ_two]

theorem hasDerivAt_x (s : ℝ) (i : Fin 2) : HasDerivAt (fun t => x t i) (x' s i) s := by
  fin_cases i
  · show HasDerivAt (fun t : ℝ => t / 2 + t ^ 2 / 2) (1 / 2 + s) s
    exact (((hasDerivAt_id' s).div_const 2).fun_add
      ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by norm_num)
  · show HasDerivAt (fun t : ℝ => 1 / 2 + t) 1 s
    exact (hasDerivAt_id' s).const_add (1 / 2)

theorem solves (t : ℝ) (i : Fin 2) : |x' t i - F (x t) i| ≤ 0 := by
  fin_cases i <;> simp [x', F, x]

theorem hasDerivAt_M (s : ℝ) (i k : Fin 2) : HasDerivAt (fun t => M t i k) (A i k) s := by
  fin_cases i <;> fin_cases k
  · exact hasDerivAt_const s (1 : ℝ)
  · exact hasDerivAt_id' s
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (1 : ℝ)

theorem A_mulVec_M (s : ℝ) (v : Fin 2 → ℝ) : A *ᵥ (M s *ᵥ v) = A *ᵥ v := by
  funext k
  simp only [mulVec_two]
  fin_cases k <;> simp [A, M]

/-- The certificate of a segment of the example from a bound of the image of its set. -/
theorem certificate {rad m δ : Fin 2 → ℝ} {L : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ}
    (hrad : ∀ i, 0 ≤ rad i) (hμ : ∀ i, δ i ≤ μ)
    (him : ∀ r ζ, (∀ j, |r j| ≤ ρ j) → (∀ i, |ζ i| ≤ δ i) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, |(M s *ᵥ (L *ᵥ r + ζ)) i| ≤ m i) :
    Certificate F 1 (fun _ => 0) (fun _ => 0) M (fun _ => A) (fun _ => {A}) A rad m 0 d
      L 1 1 ρ δ 0 μ where
  pos := one_pos
  rad_nonneg := hrad
  p_cont := fun _ => continuousOn_const
  p_deriv := fun s _ _ => (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt
  residual := fun s _ i => by
    fin_cases i <;> simp [F, d]
  M_zero := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [M]
  M_cont := fun i k t _ => (hasDerivAt_M t i k).continuousAt.continuousWithinAt
  M_deriv := fun s _ i k => (hasDerivAt_M s i k).hasDerivWithinAt
  jacobian := fun s _ y _ => ⟨A, Set.mem_singleton A, by
    funext i
    rw [mulVec_two]
    fin_cases i <;> simp [F, A]⟩
  jacobian_le := by
    rintro _ _ _ rfl i k
    fin_cases i <;> fin_cases k <;> simp [A]
  eta_lt := zero_lt_one
  row_le := fun i => by simp
  mu_le := by
    rw [Fin.forall_fin_two]
    constructor
    · simpa [Fin.sum_univ_two] using hμ 0
    · simpa [Fin.sum_univ_two] using hμ 1
  image_le := fun r ζ hr hζ => him r ζ hr fun i => by simpa using hζ i
  linear_le := by
    rintro r ζ - - s - _ rfl i
    rw [A_mulVec_M, sub_self, abs_zero]
    exact le_rfl

theorem bound_eq (u : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) :
    bound A (0 + d + 0) u 2 s i = ![s ^ 2 / 2, s] i := by
  rw [bound_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iter_succ, iter_zero, mulVec_two]
  fin_cases i <;> simp [A, d, Nat.factorial]

theorem certified : ∀ k < 2, (seg k).Certified F 1 ρ 2 := by
  intro k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · refine ⟨certificate (rad := ![2, 2]) (m := ![1 / 2, 1 / 2]) (δ := 0) (L := 1) (μ := 0) ?_
      (fun _ => le_rfl) ?_, by simp [seg, piece0], fun i => ?_⟩
    · rw [Fin.forall_fin_two]
      constructor <;> norm_num
    · intro r ζ hr hζ s hs
      have hz : ζ = 0 := funext fun i => abs_nonpos_iff.mp (hζ i)
      have hr0 : r 0 = 0 := abs_nonpos_iff.mp (hr 0)
      have hr1 : |r 1| ≤ 1 / 2 := hr 1
      have e0 : (M s *ᵥ r) 0 = s * r 1 := by
        rw [mulVec_two, hr0]
        simp [M]
      have e1 : (M s *ᵥ r) 1 = r 1 := by
        rw [mulVec_two, hr0]
        simp [M]
      rw [hz, add_zero, one_mulVec, Fin.forall_fin_two, e0, e1]
      refine ⟨?_, hr1⟩
      show |s * r 1| ≤ 1 / 2
      rw [abs_mul, abs_of_nonneg hs.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (abs_nonneg (r 1))]
    · show ![1 / 2, 1 / 2] i + bound A (0 + d + 0) _ 2 1 i < ![2, 2] i
      rw [bound_eq]
      fin_cases i <;> norm_num
  · refine ⟨certificate (rad := ![4, 4]) (m := ![5 / 2, 3 / 2]) (δ := ![1 / 2, 1]) (L := M 1)
      (μ := 1) ?_ ?_ ?_, by simp [seg, piece1, piece0], fun i => ?_⟩
    · rw [Fin.forall_fin_two]
      constructor <;> norm_num
    · rw [Fin.forall_fin_two]
      constructor <;> norm_num
    · intro r ζ hr hζ s hs
      have hr0 : r 0 = 0 := abs_nonpos_iff.mp (hr 0)
      have hr1 := abs_le.mp (show |r 1| ≤ 1 / 2 from hr 1)
      have hz0 := abs_le.mp (show |ζ 0| ≤ 1 / 2 from hζ 0)
      have hz1 := abs_le.mp (show |ζ 1| ≤ 1 from hζ 1)
      have e0 : (M s *ᵥ (M 1 *ᵥ r + ζ)) 0 = r 1 + ζ 0 + s * (r 1 + ζ 1) := by
        simp only [mulVec_two, Pi.add_apply, hr0]
        simp [M]
      have e1 : (M s *ᵥ (M 1 *ᵥ r + ζ)) 1 = r 1 + ζ 1 := by
        simp only [mulVec_two, Pi.add_apply, hr0]
        simp [M]
      have hu := mul_nonneg hs.1 (show 0 ≤ 3 / 2 - (r 1 + ζ 1) by linarith [hr1.2, hz1.2])
      have hl := mul_nonneg hs.1 (show 0 ≤ 3 / 2 + (r 1 + ζ 1) by linarith [hr1.1, hz1.1])
      rw [Fin.forall_fin_two, e0, e1]
      constructor
      · show |r 1 + ζ 0 + s * (r 1 + ζ 1)| ≤ 5 / 2
        rw [abs_le]
        constructor <;> linarith [hs.2, hr1.1, hr1.2, hz0.1, hz0.2]
      · show |r 1 + ζ 1| ≤ 3 / 2
        rw [abs_le]
        constructor <;> linarith [hr1.1, hr1.2, hz1.1, hz1.2]
    · show ![5 / 2, 3 / 2] i + bound A (0 + d + 0) _ 2 1 i < ![4, 4] i
      rw [bound_eq]
      fin_cases i <;> norm_num

theorem joins0 : piece0.Joins 1 ρ 2 piece1 := by
  have h2 : piece1.C * (piece0.M 1 * piece0.L - piece1.L) = 0 := by simp [piece0, piece1]
  have h3 : ∀ l, piece0.b l = 0 := fun l => by simp [Piece.b, piece0, remainderBound]
  have h4 : ∀ l, piece0.G 2 1 l + |piece0.p 1 l - piece1.p 0 l| = ![1 / 2, 1] l := fun l => by
    have hG : piece0.G 2 1 l = bound A (0 + d + 0) (piece0.rad + piece0.m) 2 1 l := rfl
    rw [hG, bound_eq]
    fin_cases l <;> simp [piece0, piece1]
  unfold Piece.Joins
  simp only [h2, h3, h4, Matrix.zero_apply, abs_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Fin.forall_fin_two]
  constructor <;> simp [Fin.sum_univ_two, piece0, piece1]

theorem joins1 : piece1.Joins 1 ρ 2 piece2 := by
  have h2 : piece2.C * (piece1.M 1 * piece1.L - piece2.L) = 0 := by
    simp [piece0, piece1, piece2]
  have h3 : ∀ l, piece1.b l = ![1 / 2, 1] l := by
    rw [Fin.forall_fin_two]
    constructor <;> simp [Piece.b, piece0, piece1, remainderBound, Fin.sum_univ_two]
  have h4 : ∀ l, piece1.G 2 1 l + |piece1.p 1 l - piece2.p 0 l| = ![1 / 2, 1] l := fun l => by
    have hG : piece1.G 2 1 l = bound A (0 + d + 0) (piece1.rad + piece1.m) 2 1 l := rfl
    rw [hG, bound_eq]
    fin_cases l <;> simp [piece0, piece1, piece2]
  unfold Piece.Joins
  simp only [h2, h3, h4, Matrix.zero_apply, abs_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.forall_fin_two]
  constructor <;> simp [Fin.sum_univ_two, piece0, piece1, piece2, M] <;> norm_num

theorem joined : ∀ k < 2, (seg k).Joins 1 ρ 2 (seg (k + 1)) := by
  intro k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact joins0
  · exact joins1

theorem inverts : (seg 2).Inverts := by
  refine ⟨zero_lt_one, fun i => ?_, ?_⟩
  · simp [seg, piece0, piece1, piece2]
  · rw [Fin.forall_fin_two]
    constructor <;> simp [Fin.sum_univ_two, seg, piece0, piece1, piece2]

/-- The claims of `chain` for the solution `x` on the two segments and at the three knots. -/
theorem enclosed :
    (∀ k : ℕ, k < 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
        |x (k * 1 + s) i - (seg k).p s i| ≤ (seg k).m i + (seg k).G 2 1 i) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ i, |(x (k * 1) - (seg k).p 0 - (seg k).L *ᵥ x 0) i| ≤ (seg k).b i := by
  have hw : ∀ k : ℕ, k < 2 → ∀ t, ∀ i, |x' t i - F (x t) i| ≤ (seg k).w i := by
    intro k hk t i
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simpa [seg, piece0, piece1] using solves t i
  have hr : ∀ j, |x 0 j| ≤ ρ j := by
    intro j
    fin_cases j <;> simp [x, ρ]
  exact chain (S := 2) certified joined inverts
    (fun i t _ => (hasDerivAt_x t i).continuousAt.continuousWithinAt)
    (fun t _ i => (hasDerivAt_x t i).hasDerivWithinAt)
    (fun k hk _ _ _ => hw k hk _) hr (fun i => by simp [seg, piece0])

/-- The bound of the first segment equals the difference that it bounds. -/
theorem attained (s : ℝ) (i : Fin 2) :
    x s i - (M s *ᵥ x 0) i = piece0.G 2 s i := by
  have hG : piece0.G 2 s i = bound A (0 + d + 0) (piece0.rad + piece0.m) 2 s i := rfl
  rw [hG, bound_eq, mulVec_two]
  fin_cases i <;> simp [x, M]
  ring

/-- The bound of the remainder at the last knot equals the remainder. -/
theorem attained_last (i : Fin 2) : x 2 i - (piece2.L *ᵥ x 0) i = piece2.b i := by
  rw [mulVec_two]
  fin_cases i <;>
    simp [x, M, piece0, piece1, piece2, Piece.b, remainderBound, Matrix.mul_apply,
      Fin.sum_univ_two]
  norm_num

namespace Cubic

/-!
For `F(u,v) = (1,3u²)`, the solution from `(c,0)` is `x c s = (s+c,(s+c)³−c³)`.
The candidate is `x 0`.  At time `s`, the Jacobian's lower left entry on the tube is
`6z` for `|z−s| ≤ 1/16`, and the corresponding entry of `M'(s)` is `6s`.  Hence the
linear residual for `|c| ≤ 1/32` is at most `3/256`.  A single set of matrices for
the whole segment cannot meet this bound.
-/

abbrev Vec := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def F (y : Vec) : Vec := ![1, 3 * y 0 ^ 2]
def x (c s : ℝ) : Vec := ![s + c, (s + c) ^ 3 - c ^ 3]
def M (s : ℝ) : Mat := Matrix.of ![![1, 0], ![3 * s ^ 2, 1]]
def jac (s : ℝ) : Mat := Matrix.of ![![0, 0], ![6 * s, 0]]
def K (s : ℝ) : Set Mat := {A | ∃ z, |z - s| ≤ 1 / 16 ∧ A = jac z}
def Abar : Mat := Matrix.of ![![0, 0], ![27 / 8, 0]]
def rad : Vec := ![1 / 16, 1 / 32]
def ρ : Vec := ![1 / 32, 0]
def m : Vec := ![1 / 32, 3 / 128]
def g : Vec := ![0, 3 / 256]

theorem hasDerivAt_x (c s : ℝ) (i : Fin 2) :
    HasDerivAt (fun t => x c t i) (F (x c s) i) s := by
  have h := (hasDerivAt_id' s).add_const c
  fin_cases i
  · exact h
  · show HasDerivAt (fun t : ℝ => (t + c) ^ 3 - c ^ 3) (3 * (s + c) ^ 2) s
    exact ((h.pow 3).sub_const (c ^ 3)).congr_deriv (by norm_num)

theorem hasDerivAt_M (s : ℝ) (i k : Fin 2) :
    HasDerivAt (fun t => M t i k) (jac s i k) s := by
  fin_cases i <;> fin_cases k
  · exact hasDerivAt_const s (1 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · show HasDerivAt (fun t : ℝ => 3 * t ^ 2) (6 * s) s
    exact ((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by norm_num; ring)
  · exact hasDerivAt_const s (1 : ℝ)

theorem certificate :
    Certificate F (1/2) (x 0) (F ∘ x 0) M jac K Abar rad m g 0 1 1 1 ρ 0 0 0 where
  pos := by norm_num
  rad_nonneg := by rw [Fin.forall_fin_two]; norm_num [rad]
  p_cont := fun i s _ => (hasDerivAt_x 0 s i).continuousAt.continuousWithinAt
  p_deriv := fun s _ i => (hasDerivAt_x 0 s i).hasDerivWithinAt
  residual := fun s _ i => by simp
  M_zero := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [M]
  M_cont := fun i k s _ => (hasDerivAt_M s i k).continuousAt.continuousWithinAt
  M_deriv := fun s _ i k => (hasDerivAt_M s i k).hasDerivWithinAt
  jacobian := by
    intro s _ y hy
    refine ⟨jac ((y 0 + s) / 2), ⟨_, ?_, rfl⟩, ?_⟩
    · have h : |y 0 - s| ≤ 1 / 16 := by simpa [x, rad] using hy 0
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
    · funext i
      rw [mulVec_two]
      fin_cases i <;> simp [F, jac, x]
      ring
  jacobian_le := by
    rintro s hs _ ⟨z, hz, rfl⟩ i k
    fin_cases i <;> fin_cases k <;> norm_num [jac, Abar]
    linarith [abs_sub_abs_le_abs_sub z s, abs_of_nonneg hs.1, hs.2]
  eta_lt := zero_lt_one
  row_le := fun i => by simp
  mu_le := fun i => by simp
  image_le := by
    intro r ζ hr hζ s hs
    have hz : ζ = 0 := by simpa [funext_iff] using hζ
    have hr0 : |r 0| ≤ 1 / 32 := hr 0
    have hr1 : r 1 = 0 := abs_nonpos_iff.mp (hr 1)
    rw [hz, add_zero, one_mulVec, Fin.forall_fin_two]
    simp only [mulVec_two, hr1]
    norm_num [M, m]
    refine ⟨hr0, ?_⟩
    have h : 3 * s ^ 2 ≤ 3 / 4 := by nlinarith [hs.1, hs.2]
    exact (mul_le_mul h hr0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  linear_le := by
    rintro r ζ hr hζ s _ _ ⟨z, hz, rfl⟩
    have h0 : ζ = 0 := by simpa [funext_iff] using hζ
    have hr0 : |r 0| ≤ 1 / 32 := hr 0
    rw [h0, add_zero, one_mulVec, Fin.forall_fin_two]
    simp only [mulVec_two]
    norm_num [jac, M, g]
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) hr0
      (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem bound_eq (w : ℝ) (i : Fin 2) :
    bound Abar (g + 0 + ![0, w]) (rad + m) 2 (1/2) i = ![0, 3 / 512 + w / 2] i := by
  rw [bound_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [iter_succ, iter_zero, mulVec_two]
  fin_cases i <;> norm_num [Abar, g, Nat.factorial]
  ring

/-- A disturbance in the second equation needs a bound only on the tube. -/
theorem disturbed {y y' : ℝ → Vec} {c w : ℝ} (hc : |c| ≤ 1 / 32) (hy : y 0 = ![c, 0])
    (hcont : ∀ i, ContinuousOn (fun t => y t i) (Icc 0 (1/2)))
    (hder : ∀ t ∈ Ico 0 (1/2), ∀ i, HasDerivWithinAt (fun u => y u i) (y' t i) (Ici t) t)
    (hw : w ∈ Icc 0 (1/512))
    (hdef : ∀ t ∈ Ico 0 (1/2), InTube rad (x 0 t) (y t) → ∀ i, |y' t i - F (y t) i| ≤ ![0, w] i)
    (s : ℝ) (hs : s ∈ Icc 0 (1/2)) :
    |y s 1 - x 0 s 1| ≤ 15 / 512 + w / 2 := by
  have hE : ∀ i, m i + bound Abar (g + 0 + ![0, w]) (rad + m) 2 (1/2) i < rad i := by
    intro i
    rw [bound_eq]
    fin_cases i <;> norm_num [m, rad]
    linarith [hw.2]
  have he := certificate.step (r := ![c, 0]) hcont hder
    (by rw [Fin.forall_fin_two]; simp [hw.1]) hdef
    (by rw [Fin.forall_fin_two]; simpa [ρ] using hc)
    (by rw [Fin.forall_fin_two]; simp [hy, x]) hE
  have h := he.1 s hs 1
  rw [bound_eq] at h
  norm_num [m] at h
  linarith

/-- The second component stays within `15/512` of the candidate for every initial offset. -/
theorem enclosed (c : ℝ) (hc : |c| ≤ 1 / 32) (s : ℝ) (hs : s ∈ Icc 0 (1/2)) :
    |x c s 1 - x 0 s 1| ≤ 15 / 512 := by
  simpa using disturbed (y := x c) (y' := F ∘ x c) (w := 0) hc (by simp [x])
    (fun i t _ => (hasDerivAt_x c t i).continuousAt.continuousWithinAt)
    (fun t _ i => (hasDerivAt_x c t i).hasDerivWithinAt)
    (by constructor <;> norm_num)
    (by intro t _ _; rw [Fin.forall_fin_two]; simp) s hs

/-- Add `(u − t)/32` to the second equation.  The tube bounds this disturbance by `1/512`.
The solution from `(c,0)` adds `t c / 32` to the second component. -/
theorem forced_enclosed (c : ℝ) (hc : |c| ≤ 1 / 32) (s : ℝ) (hs : s ∈ Icc 0 (1/2)) :
    |x c s 1 + s * (c / 32) - x 0 s 1| ≤ 31 / 1024 := by
  let y : ℝ → Vec := fun t => ![t + c, x c t 1 + t * (c / 32)]
  let drift : ℝ → Vec → Vec := fun t z => ![1, 3 * z 0 ^ 2 + (z 0 - t) / 32]
  have der (t : ℝ) (i : Fin 2) : HasDerivAt (fun u => y u i) (drift t (y t) i) t := by
    fin_cases i
    · exact (hasDerivAt_id' t).add_const c
    · have h := (hasDerivAt_x c t 1).fun_add ((hasDerivAt_id' t).mul_const (c / 32))
      exact h.congr_deriv (by simp [y, drift, F, x])
  have hw (t : ℝ) (z : Vec) (hz : InTube rad (x 0 t) z) (i : Fin 2) :
      |drift t z i - F z i| ≤ ![0, 1/512] i := by
    have h : |z 0 - t| ≤ 1 / 16 := by simpa [rad, x] using hz 0
    fin_cases i <;> norm_num [F, drift, abs_div]
    linarith
  have h := disturbed (y := y) (y' := fun t => drift t (y t)) (w := 1/512) hc (by simp [y, x])
    (fun i t _ => (der t i).continuousAt.continuousWithinAt)
    (fun t _ i => (der t i).hasDerivWithinAt) (by constructor <;> norm_num)
    (fun t _ => hw t _) s hs
  norm_num [y] at h
  exact h

/-- A secant required at `1/4` violates the linear residual at zero for a fixed set. -/
theorem no_fixed_set (S : Set Mat) :
    ¬Certificate F (1/2) (x 0) (F ∘ x 0) M jac (fun _ => S) Abar rad m g 0 1 1 1 ρ 0 0 0 := by
  intro h
  let y : Vec := ![9 / 32, 1 / 64]
  have hy : InTube rad (x 0 (1/4)) y := by
    rw [InTube, Fin.forall_fin_two]
    norm_num [x, rad, y]
  obtain ⟨A, hA, hsec⟩ := h.jacobian (1/4) (by constructor <;> norm_num) y hy
  have hrow := congrFun hsec 1
  norm_num [F, y, x, mulVec_two] at hrow
  have ha : A 1 0 = 51 / 32 := by linarith
  have hlin := h.linear_le ρ 0 (by rw [Fin.forall_fin_two]; norm_num [ρ]) (by simp)
    0 (by constructor <;> norm_num) A hA 1
  norm_num [mulVec_two, M, jac, ρ, g, ha] at hlin

end Cubic

end

end Library.Numerics.Flow.Example
