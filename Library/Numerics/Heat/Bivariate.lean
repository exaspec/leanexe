module

public import Library.Numerics.Heat.Spec
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

@[expose] public section

/-!
Polynomials in two variables with a coefficient function, `bsum c m n x t = Σ_{i<m} Σ_{j<n}
c i j x^i t^j`, and their derivatives.  When `c` vanishes outside the first `m` rows and `n`
columns (`Supp c m n`), the derivative in `t` is `bsum (dT c)` and the derivative in `x` is
`bsum (dX c)`, with the shifted coefficients `(j + 1) c_{i,j+1}` and `(i + 1) c_{i+1,j}`, so the
polynomial is `Regular` on every rectangle and its residual is a polynomial with the coefficients
`(j + 1) v_{i,j+1} - κ (i + 1)(i + 2) v_{i+2,j} - f_{ij}`.
-/

namespace Library.Numerics.Heat

open CodeLib.IEEE64 (value Finite)
open Set

/-- `Σ_{i<m} Σ_{j<n} c i j x^i t^j`. -/
noncomputable def bsum (c : ℕ → ℕ → ℝ) (m n : ℕ) (x t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, c i j * x ^ i * t ^ j

/-- The coefficients of the derivative in `t`. -/
noncomputable def dT (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun i j => ((j : ℝ) + 1) * c i (j + 1)

/-- The coefficients of the derivative in `x`. -/
noncomputable def dX (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun i j => ((i : ℝ) + 1) * c (i + 1) j

/-- `c` vanishes outside the first `m` rows and `n` columns. -/
def Supp (c : ℕ → ℕ → ℝ) (m n : ℕ) : Prop := ∀ i j, m ≤ i ∨ n ≤ j → c i j = 0

theorem Supp.dT {c : ℕ → ℕ → ℝ} {m n : ℕ} (h : Supp c m n) : Supp (dT c) m n := fun i j hij => by
  unfold Heat.dT
  rw [h i (j + 1) (by omega), mul_zero]

theorem Supp.dX {c : ℕ → ℕ → ℝ} {m n : ℕ} (h : Supp c m n) : Supp (dX c) m n := fun i j hij => by
  unfold Heat.dX
  rw [h (i + 1) j (by omega), mul_zero]

/-- `Σ_{j<n} a_j j t^(j-1) = Σ_{j<n} (j + 1) a_{j+1} t^j` when `a_n = 0`. -/
theorem sum_deriv_shift (a : ℕ → ℝ) (n : ℕ) (t : ℝ) (h : a n = 0) :
    ∑ j ∈ Finset.range n, a j * ((j : ℝ) * t ^ (j - 1)) =
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * a (j + 1) * t ^ j := by
  have h1 := Finset.sum_range_succ (fun j => a j * ((j : ℝ) * t ^ (j - 1))) n
  have h2 := Finset.sum_range_succ' (fun j => a j * ((j : ℝ) * t ^ (j - 1))) n
  rw [h, zero_mul, add_zero] at h1
  rw [← h1, h2]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem hasDerivAt_bsum_t (c : ℕ → ℕ → ℝ) (m n : ℕ) (x t : ℝ) (hc : Supp c m n) :
    HasDerivAt (fun s => bsum c m n x s) (bsum (dT c) m n x t) t := by
  have h : HasDerivAt (fun s => bsum c m n x s)
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, c i j * x ^ i * ((j : ℝ) * t ^ (j - 1))) t := by
    unfold bsum
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_pow j t).const_mul (c i j * x ^ i)
  refine h.congr_deriv ?_
  unfold bsum dT
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_deriv_shift (fun j => c i j * x ^ i) n t (by rw [hc i n (Or.inr le_rfl), zero_mul])]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem hasDerivAt_bsum_x (c : ℕ → ℕ → ℝ) (m n : ℕ) (x t : ℝ) (hc : Supp c m n) :
    HasDerivAt (fun y => bsum c m n y t) (bsum (dX c) m n x t) x := by
  have h : HasDerivAt (fun y => bsum c m n y t)
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, c i j * ((i : ℝ) * x ^ (i - 1)) * t ^ j) x := by
    unfold bsum
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hasDerivAt_pow i x).const_mul (c i j)).mul_const (t ^ j)
  refine h.congr_deriv ?_
  have e : ∀ i, ∑ j ∈ Finset.range n, c i j * ((i : ℝ) * x ^ (i - 1)) * t ^ j =
      (∑ j ∈ Finset.range n, c i j * t ^ j) * ((i : ℝ) * x ^ (i - 1)) := fun i => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [sum_deriv_shift (fun i => ∑ j ∈ Finset.range n, c i j * t ^ j) m x
    (Finset.sum_eq_zero fun j _ => by rw [hc m j (Or.inl le_rfl), zero_mul])]
  unfold bsum dX
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem continuous_bsum (c : ℕ → ℕ → ℝ) (m n : ℕ) :
    Continuous (fun p : ℝ × ℝ => bsum c m n p.1 p.2) := by
  unfold bsum
  fun_prop

/-- A polynomial with coefficients in the first `m` rows and `n` columns is regular on every
rectangle, with the derivatives `bsum (dT c)`, `bsum (dX c)`, and `bsum (dX (dX c))`. -/
theorem regular_bsum {c : ℕ → ℕ → ℝ} {m n : ℕ} (hc : Supp c m n) (L T : ℝ) :
    Regular L T (bsum c m n) (bsum (dT c) m n) (bsum (dX c) m n) (bsum (dX (dX c)) m n) where
  cont := (continuous_bsum c m n).continuousOn
  dt x _ t _ := hasDerivAt_bsum_t c m n x t hc
  dx x _ t _ := hasDerivAt_bsum_x c m n x t hc
  dxx x _ t _ := hasDerivAt_bsum_x (dX c) m n x t hc.dX

theorem bsum_sub (a b : ℕ → ℕ → ℝ) (m n : ℕ) (x t : ℝ) :
    bsum (fun i j => a i j - b i j) m n x t = bsum a m n x t - bsum b m n x t := by
  unfold bsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem bsum_const_mul (k : ℝ) (a : ℕ → ℕ → ℝ) (m n : ℕ) (x t : ℝ) :
    bsum (fun i j => k * a i j) m n x t = k * bsum a m n x t := by
  unfold bsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Arrays of coefficients -/

/-- The coefficient of `x^i t^j` of the array `c`: the value of `c[i n + j]` for `i < m` and
`j < n`, and 0 otherwise. -/
noncomputable def coefOf (m n : ℕ) (c : Array Float) (i j : ℕ) : ℝ :=
  if i < m ∧ j < n then value c[i * n + j]!.toBits else 0

theorem supp_coefOf (m n : ℕ) (c : Array Float) : Supp (coefOf m n c) m n := fun i j h => by
  unfold coefOf
  rw [ite_eq_right (by omega)]

theorem bpoly_eq (m n : ℕ) (c : Array Float) (x t : ℝ) :
    bpoly m n c x t = bsum (coefOf m n c) m n x t := by
  unfold bpoly bsum coefOf
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_left ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩]

theorem bpoly_fun (m n : ℕ) (c : Array Float) : bpoly m n c = bsum (coefOf m n c) m n :=
  funext fun x => funext fun t => bpoly_eq m n c x t

/-- The residual's coefficients: `(j + 1) v_{i,j+1} - κ (i + 1)(i + 2) v_{i+2,j} - f_{ij}`. -/
noncomputable def residualCoefs (κ : ℝ) (m n : ℕ) (v f : Array Float) : ℕ → ℕ → ℝ :=
  fun i j => dT (coefOf m n v) i j - κ * dX (dX (coefOf m n v)) i j - coefOf m n f i j

theorem residual_eq (κ : ℝ) (m n : ℕ) (v f : Array Float) (x t : ℝ) :
    residual κ m n v f x t = bsum (residualCoefs κ m n v f) m n x t := by
  have hs := supp_coefOf m n v
  have ht : deriv (fun s => bpoly m n v x s) t = bsum (dT (coefOf m n v)) m n x t := by
    rw [bpoly_fun]
    exact (hasDerivAt_bsum_t _ m n x t hs).deriv
  have hx : (fun y => deriv (fun z => bpoly m n v z t) y) =
      fun y => bsum (dX (coefOf m n v)) m n y t := by
    funext y
    rw [bpoly_fun]
    exact (hasDerivAt_bsum_x _ m n y t hs).deriv
  have hxx : deriv (fun y => bsum (dX (coefOf m n v)) m n y t) x =
      bsum (dX (dX (coefOf m n v))) m n x t :=
    (hasDerivAt_bsum_x _ m n x t hs.dX).deriv
  unfold residual residualCoefs
  rw [ht, hx, hxx, bpoly_eq m n f, bsum_sub, bsum_sub, bsum_const_mul]

/-- The coefficients of `v - g`. -/
noncomputable def gapCoefs (m n : ℕ) (v g : Array Float) : ℕ → ℕ → ℝ :=
  fun i j => coefOf m n v i j - coefOf m n g i j

theorem gap_eq (m n : ℕ) (v g : Array Float) (x t : ℝ) :
    bpoly m n v x t - bpoly m n g x t = bsum (gapCoefs m n v g) m n x t := by
  unfold gapCoefs
  rw [bsum_sub, bpoly_eq, bpoly_eq]

/-- The polynomial of an array is regular on every rectangle. -/
theorem regular_bpoly (m n : ℕ) (c : Array Float) (L T : ℝ) :
    Regular L T (bpoly m n c) (bsum (dT (coefOf m n c)) m n) (bsum (dX (coefOf m n c)) m n)
      (bsum (dX (dX (coefOf m n c))) m n) := by
  rw [bpoly_fun]
  exact regular_bsum (supp_coefOf m n c) L T

/-- The residual of the regular form of `v` is `residual`. -/
theorem residual_of_regular (κ : ℝ) (m n : ℕ) (v f : Array Float) (x t : ℝ) :
    bsum (dT (coefOf m n v)) m n x t - κ * bsum (dX (dX (coefOf m n v))) m n x t -
      bpoly m n f x t = residual κ m n v f x t := by
  rw [residual_eq, bpoly_eq]
  unfold residualCoefs
  rw [bsum_sub, bsum_sub, bsum_const_mul]

end Library.Numerics.Heat
