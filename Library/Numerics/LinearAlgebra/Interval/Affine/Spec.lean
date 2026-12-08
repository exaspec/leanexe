module

public import Library.Numerics.LinearAlgebra.Interval.Spec
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
The real specification of interval affine maps.  An array `W` of `m n` binary64 words stores the
matrix `mat m n W` by rows, and `vec` of the interval family reads the bias and the ends of the
box.  Appendix C.2 of Hsiang, George, and Anandkumar (arXiv:2611.09038v1) bounds `y = W z + b` over
`l ≤ z ≤ u` by `W⁺ l + W⁻ u + b` from below and `W⁺ u + W⁻ l + b` from above, with
`W⁺ = max(W, 0)` and `W⁻ = min(W, 0)` entrywise: `affLower` and `affUpper`.  For each coordinate the
range of `(W z + b)ᵢ` over the box is exactly the interval between them (`image_affine_coord`), and
the box of these ranges contains `W z + b` for every `z` at once (`affine_mem_box`).  Since `W` and
`b` are constant, the derivative of `t ↦ W z(t) + b` is `W z'(t)`, the same map without the bias
(`hasDerivAt_affine`), and so is each higher derivative wherever that derivative of `z` exists
(`iteratedDeriv_affine_near`), where the lower derivatives are differentiable everywhere
(`iteratedDeriv_affine_of_differentiable`), or at a point of class `C^k` (`iteratedDeriv_affine`).
-/

namespace Library.Numerics.LinearAlgebra.Interval.Affine

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval
open scoped Matrix

/-- The matrix of `m` rows and `n` columns that `W` stores by rows. -/
noncomputable def mat (m n : ℕ) (W : Array Float) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => value W[i.val * n + j.val]!.toBits

/-- The positive part `W⁺ = max(W, 0)`, entrywise. -/
noncomputable def posPart {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  W.map fun a => max a 0

/-- The negative part `W⁻ = min(W, 0)`, entrywise. -/
noncomputable def negPart {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  W.map fun a => min a 0

/-- The lower bound `W⁺ l + W⁻ u + b` of `W z + b` over the box `l ≤ z ≤ u`. -/
noncomputable def affLower {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) : Fin m → ℝ :=
  posPart W *ᵥ l + negPart W *ᵥ u + b

/-- The upper bound `W⁺ u + W⁻ l + b` of `W z + b` over the box `l ≤ z ≤ u`. -/
noncomputable def affUpper {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) : Fin m → ℝ :=
  posPart W *ᵥ u + negPart W *ᵥ l + b

/-- Valid input of the matrix-vector map: `m` and `n` below `2^32`, `W` of `m n` finite elements,
and `lo` and `hi` of `n` finite elements with the value of `lo[j]` at most that of `hi[j]`. -/
def ValidMatVec (W lo hi : Array Float) (m n : ℕ) : Prop :=
  m < 2 ^ 32 ∧ n < 2 ^ 32 ∧ W.size = m * n ∧ lo.size = n ∧ hi.size = n ∧
    (∀ k < m * n, Finite W[k]!.toBits) ∧
    ∀ j < n, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ value lo[j]!.toBits ≤ value hi[j]!.toBits

/-- Valid input of the affine map: `ValidMatVec` with a bias of `m` finite elements. -/
def ValidAffine (W b lo hi : Array Float) (m n : ℕ) : Prop :=
  ValidMatVec W lo hi m n ∧ b.size = m ∧ ∀ i < m, Finite b[i]!.toBits

/-- The values of input `k` of a batch whose inputs of `n` elements each are stored one after
another: elements `k n` to `k n + n - 1` of `xs`. -/
noncomputable def slice (n k : ℕ) (xs : Array Float) : Fin n → ℝ :=
  fun j => value xs[k * n + j.val]!.toBits

/-- Valid input of the batched affine map: `m`, `n`, and the number `s` of inputs below `2^32`,
`W` of `m n` finite elements, `b` of `m`, and `lo` and `hi` of `s n` finite elements with the value
of `lo[j]` at most that of `hi[j]`. -/
def ValidBatch (W b lo hi : Array Float) (m n s : ℕ) : Prop :=
  m < 2 ^ 32 ∧ n < 2 ^ 32 ∧ s < 2 ^ 32 ∧ W.size = m * n ∧ b.size = m ∧ lo.size = s * n ∧
    hi.size = s * n ∧ (∀ k < m * n, Finite W[k]!.toBits) ∧ (∀ i < m, Finite b[i]!.toBits) ∧
    ∀ j < s * n, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ value lo[j]!.toBits ≤ value hi[j]!.toBits

/-! ### The exact ranges -/

theorem sel_parts (w l u : ℝ) :
    w * (if 0 ≤ w then l else u) = max w 0 * l + min w 0 * u ∧
      w * (if 0 ≤ w then u else l) = max w 0 * u + min w 0 * l := by
  split_ifs with h
  · simp [max_eq_left h, min_eq_right h]
  · have h' : w ≤ 0 := le_of_lt (not_le.mp h)
    simp [max_eq_right h', min_eq_left h']

/-- Row `i` of `affLower` is the `lowerEnd` of the interval family for row `i` of `W`, plus
`bᵢ`. -/
theorem affLower_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (i : Fin m) : affLower W b l u i = lowerEnd (W i) l u + b i := by
  simp only [affLower, posPart, negPart, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    lowerEnd, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (sel_parts (W i j) (l j) (u j)).1.symm

theorem affUpper_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (i : Fin m) : affUpper W b l u i = upperEnd (W i) l u + b i := by
  simp only [affUpper, posPart, negPart, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    upperEnd, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (sel_parts (W i j) (l j) (u j)).2.symm

/-- **The exact range of each coordinate.**  For `l ≤ u`, the values of `(W z + b)ᵢ` over the box
`l ≤ z ≤ u` form the interval from `(W⁺ l + W⁻ u + b)ᵢ` to `(W⁺ u + W⁻ l + b)ᵢ`. -/
theorem image_affine_coord {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {l u : Fin n → ℝ} (h : l ≤ u) (i : Fin m) :
    (fun z => (W *ᵥ z + b) i) '' Set.Icc l u =
      Set.Icc (affLower W b l u i) (affUpper W b l u i) := by
  have e : (fun z => (W *ᵥ z + b) i) = (fun t => t + b i) ∘ fun z => W i ⬝ᵥ z := rfl
  rw [e, Set.image_comp, image_dot_box (W i) l u h, Set.image_add_const_Icc, affLower_apply,
    affUpper_apply]

/-- **All coordinates at once.**  For every `z` of the box, `W z + b` lies in the box of the
coordinate ranges. -/
theorem affine_mem_box {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {l u z : Fin n → ℝ} (hz : z ∈ Set.Icc l u) :
    W *ᵥ z + b ∈ Set.Icc (affLower W b l u) (affUpper W b l u) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [affLower_apply]
    have := lowerEnd_le (w := W i) hz
    show _ ≤ W i ⬝ᵥ z + b i
    linarith
  · rw [affUpper_apply]
    have := le_upperEnd (w := W i) hz
    show W i ⬝ᵥ z + b i ≤ _
    linarith

/-! ### Derivatives under a constant affine map -/

/-- The matrix as a continuous linear map. -/
noncomputable def mulVecL {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)

theorem mulVecL_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    mulVecL W v = W *ᵥ v := rfl

/-- **The first derivative.**  If `z` has derivative `z'` at `x`, then `t ↦ W z(t) + b` has
derivative `W z'` at `x`, which does not depend on the bias. -/
theorem hasDerivAt_affine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {x : ℝ} (h : HasDerivAt z z' x) :
    HasDerivAt (fun t => W *ᵥ z t + b) (W *ᵥ z') x :=
  ((mulVecL W).hasFDerivAt.comp_hasDerivAt x h).add_const b

/-- **Higher derivatives.**  For `k ≥ 1` and `z` of class `C^k` near `x`, the `k`-th derivative
of `t ↦ W z(t) + b` at `x` is `W` applied to the `k`-th derivative of `z`. -/
theorem iteratedDeriv_affine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {z : ℝ → Fin n → ℝ} {x : ℝ} {k : ℕ} (hk : 0 < k) (hz : ContDiffAt ℝ k z x) :
    iteratedDeriv k (fun t => W *ᵥ z t + b) x = W *ᵥ iteratedDeriv k z x := by
  have e : (fun t => W *ᵥ z t + b) = fun t => b + (mulVecL W ∘ z) t := by
    funext t
    rw [add_comm]
    rfl
  rw [e, iteratedDeriv_const_add hk, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (mulVecL W).iteratedFDeriv_comp_left hz le_rfl]
  rfl

/-- **Higher derivatives where they exist.**  If `z` and its derivatives of orders below `k` are
differentiable everywhere, then for `k ≥ 1` the `k`-th derivative of `t ↦ W z(t) + b` is
`t ↦ W z⁽ᵏ⁾(t)`.  No continuity of the `k`-th derivative is needed. -/
theorem iteratedDeriv_affine_of_differentiable {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {z : ℝ → Fin n → ℝ} {k : ℕ} (hk : 0 < k)
    (hz : ∀ j < k, Differentiable ℝ (iteratedDeriv j z)) :
    iteratedDeriv k (fun t => W *ᵥ z t + b) = fun t => W *ᵥ iteratedDeriv k z t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [iteratedDeriv_succ]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [iteratedDeriv_zero]
      funext t
      have hd := (hz 0 (by omega) t).hasDerivAt
      rw [iteratedDeriv_zero] at hd
      rw [(hasDerivAt_affine W b hd).deriv, iteratedDeriv_one]
    · rw [ih h0 fun j hj => hz j (by omega)]
      funext t
      have hd := hasDerivAt_affine W 0 (hz k (by omega) t).hasDerivAt
      simp only [add_zero] at hd
      rw [hd.deriv, iteratedDeriv_succ]

/-- The derivatives of orders `1` to `j` of `t ↦ W z(t) + b` agree near `x` with `W` applied to
those of `z`, when the derivatives of `z` below order `j` are differentiable near `x`. -/
theorem iteratedDeriv_affine_eventually {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {z : ℝ → Fin n → ℝ} {x : ℝ} {j : ℕ} (hj : 0 < j)
    (hz : ∀ i < j, ∀ᶠ t in nhds x, DifferentiableAt ℝ (iteratedDeriv i z) t) :
    iteratedDeriv j (fun t => W *ᵥ z t + b) =ᶠ[nhds x] fun t => W *ᵥ iteratedDeriv j z t := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      filter_upwards [hz 0 (by omega)] with t ht
      rw [iteratedDeriv_zero] at ht
      rw [iteratedDeriv_one, iteratedDeriv_one, (hasDerivAt_affine W b ht.hasDerivAt).deriv]
    · have hev := (ih h0 fun i hi => hz i (by omega)).eventuallyEq_nhds
      filter_upwards [hev, hz j (by omega)] with t ht hd
      rw [iteratedDeriv_succ, ht.deriv_eq, iteratedDeriv_succ]
      have := hasDerivAt_affine W 0 hd.hasDerivAt
      simp only [add_zero] at this
      exact this.deriv

/-- **Higher derivatives near a point.**  For `k ≥ 1`, if the derivatives of `z` of orders below
`k - 1` are differentiable near `x` and the derivative of order `k - 1` is differentiable at `x`,
the `k`-th derivative of `t ↦ W z(t) + b` at `x` is `W z⁽ᵏ⁾(x)`.  These are the conditions under
which `z⁽ᵏ⁾(x)` exists, and `hasDerivAt_iteratedDeriv_affine` states that the derivative of the
map exists there. -/
theorem iteratedDeriv_affine_near {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {z : ℝ → Fin n → ℝ} {x : ℝ} {k : ℕ} (hk : 0 < k)
    (hz : ∀ j < k - 1, ∀ᶠ t in nhds x, DifferentiableAt ℝ (iteratedDeriv j z) t)
    (hx : DifferentiableAt ℝ (iteratedDeriv (k - 1) z) x) :
    iteratedDeriv k (fun t => W *ᵥ z t + b) x = W *ᵥ iteratedDeriv k z x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz hx
  rw [iteratedDeriv_succ, iteratedDeriv_succ]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    simp only [iteratedDeriv_zero] at hx ⊢
    exact (hasDerivAt_affine W b hx.hasDerivAt).deriv
  · rw [(iteratedDeriv_affine_eventually W b h0 hz).deriv_eq]
    have := hasDerivAt_affine W 0 hx.hasDerivAt
    simp only [add_zero] at this
    exact this.deriv

/-- **Existence of a higher derivative.**  Under the hypotheses of `iteratedDeriv_affine_near`, the
derivative of order `k - 1` of `t ↦ W z(t) + b` has derivative `W z⁽ᵏ⁾(x)` at `x`. -/
theorem hasDerivAt_iteratedDeriv_affine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {z : ℝ → Fin n → ℝ} {x : ℝ} {k : ℕ} (hk : 0 < k)
    (hz : ∀ j < k - 1, ∀ᶠ t in nhds x, DifferentiableAt ℝ (iteratedDeriv j z) t)
    (hx : DifferentiableAt ℝ (iteratedDeriv (k - 1) z) x) :
    HasDerivAt (iteratedDeriv (k - 1) fun t => W *ᵥ z t + b) (W *ᵥ iteratedDeriv k z x) x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz hx ⊢
  rw [iteratedDeriv_succ]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    simp only [iteratedDeriv_zero] at hx ⊢
    exact hasDerivAt_affine W b hx.hasDerivAt
  · have := hasDerivAt_affine W 0 hx.hasDerivAt
    simp only [add_zero] at this
    exact this.congr_of_eventuallyEq (iteratedDeriv_affine_eventually W b h0 hz)

/-- **Bounds of a higher derivative.**  Under the hypotheses of `iteratedDeriv_affine_near`,
bounds `dl ≤ z⁽ᵏ⁾(x) ≤ du` give the bounds of the map without bias on the `k`-th derivative of
`t ↦ W z(t) + b` at `x`. -/
theorem iteratedDeriv_affine_mem {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {z : ℝ → Fin n → ℝ} {x : ℝ} {k : ℕ} (hk : 0 < k)
    (hz : ∀ j < k - 1, ∀ᶠ t in nhds x, DifferentiableAt ℝ (iteratedDeriv j z) t)
    (hx : DifferentiableAt ℝ (iteratedDeriv (k - 1) z) x)
    {dl du : Fin n → ℝ} (hd : iteratedDeriv k z x ∈ Set.Icc dl du) :
    iteratedDeriv k (fun t => W *ᵥ z t + b) x ∈ Set.Icc (affLower W 0 dl du) (affUpper W 0 dl du) := by
  rw [iteratedDeriv_affine_near W b hk hz hx, ← add_zero (W *ᵥ iteratedDeriv k z x)]
  exact affine_mem_box W 0 hd

/-- **Bounds of a derivative.**  If `z` has derivative `z'` at `x` and `z'` lies in the box
`dl ≤ z' ≤ du`, the derivative of `t ↦ W z(t) + b` lies in the box of the map without bias,
`W⁺ dl + W⁻ du ≤ (W z + b)' ≤ W⁺ du + W⁻ dl`. -/
theorem deriv_affine_mem {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {z : ℝ → Fin n → ℝ} {z' dl du : Fin n → ℝ} {x : ℝ} (h : HasDerivAt z z' x)
    (hd : z' ∈ Set.Icc dl du) :
    deriv (fun t => W *ᵥ z t + b) x ∈ Set.Icc (affLower W 0 dl du) (affUpper W 0 dl du) := by
  rw [(hasDerivAt_affine W b h).deriv, ← add_zero (W *ᵥ z')]
  exact affine_mem_box W 0 hd

end Library.Numerics.LinearAlgebra.Interval.Affine
