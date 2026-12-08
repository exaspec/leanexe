module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Spec

@[expose] public section

/-!
The real specification of the product of two interval matrices.  The ends `Alo` and `Ahi` of
`m k` binary64 words store the matrices `LA = mat m k Alo` and `UA = mat m k Ahi` by rows, and the
ends `Blo` and `Bhi` of `k p` words store `LB` and `UB`.  The admissible pairs are the real
matrices `X` and `Y` with `LA ≤ X ≤ UA` and `LB ≤ Y ≤ UB` entrywise.  Entry `(i, j)` of `X Y` is
`Σₜ Xᵢₜ Yₜⱼ`, whose terms vary independently over the products of two intervals, so its range has
the hull from `hullLower` to `hullUpper`, the sums over `t` of the least and the greatest of the
four products of the ends (`hull_mem`, `hull_lower_attained`, `hull_upper_attained`).

With the midpoints `μ = (L + U) / 2` and radii `ρ = (U - L) / 2` of the inputs, the
midpoint-radius product is `⟨μA μB, Γ⟩` with `Γ = |μA| ρB + ρA (|μB| + ρB)` (`mrRad`), the form of
Rump's *Fast Interval Matrix Multiplication*, equation (4.15).  Every entry of `X Y` lies within
`Γᵢⱼ` of `(μA μB)ᵢⱼ` (`mr_contains`), so `⟨μA μB, Γ⟩` contains the hull (`mr_hull`), and `Γᵢⱼ` is
at most 3/2 of the radius of the hull (`mrRad_le_hull`), the bound of Rump's *Fast and parallel
interval arithmetic*.  `mrTerm_iso` states that the radius of the product does not decrease when
the input intervals grow, so a bound for a computed midpoint and radius that contain an input
interval also holds for the exact ones.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval.Affine (mat)
open scoped Matrix

/-- Valid input of the product: `m`, `k`, and `p` below `2^32`, `Alo` and `Ahi` of `m k` finite
elements with `Alo[e] ≤ Ahi[e]`, and `Blo` and `Bhi` of `k p` finite elements with
`Blo[e] ≤ Bhi[e]`, in value. -/
def ValidMR (Alo Ahi Blo Bhi : Array Float) (m k p : ℕ) : Prop :=
  m < 2 ^ 32 ∧ k < 2 ^ 32 ∧ p < 2 ^ 32 ∧ Alo.size = m * k ∧ Ahi.size = m * k ∧
    Blo.size = k * p ∧ Bhi.size = k * p ∧
    (∀ e < m * k, Finite Alo[e]!.toBits ∧ Finite Ahi[e]!.toBits ∧
      value Alo[e]!.toBits ≤ value Ahi[e]!.toBits) ∧
    ∀ e < k * p, Finite Blo[e]!.toBits ∧ Finite Bhi[e]!.toBits ∧
      value Blo[e]!.toBits ≤ value Bhi[e]!.toBits

/-- The order of the midpoint sum: the products of the midpoints `l * 0.5 + u * 0.5` of row `i` of
`[Alo, Ahi]` and column `j` of `[Blo, Bhi]`, each operation rounded to nearest in binary64, added
left to right over `t` from `0.0`. -/
def midFold (Alo Ahi Blo Bhi : Array Float) (k p i j : ℕ) : Float :=
  (List.range k).foldl (fun acc t => acc + (Alo[i * k + t]! * 0.5 + Ahi[i * k + t]! * 0.5) *
    (Blo[t * p + j]! * 0.5 + Bhi[t * p + j]! * 0.5)) 0.0

/-! ### The hull of the product -/

/-- The least of the four products of the ends of `[a₁, a₂]` and `[b₁, b₂]`. -/
noncomputable def cornerMin (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂))

/-- The greatest of the four products of the ends of `[a₁, a₂]` and `[b₁, b₂]`. -/
noncomputable def cornerMax (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂))

/-- The lower end of the hull of `X Y` over the admissible pairs. -/
noncomputable def hullLower {m k p : ℕ} (LA UA : Matrix (Fin m) (Fin k) ℝ)
    (LB UB : Matrix (Fin k) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j => ∑ t, cornerMin (LA i t) (UA i t) (LB t j) (UB t j)

/-- The upper end of the hull of `X Y` over the admissible pairs. -/
noncomputable def hullUpper {m k p : ℕ} (LA UA : Matrix (Fin m) (Fin k) ℝ)
    (LB UB : Matrix (Fin k) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j => ∑ t, cornerMax (LA i t) (UA i t) (LB t j) (UB t j)

theorem mul_between {a₁ a₂ x : ℝ} (y : ℝ) (h₁ : a₁ ≤ x) (h₂ : x ≤ a₂) :
    min (a₁ * y) (a₂ * y) ≤ x * y ∧ x * y ≤ max (a₁ * y) (a₂ * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h₁ hy),
      (mul_le_mul_of_nonneg_right h₂ hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h₂ hy),
      (mul_le_mul_of_nonpos_right h₁ hy).trans (le_max_left _ _)⟩

/-- A product of two points of `[a₁, a₂]` and `[b₁, b₂]` lies between the least and the greatest
product of their ends. -/
theorem corner_le {a₁ a₂ b₁ b₂ x y : ℝ} (ha₁ : a₁ ≤ x) (ha₂ : x ≤ a₂) (hb₁ : b₁ ≤ y)
    (hb₂ : y ≤ b₂) : cornerMin a₁ a₂ b₁ b₂ ≤ x * y ∧ x * y ≤ cornerMax a₁ a₂ b₁ b₂ := by
  obtain ⟨l, u⟩ := mul_between y ha₁ ha₂
  have e (a : ℝ) : min (a * b₁) (a * b₂) ≤ a * y ∧ a * y ≤ max (a * b₁) (a * b₂) := by
    have := mul_between a hb₁ hb₂
    simp only [mul_comm _ a] at this
    exact this
  obtain ⟨l₁, u₁⟩ := e a₁
  obtain ⟨l₂, u₂⟩ := e a₂
  exact ⟨(min_le_min l₁ l₂).trans l, u.trans (max_le_max u₁ u₂)⟩

/-- **The hull contains every entry.**  For every admissible pair, every entry of `X Y` lies
between the entries of `hullLower` and `hullUpper`. -/
theorem hull_mem {m k p : ℕ} {LA UA X : Matrix (Fin m) (Fin k) ℝ}
    {LB UB Y : Matrix (Fin k) (Fin p) ℝ} (hX : ∀ i t, LA i t ≤ X i t ∧ X i t ≤ UA i t)
    (hY : ∀ t j, LB t j ≤ Y t j ∧ Y t j ≤ UB t j) (i : Fin m) (j : Fin p) :
    hullLower LA UA LB UB i j ≤ (X * Y) i j ∧ (X * Y) i j ≤ hullUpper LA UA LB UB i j := by
  simp only [hullLower, hullUpper, Matrix.of_apply, Matrix.mul_apply]
  exact ⟨Finset.sum_le_sum fun t _ => (corner_le (hX i t).1 (hX i t).2 (hY t j).1 (hY t j).2).1,
    Finset.sum_le_sum fun t _ => (corner_le (hX i t).1 (hX i t).2 (hY t j).1 (hY t j).2).2⟩

theorem cornerMin_attained (a₁ a₂ b₁ b₂ : ℝ) :
    ∃ x y, (x = a₁ ∨ x = a₂) ∧ (y = b₁ ∨ y = b₂) ∧ x * y = cornerMin a₁ a₂ b₁ b₂ := by
  unfold cornerMin
  rcases min_choice (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) with h | h <;> rw [h]
  · rcases min_choice (a₁ * b₁) (a₁ * b₂) with h' | h' <;> rw [h']
    · exact ⟨a₁, b₁, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨a₁, b₂, Or.inl rfl, Or.inr rfl, rfl⟩
  · rcases min_choice (a₂ * b₁) (a₂ * b₂) with h' | h' <;> rw [h']
    · exact ⟨a₂, b₁, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact ⟨a₂, b₂, Or.inr rfl, Or.inr rfl, rfl⟩

theorem cornerMax_attained (a₁ a₂ b₁ b₂ : ℝ) :
    ∃ x y, (x = a₁ ∨ x = a₂) ∧ (y = b₁ ∨ y = b₂) ∧ x * y = cornerMax a₁ a₂ b₁ b₂ := by
  unfold cornerMax
  rcases max_choice (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) with h | h <;> rw [h]
  · rcases max_choice (a₁ * b₁) (a₁ * b₂) with h' | h' <;> rw [h']
    · exact ⟨a₁, b₁, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨a₁, b₂, Or.inl rfl, Or.inr rfl, rfl⟩
  · rcases max_choice (a₂ * b₁) (a₂ * b₂) with h' | h' <;> rw [h']
    · exact ⟨a₂, b₁, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact ⟨a₂, b₂, Or.inr rfl, Or.inr rfl, rfl⟩

/-- An admissible pair whose entry `(i, j)` is `Σₜ xₜ yₜ`, for ends `xₜ` of row `i` of the first
box and `yₜ` of column `j` of the second. -/
theorem pair_of_ends {m k p : ℕ} {LA UA : Matrix (Fin m) (Fin k) ℝ}
    {LB UB : Matrix (Fin k) (Fin p) ℝ} (hA : ∀ i t, LA i t ≤ UA i t) (hB : ∀ t j, LB t j ≤ UB t j)
    (i : Fin m) (j : Fin p) (x y : Fin k → ℝ) (hx : ∀ t, x t = LA i t ∨ x t = UA i t)
    (hy : ∀ t, y t = LB t j ∨ y t = UB t j) :
    ∃ (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ),
      (∀ i t, LA i t ≤ X i t ∧ X i t ≤ UA i t) ∧ (∀ t j, LB t j ≤ Y t j ∧ Y t j ≤ UB t j) ∧
      (X * Y) i j = ∑ t, x t * y t := by
  classical
  refine ⟨Matrix.of fun i' t => if i' = i then x t else LA i' t,
    Matrix.of fun t j' => if j' = j then y t else LB t j', fun i' t => ?_, fun t j' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      simp only [Matrix.of_apply, ite_true]
      rcases hx t with e | e <;> rw [e]
      · exact ⟨le_rfl, hA _ t⟩
      · exact ⟨hA _ t, le_rfl⟩
    · simp only [Matrix.of_apply, h, ite_false]
      exact ⟨le_rfl, hA i' t⟩
  · by_cases h : j' = j
    · subst h
      simp only [Matrix.of_apply, ite_true]
      rcases hy t with e | e <;> rw [e]
      · exact ⟨le_rfl, hB t _⟩
      · exact ⟨hB t _, le_rfl⟩
    · simp only [Matrix.of_apply, h, ite_false]
      exact ⟨le_rfl, hB t j'⟩
  · simp [Matrix.mul_apply, Matrix.of_apply]

/-- **The lower end of the hull is attained** by an admissible pair, so no interval narrower than
the hull contains every entry. -/
theorem hull_lower_attained {m k p : ℕ} {LA UA : Matrix (Fin m) (Fin k) ℝ}
    {LB UB : Matrix (Fin k) (Fin p) ℝ} (hA : ∀ i t, LA i t ≤ UA i t) (hB : ∀ t j, LB t j ≤ UB t j)
    (i : Fin m) (j : Fin p) :
    ∃ (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ),
      (∀ i t, LA i t ≤ X i t ∧ X i t ≤ UA i t) ∧ (∀ t j, LB t j ≤ Y t j ∧ Y t j ≤ UB t j) ∧
      (X * Y) i j = hullLower LA UA LB UB i j := by
  choose x y hx hy he using fun t => cornerMin_attained (LA i t) (UA i t) (LB t j) (UB t j)
  obtain ⟨X, Y, hX, hY, e⟩ := pair_of_ends hA hB i j x y hx hy
  refine ⟨X, Y, hX, hY, ?_⟩
  rw [e]
  simp only [hullLower, Matrix.of_apply, he]

/-- **The upper end of the hull is attained** by an admissible pair. -/
theorem hull_upper_attained {m k p : ℕ} {LA UA : Matrix (Fin m) (Fin k) ℝ}
    {LB UB : Matrix (Fin k) (Fin p) ℝ} (hA : ∀ i t, LA i t ≤ UA i t) (hB : ∀ t j, LB t j ≤ UB t j)
    (i : Fin m) (j : Fin p) :
    ∃ (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ),
      (∀ i t, LA i t ≤ X i t ∧ X i t ≤ UA i t) ∧ (∀ t j, LB t j ≤ Y t j ∧ Y t j ≤ UB t j) ∧
      (X * Y) i j = hullUpper LA UA LB UB i j := by
  choose x y hx hy he using fun t => cornerMax_attained (LA i t) (UA i t) (LB t j) (UB t j)
  obtain ⟨X, Y, hX, hY, e⟩ := pair_of_ends hA hB i j x y hx hy
  refine ⟨X, Y, hX, hY, ?_⟩
  rw [e]
  simp only [hullUpper, Matrix.of_apply, he]

/-! ### The midpoint-radius product -/

/-- The midpoints `(L + U) / 2` of a matrix of intervals. -/
noncomputable def midM {m k : ℕ} (L U : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i t => (L i t + U i t) / 2

/-- The radii `(U - L) / 2` of a matrix of intervals. -/
noncomputable def radM {m k : ℕ} (L U : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i t => (U i t - L i t) / 2

/-- The magnitudes `max(|L|, |U|)` of a matrix of intervals, entrywise. -/
noncomputable def magM {m k : ℕ} (L U : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i t => max |L i t| |U i t|

/-- The magnitudes `max(|L|, |U|) + 2^-1022` of a matrix of intervals, entrywise: those of `magM`
padded by the smallest positive normal binary64 value. -/
noncomputable def padM {m k : ℕ} (L U : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i t => max |L i t| |U i t| + 1 / 2 ^ 1022

/-- The radius `|ma| rb + ra (|mb| + rb)` of the midpoint-radius product of `⟨ma, ra⟩` and
`⟨mb, rb⟩`. -/
noncomputable def mrTerm (ma ra mb rb : ℝ) : ℝ := |ma| * rb + ra * (|mb| + rb)

/-- **The complete uncertainty expression** `Γ = |μA| ρB + ρA (|μB| + ρB)` of the
midpoint-radius product, with `|·|` entrywise. -/
noncomputable def mrRad {m k p : ℕ} (LA UA : Matrix (Fin m) (Fin k) ℝ)
    (LB UB : Matrix (Fin k) (Fin p) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  (midM LA UA).map abs * radM LB UB + radM LA UA * ((midM LB UB).map abs + radM LB UB)

theorem mrRad_apply {m k p : ℕ} (LA UA : Matrix (Fin m) (Fin k) ℝ)
    (LB UB : Matrix (Fin k) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    mrRad LA UA LB UB i j = ∑ t, mrTerm (midM LA UA i t) (radM LA UA i t) (midM LB UB t j)
      (radM LB UB t j) := by
  simp only [mrRad, mrTerm, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    ← Finset.sum_add_distrib]

/-- `Γ` is not negative for intervals with `L ≤ U`. -/
theorem mrRad_nonneg {m k p : ℕ} {LA UA : Matrix (Fin m) (Fin k) ℝ}
    {LB UB : Matrix (Fin k) (Fin p) ℝ} (hA : ∀ i t, LA i t ≤ UA i t) (hB : ∀ t j, LB t j ≤ UB t j)
    (i : Fin m) (j : Fin p) : 0 ≤ mrRad LA UA LB UB i j := by
  rw [mrRad_apply]
  refine Finset.sum_nonneg fun t _ => ?_
  have ha : 0 ≤ radM LA UA i t := by simp only [radM, Matrix.of_apply]; linarith [hA i t]
  have hb : 0 ≤ radM LB UB t j := by simp only [radM, Matrix.of_apply]; linarith [hB t j]
  unfold mrTerm
  have := abs_nonneg (midM LA UA i t)
  have := abs_nonneg (midM LB UB t j)
  positivity

/-- A product of points within `ra` of `ma` and `rb` of `mb` lies within `mrTerm ma ra mb rb` of
`ma mb`. -/
theorem mrTerm_contains {ma ra mb rb x y : ℝ} (hx : |x - ma| ≤ ra) (hy : |y - mb| ≤ rb) :
    |x * y - ma * mb| ≤ mrTerm ma ra mb rb := by
  unfold mrTerm
  have e : x * y - ma * mb = ma * (y - mb) + (x - ma) * mb + (x - ma) * (y - mb) := by ring
  rw [e]
  have h1 : |ma * (y - mb)| ≤ |ma| * rb := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h2 : |(x - ma) * mb| ≤ ra * |mb| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h3 : |(x - ma) * (y - mb)| ≤ ra * rb := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have := abs_add_le (ma * (y - mb) + (x - ma) * mb) ((x - ma) * (y - mb))
  have := abs_add_le (ma * (y - mb)) ((x - ma) * mb)
  linarith

theorem abs_sub_mid {l u x : ℝ} (h₁ : l ≤ x) (h₂ : x ≤ u) : |x - (l + u) / 2| ≤ (u - l) / 2 := by
  rw [abs_le]; constructor <;> linarith

/-- **Every entry lies within the complete uncertainty expression.**  For every admissible pair,
`|(X Y)ᵢⱼ - (μA μB)ᵢⱼ| ≤ Γᵢⱼ`. -/
theorem mr_contains {m k p : ℕ} {LA UA X : Matrix (Fin m) (Fin k) ℝ}
    {LB UB Y : Matrix (Fin k) (Fin p) ℝ} (hX : ∀ i t, LA i t ≤ X i t ∧ X i t ≤ UA i t)
    (hY : ∀ t j, LB t j ≤ Y t j ∧ Y t j ≤ UB t j) (i : Fin m) (j : Fin p) :
    |(X * Y) i j - (midM LA UA * midM LB UB) i j| ≤ mrRad LA UA LB UB i j := by
  rw [mrRad_apply]
  simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  exact mrTerm_contains (abs_sub_mid (hX i t).1 (hX i t).2) (abs_sub_mid (hY t j).1 (hY t j).2)

/-- **The midpoint-radius product contains the hull.** -/
theorem mr_hull {m k p : ℕ} {LA UA : Matrix (Fin m) (Fin k) ℝ} {LB UB : Matrix (Fin k) (Fin p) ℝ}
    (hA : ∀ i t, LA i t ≤ UA i t) (hB : ∀ t j, LB t j ≤ UB t j) (i : Fin m) (j : Fin p) :
    (midM LA UA * midM LB UB) i j - mrRad LA UA LB UB i j ≤ hullLower LA UA LB UB i j ∧
      hullUpper LA UA LB UB i j ≤ (midM LA UA * midM LB UB) i j + mrRad LA UA LB UB i j := by
  obtain ⟨X, Y, hX, hY, e⟩ := hull_lower_attained hA hB i j
  obtain ⟨X', Y', hX', hY', e'⟩ := hull_upper_attained hA hB i j
  have c := abs_le.mp (mr_contains hX hY i j)
  have c' := abs_le.mp (mr_contains hX' hY' i j)
  rw [e] at c
  rw [e'] at c'
  exact ⟨by linarith [c.1], by linarith [c'.2]⟩

/-- The radius of the midpoint-radius product of two scalar intervals is at most 3/2 of the radius
of the hull of their products. -/
theorem mrTerm_le_corner {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    mrTerm ((a₁ + a₂) / 2) ((a₂ - a₁) / 2) ((b₁ + b₂) / 2) ((b₂ - b₁) / 2) ≤
      3 / 4 * (cornerMax a₁ a₂ b₁ b₂ - cornerMin a₁ a₂ b₁ b₂) := by
  unfold mrTerm
  have M11 : a₁ * b₁ ≤ cornerMax a₁ a₂ b₁ b₂ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have M12 : a₁ * b₂ ≤ cornerMax a₁ a₂ b₁ b₂ :=
    (le_max_right _ _).trans (le_max_left _ _)
  have M21 : a₂ * b₁ ≤ cornerMax a₁ a₂ b₁ b₂ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have M22 : a₂ * b₂ ≤ cornerMax a₁ a₂ b₁ b₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have m11 : cornerMin a₁ a₂ b₁ b₂ ≤ a₁ * b₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m12 : cornerMin a₁ a₂ b₁ b₂ ≤ a₁ * b₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m21 : cornerMin a₁ a₂ b₁ b₂ ≤ a₂ * b₁ := (min_le_right _ _).trans (min_le_left _ _)
  have m22 : cornerMin a₁ a₂ b₁ b₂ ≤ a₂ * b₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hra : 0 ≤ (a₂ - a₁) / 2 := by linarith
  have hrb : 0 ≤ (b₂ - b₁) / 2 := by linarith
  rcases le_total 0 ((a₁ + a₂) / 2) with h₁ | h₁ <;> rcases le_total 0 ((b₁ + b₂) / 2) with h₂ | h₂
  · rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
    linarith
  · rw [abs_of_nonneg h₁, abs_of_nonpos h₂]
    linarith
  · rw [abs_of_nonpos h₁, abs_of_nonneg h₂]
    linarith
  · rw [abs_of_nonpos h₁, abs_of_nonpos h₂]
    linarith

/-- **Overestimation of at most 3/2.**  The complete uncertainty expression of an entry is at most
3/2 of the radius of the hull, for intervals with `L ≤ U`. -/
theorem mrRad_le_hull {m k p : ℕ} {LA UA : Matrix (Fin m) (Fin k) ℝ}
    {LB UB : Matrix (Fin k) (Fin p) ℝ} (hA : ∀ i t, LA i t ≤ UA i t) (hB : ∀ t j, LB t j ≤ UB t j)
    (i : Fin m) (j : Fin p) :
    mrRad LA UA LB UB i j ≤
      3 / 2 * ((hullUpper LA UA LB UB i j - hullLower LA UA LB UB i j) / 2) := by
  rw [mrRad_apply]
  simp only [hullUpper, hullLower, Matrix.of_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_le_sum fun t _ => ?_
  have := mrTerm_le_corner (hA i t) (hB t j)
  simp only [midM, radM, Matrix.of_apply]
  linarith

/-- **Inclusion isotonicity.**  When `⟨m₁, r₁⟩` contains `⟨μ₁, ρ₁⟩` and `⟨m₂, r₂⟩` contains
`⟨μ₂, ρ₂⟩`, the product `⟨m₁ m₂, mrTerm m₁ r₁ m₂ r₂⟩` contains `⟨μ₁ μ₂, mrTerm μ₁ ρ₁ μ₂ ρ₂⟩`. -/
theorem mrTerm_iso {m₁ r₁ m₂ r₂ μ₁ ρ₁ μ₂ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₁ : |m₁ - μ₁| + ρ₁ ≤ r₁) (h₂ : |m₂ - μ₂| + ρ₂ ≤ r₂) :
    |m₁ * m₂ - μ₁ * μ₂| + mrTerm μ₁ ρ₁ μ₂ ρ₂ ≤ mrTerm m₁ r₁ m₂ r₂ := by
  unfold mrTerm
  set d₁ := |m₁ - μ₁|
  set d₂ := |m₂ - μ₂|
  have hd₁ : 0 ≤ d₁ := abs_nonneg _
  have hd₂ : 0 ≤ d₂ := abs_nonneg _
  have e : m₁ * m₂ - μ₁ * μ₂ = m₁ * (m₂ - μ₂) + (m₁ - μ₁) * μ₂ := by ring
  have t : |m₁ * m₂ - μ₁ * μ₂| ≤ |m₁| * d₂ + d₁ * |μ₂| := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have a₁ : |μ₁| - d₁ ≤ |m₁| := by
    have := abs_sub_abs_le_abs_sub μ₁ m₁
    rw [abs_sub_comm] at this
    linarith
  have a₂ : |μ₂| - d₂ ≤ |m₂| := by
    have := abs_sub_abs_le_abs_sub μ₂ m₂
    rw [abs_sub_comm] at this
    linarith
  have hm₁ := abs_nonneg m₁
  have hm₂ := abs_nonneg m₂
  have hμ₂ := abs_nonneg μ₂
  have p₁ : |m₁| * (ρ₂ + d₂) ≤ |m₁| * r₂ := mul_le_mul_of_nonneg_left (by linarith) hm₁
  have p₂ : (|μ₁| - d₁) * ρ₂ ≤ |m₁| * ρ₂ := mul_le_mul_of_nonneg_right a₁ hρ₂
  have p₃ : (ρ₁ + d₁) * |m₂| ≤ r₁ * |m₂| := mul_le_mul_of_nonneg_right (by linarith) hm₂
  have p₄ : (ρ₁ + d₁) * (|μ₂| - d₂) ≤ (ρ₁ + d₁) * |m₂| :=
    mul_le_mul_of_nonneg_left a₂ (by linarith)
  have p₅ : (ρ₁ + d₁) * (ρ₂ + d₂) ≤ r₁ * r₂ :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

end Library.Numerics.LinearAlgebra.Inflated.MidRad
