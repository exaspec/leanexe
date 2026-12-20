module

public import Library.Numerics.Poisson.Stability
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
The real analysis of the comparison checker, with no binary64 arithmetic.  On the uniform grid of
`m` cells of `[0, 1]`, with nodes `i / m`, a solution `u` of `-u'' = a` with zero boundary values
lies below proposals `U` at the nodes when `U` is nonnegative at both ends and satisfies, at every
interior node `i`, `2 U i - U (i - 1) - U (i + 1) ≥ (h² / 2)(g (i - 1) + g i)` for `h = 1 / m` and
upper bounds `g` of the forcing on the cells (`nodal_upper`).  The proof compares `u` on each cell
with the quadratic through the cell's two proposals whose second derivative is `-g`: their
difference is concave on the cell, so Mathlib's bounds of a concave function's derivative by its
slopes, at the node that two cells share, turn the inequality into the concavity of the sequence
`U i - u (i / m)`, and the discrete minimum principle `discrete_nonneg` makes that sequence
nonnegative.  `nodal_lower` applies the same argument to `-u`.  `cell_stability` translates the
forcing, the solution, and the candidate by the same amount onto `[0, h]` and applies
`poisson_stability`, and `grid_bound` covers `[0, 1]` by the cells.  `comparison_bound` combines
the four for enclosures of the forcing and of the candidate's second derivative on the cells and of
the candidate at the nodes.
-/

namespace Library.Numerics.Poisson.Comparison

open Set

/-- `v` is continuous on `[p, q]` and twice differentiable on `(p, q)`: the clauses of `Regular`
on the cell `[p, q]`.  Mathlib's `deriv` is 0 where a function has no derivative, so
`deriv (deriv v)` is the classical second derivative on `(p, q)` only together with the two
differentiability clauses. -/
structure RegularOn (p q : ℝ) (v : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn v (Icc p q)
  differentiableOn : DifferentiableOn ℝ v (Ioo p q)
  differentiableOn_deriv : DifferentiableOn ℝ (deriv v) (Ioo p q)

/-- A function with a first derivative `f'` at every real point, which has a derivative `f''` at
every real point, is regular on every cell. -/
theorem RegularOn.of_hasDerivAt {p q : ℝ} {f f' f'' : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt f (f' x) x)
    (h₂ : ∀ x, HasDerivAt f' (f'' x) x) : RegularOn p q f := by
  have hd : deriv f = f' := funext fun x => (h₁ x).deriv
  exact ⟨(continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt).continuousOn,
    fun x _ => (h₁ x).differentiableAt.differentiableWithinAt,
    fun x _ => by rw [hd]; exact (h₂ x).differentiableAt.differentiableWithinAt⟩

/-! ### The discrete minimum principle -/

/-- A concave sequence on `0, …, m` that is nonnegative at both ends is nonnegative: at the least
index where the sequence takes its minimum, a negative value would exceed the mean of its two
neighbors' values. -/
theorem discrete_nonneg {m : ℕ} {D : ℕ → ℝ} (h0 : 0 ≤ D 0) (hm : 0 ≤ D m)
    (hc : ∀ j, j + 1 < m → D j + D (j + 2) ≤ 2 * D (j + 1)) : ∀ i ≤ m, 0 ≤ D i := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨i, hi, hDi⟩ := hneg
  have hex : ∃ k, k ≤ m ∧ ∀ l ≤ m, D k ≤ D l := by
    obtain ⟨k, hk, hmin⟩ := (Finset.range (m + 1)).exists_min_image D ⟨0, by simp⟩
    refine ⟨k, by simpa [Nat.lt_succ_iff] using hk, fun l hl => hmin l ?_⟩
    simpa [Nat.lt_succ_iff] using hl
  obtain ⟨hkm, hkmin⟩ := Nat.find_spec hex
  have hneg0 : D (Nat.find hex) < 0 := lt_of_le_of_lt (hkmin i hi) hDi
  have hne0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hneg0
    linarith
  have hnem : Nat.find hex ≠ m := by
    intro h
    rw [h] at hneg0
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  rw [hj] at hkmin hneg0
  have hjm : j + 1 < m := by omega
  have hnot := Nat.find_min hex (show j < Nat.find hex by omega)
  push Not at hnot
  obtain ⟨l, hl, hlt⟩ := hnot (by omega)
  have h1 : D (j + 1) < D j := lt_of_le_of_lt (hkmin l hl) hlt
  have h2 : D (j + 1) ≤ D (j + 2) := hkmin (j + 2) (by omega)
  have h3 := hc j hjm
  linarith

/-! ### One cell -/

/-- On a cell `[p, q]` with `p < q`, let `Q` be the quadratic through `(p, Up)` and `(q, Uq)` with
`Q'' = -g`, and let `u` be continuous on the cell with `-u'' ≤ g` inside it.  `Q - u` is concave on
the cell, so its derivative at `q` is at most its slope over the cell and its derivative at `p` at
least that slope; the two inequalities are stated multiplied by `q - p`, with `d` the derivative
of `u` at the end. -/
theorem cell_slopes {p q g Up Uq : ℝ} {u u' u'' : ℝ → ℝ} (hpq : p < q)
    (hc : ContinuousOn u (Icc p q)) (h1 : ∀ x ∈ Ioo p q, HasDerivAt u (u' x) x)
    (h2 : ∀ x ∈ Ioo p q, HasDerivAt u' (u'' x) x) (hg : ∀ x ∈ Ioo p q, -u'' x ≤ g) :
    (∀ d, HasDerivAt u d q →
      (Uq - Up) - g * (q - p) ^ 2 / 2 - d * (q - p) ≤ (Uq - u q) - (Up - u p)) ∧
    (∀ d, HasDerivAt u d p →
      (Uq - u q) - (Up - u p) ≤ (Uq - Up) + g * (q - p) ^ 2 / 2 - d * (q - p)) := by
  have hw : 0 < q - p := sub_pos.mpr hpq
  set Q : ℝ → ℝ := fun x => Up + (Uq - Up) / (q - p) * (x - p) + g / 2 * ((x - p) * (q - x))
    with hQdef
  set Q' : ℝ → ℝ := fun x => (Uq - Up) / (q - p) + g / 2 * (p + q - 2 * x) with hQ'def
  have hQ : ∀ x, HasDerivAt Q (Q' x) x := by
    intro x
    have h := ((hasDerivAt_const x Up).add
      (((hasDerivAt_id' x).sub_const p).const_mul ((Uq - Up) / (q - p)))).add
      ((((hasDerivAt_id' x).sub_const p).mul
        ((hasDerivAt_const x q).sub (hasDerivAt_id' x))).const_mul (g / 2))
    convert h using 1
    simp only [hQ'def, Pi.sub_apply]
    ring
  have hQ' : ∀ x, HasDerivAt Q' (-g) x := by
    intro x
    have h := (hasDerivAt_const x ((Uq - Up) / (q - p))).add
      (((hasDerivAt_const x (p + q)).sub ((hasDerivAt_id' x).const_mul 2)).const_mul (g / 2))
    convert h using 1
    ring
  have hI : interior (Icc p q) = Ioo p q := interior_Icc
  have hconc : ConcaveOn ℝ (Icc p q) (fun x => Q x - u x) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => Q' x - u' x)
      (f'' := fun x => -g - u'' x) (convex_Icc p q) ?_ ?_ ?_ ?_
    · exact (Continuous.continuousOn (by simp only [hQdef]; fun_prop)).sub hc
    · intro x hx
      rw [hI] at hx ⊢
      exact ((hQ x).sub (h1 x hx)).hasDerivWithinAt
    · intro x hx
      rw [hI] at hx ⊢
      exact ((hQ' x).sub (h2 x hx)).hasDerivWithinAt
    · intro x hx
      rw [hI] at hx
      have := hg x hx
      linarith
  have hQp : Q p = Up := by simp only [hQdef]; ring
  have hQq : Q q = Uq := by simp only [hQdef]; field_simp; ring
  have hslope : slope (fun x => Q x - u x) p q * (q - p) = (Uq - u q) - (Up - u p) := by
    rw [slope_def_field, hQp, hQq]
    field_simp
  have hp : p ∈ Icc p q := left_mem_Icc.2 hpq.le
  have hq : q ∈ Icc p q := right_mem_Icc.2 hpq.le
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have h := hconc.le_slope_of_hasDerivAt hp hq hpq ((hQ q).sub hd)
    have hm := mul_le_mul_of_nonneg_right h hw.le
    rw [hslope] at hm
    have e : Q' q * (q - p) = (Uq - Up) - g * (q - p) ^ 2 / 2 := by
      simp only [hQ'def]
      field_simp
      ring
    nlinarith [hm, e]
  · have h := hconc.slope_le_of_hasDerivAt hp hq hpq ((hQ p).sub hd)
    have hm := mul_le_mul_of_nonneg_right h hw.le
    rw [hslope] at hm
    have e : Q' p * (q - p) = (Uq - Up) + g * (q - p) ^ 2 / 2 := by
      simp only [hQ'def]
      field_simp
      ring
    nlinarith [hm, e]

/-! ### Bounds at the nodes -/

theorem node_mem {m j : ℕ} (hm : 0 < m) (hj : j + 1 < m) :
    ((j : ℝ) + 1) / m ∈ Ioo (0 : ℝ) 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (j : ℝ) + 1 < m := by exact_mod_cast hj
  constructor
  · positivity
  · rw [div_lt_one hm']
    exact hj'

theorem cell_subset {m j : ℕ} (hm : 0 < m) (hj : j < m) :
    Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m) ⊆ Icc 0 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  intro x hx
  exact ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one hm').2 hj')⟩

theorem cell_open_subset {m j : ℕ} (hm : 0 < m) (hj : j < m) :
    Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m) ⊆ Ioo 0 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  intro x hx
  exact ⟨lt_of_le_of_lt (by positivity) hx.1, lt_of_lt_of_le hx.2 ((div_le_one hm').2 hj')⟩

/-- The upper bound at the nodes, for a function with derivatives `u'` and `u''` on `(0, 1)`:
when `-u'' ≤ g j` on the open cell `j`, `u 0 ≤ U 0`, `u 1 ≤ U m`, and, at every interior node
`j + 1`, `(h² / 2)(g j + g (j + 1)) ≤ 2 U (j + 1) - U j - U (j + 2)` with `h = 1 / m`, then
`u (i / m) ≤ U i` at every node. -/
theorem nodal_upper {m : ℕ} (hm : 0 < m) {u u' u'' : ℝ → ℝ} {g U : ℕ → ℝ}
    (hc : ContinuousOn u (Icc 0 1)) (h1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u' (u'' x) x)
    (hg : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m), -u'' x ≤ g j)
    (h0 : u 0 ≤ U 0) (hm1 : u 1 ≤ U m)
    (hcmp : ∀ j, j + 1 < m →
      (1 / (m : ℝ)) ^ 2 / 2 * (g j + g (j + 1)) ≤ 2 * U (j + 1) - U j - U (j + 2)) :
    ∀ i ≤ m, u (i / m) ≤ U i := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key := discrete_nonneg (m := m) (D := fun i => U i - u (i / m))
    (by simp only [Nat.cast_zero, zero_div]; linarith)
    (by simp only [div_self hm'.ne']; linarith) ?_
  · intro i hi
    have := key i hi
    linarith
  intro j hj
  have hx := node_mem hm hj
  set x : ℝ := ((j : ℝ) + 1) / m with hxdef
  have hd : HasDerivAt u (u' x) x := h1 x hx
  have cA := (cell_slopes (p := (j : ℝ) / m) (q := x) (g := g j) (Up := U j) (Uq := U (j + 1))
    (u := u) (u' := u') (u'' := u'') (by rw [hxdef]; exact div_lt_div_of_pos_right (by linarith) hm')
    (hc.mono (cell_subset hm (by omega))) (fun y hy => h1 y (cell_open_subset hm (by omega) hy))
    (fun y hy => h2 y (cell_open_subset hm (by omega) hy)) (hg j (by omega))).1 _ hd
  have hj1 : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
  have hj2 : (((j + 2 : ℕ) : ℝ)) = (j : ℝ) + 1 + 1 := by push_cast; ring
  have hxr : x < ((j : ℝ) + 1 + 1) / m := by
    rw [hxdef]; exact div_lt_div_of_pos_right (by linarith) hm'
  have hc2 := hg (j + 1) hj
  rw [hj1] at hc2
  have cB := (cell_slopes (p := x) (q := ((j : ℝ) + 1 + 1) / m) (g := g (j + 1))
    (Up := U (j + 1)) (Uq := U (j + 2)) (u := u) (u' := u') (u'' := u'') hxr
    (hc.mono (by have := cell_subset (j := j + 1) hm hj; rwa [hj1] at this))
    (fun y hy => h1 y (by have := cell_open_subset (j := j + 1) hm hj; rw [hj1] at this; exact this hy))
    (fun y hy => h2 y (by have := cell_open_subset (j := j + 1) hm hj; rw [hj1] at this; exact this hy))
    hc2).2 _ hd
  have wA : x - (j : ℝ) / m = 1 / m := by rw [hxdef]; ring
  have wB : ((j : ℝ) + 1 + 1) / m - x = 1 / m := by rw [hxdef]; ring
  rw [wA] at cA
  rw [wB] at cB
  have e0 : ((j : ℕ) : ℝ) / m = (j : ℝ) / m := rfl
  have e1 : (((j + 1 : ℕ) : ℝ)) / m = x := by rw [hj1]
  have e2 : (((j + 2 : ℕ) : ℝ)) / m = ((j : ℝ) + 1 + 1) / m := by rw [hj2]
  rw [e1, e2]
  have h3 := hcmp j hj
  nlinarith [cA, cB, h3]

/-- The lower bound at the nodes: `nodal_upper` applied to `-u`. -/
theorem nodal_lower {m : ℕ} (hm : 0 < m) {u u' u'' : ℝ → ℝ} {g L : ℕ → ℝ}
    (hc : ContinuousOn u (Icc 0 1)) (h1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u' (u'' x) x)
    (hg : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m), g j ≤ -u'' x)
    (h0 : L 0 ≤ u 0) (hm1 : L m ≤ u 1)
    (hcmp : ∀ j, j + 1 < m →
      2 * L (j + 1) - L j - L (j + 2) ≤ (1 / (m : ℝ)) ^ 2 / 2 * (g j + g (j + 1))) :
    ∀ i ≤ m, L i ≤ u (i / m) := by
  have h := nodal_upper hm (u := fun x => -u x) (u' := fun x => -u' x) (u'' := fun x => -u'' x)
    (g := fun j => -g j) (U := fun i => -L i) hc.neg (fun x hx => (h1 x hx).neg)
    (fun x hx => (h2 x hx).neg)
    (fun j hj x hx => by have := hg j hj x hx; linarith)
    (by linarith) (by linarith)
    (fun j hj => by have := hcmp j hj; linarith)
  intro i hi
  have := h i hi
  linarith

/-- Both bounds at the nodes for a solution of `-u'' = a` on `(0, 1)` with zero boundary values,
from bounds `aLo j ≤ a ≤ aHi j` on the open cells and proposals that bracket 0 at both ends and
satisfy the two comparison inequalities at every interior node. -/
theorem nodal_bounds {m : ℕ} (hm : 0 < m) {a u : ℝ → ℝ} {aLo aHi L U : ℕ → ℝ}
    (hu : Solves 1 a 0 0 u)
    (ha : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m), aLo j ≤ a x ∧ a x ≤ aHi j)
    (hL0 : L 0 ≤ 0) (hU0 : 0 ≤ U 0) (hLm : L m ≤ 0) (hUm : 0 ≤ U m)
    (hU : ∀ j, j + 1 < m →
      (1 / (m : ℝ)) ^ 2 / 2 * (aHi j + aHi (j + 1)) ≤ 2 * U (j + 1) - U j - U (j + 2))
    (hL : ∀ j, j + 1 < m →
      2 * L (j + 1) - L j - L (j + 2) ≤ (1 / (m : ℝ)) ^ 2 / 2 * (aLo j + aLo (j + 1))) :
    ∀ i ≤ m, L i ≤ u (i / m) ∧ u (i / m) ≤ U i := by
  have h1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (deriv u x) x := fun x hx => hu.regular.hasDerivAt hx
  have h2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    fun x hx => hu.regular.hasDerivAt_deriv hx
  have heq : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m), -deriv (deriv u) x = a x :=
    fun j hj x hx => hu.equation x (cell_open_subset hm hj hx)
  have up := nodal_upper hm hu.regular.continuousOn h1 h2
    (fun j hj x hx => by rw [heq j hj x hx]; exact (ha j hj x hx).2)
    (by rw [hu.left]; exact hU0) (by rw [hu.right]; exact hUm) hU
  have lo := nodal_lower hm hu.regular.continuousOn h1 h2
    (fun j hj x hx => by rw [heq j hj x hx]; exact (ha j hj x hx).1)
    (by rw [hu.left]; exact hL0) (by rw [hu.right]; exact hLm) hL
  exact fun i hi => ⟨lo i hi, up i hi⟩

/-! ### Bounds between the nodes -/

/-- A function regular on `[p, p + h]`, translated by `p`, is regular on `[0, h]`. -/
theorem translate_regular {p h : ℝ} {f : ℝ → ℝ} (hf : RegularOn p (p + h) f) :
    Regular h (fun t => f (p + t)) := by
  have tr : ∀ t ∈ Icc (0 : ℝ) h, p + t ∈ Icc p (p + h) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have tro : ∀ t ∈ Ioo (0 : ℝ) h, p + t ∈ Ioo p (p + h) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : deriv (fun t => f (p + t)) = fun t => deriv f (p + t) :=
    funext fun t => deriv_comp_const_add f p t
  refine ⟨?_, ?_, ?_⟩
  · exact hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn tr
  · intro t ht
    have hd := hf.differentiableOn.differentiableAt (isOpen_Ioo.mem_nhds (tro t ht))
    exact (hd.comp t ((differentiableAt_id).const_add p)).differentiableWithinAt
  · rw [e]
    intro t ht
    have hd := hf.differentiableOn_deriv.differentiableAt (isOpen_Ioo.mem_nhds (tro t ht))
    exact (hd.comp t ((differentiableAt_id).const_add p)).differentiableWithinAt

/-- The second derivative of a translate is the translate of the second derivative. -/
theorem deriv_deriv_translate (p : ℝ) (f : ℝ → ℝ) :
    deriv (deriv fun t => f (p + t)) = fun t => deriv (deriv f) (p + t) := by
  have e : deriv (fun t => f (p + t)) = fun t => deriv f (p + t) :=
    funext fun t => deriv_comp_const_add f p t
  rw [e]
  exact funext fun t => deriv_comp_const_add (deriv f) p t

/-- The translation of a cell onto `[0, h]`: when `u` is regular on `[p, p + h]` and solves
`-u'' = a` inside it, the translate `t ↦ u (p + t)` solves `-w'' = a (p + t)` on `(0, h)`, with
the forcing translated by the same `p`, and takes the values `u p` and `u (p + h)` at the ends. -/
theorem translate_solves {p h : ℝ} {a u : ℝ → ℝ} (hu : RegularOn p (p + h) u)
    (heq : ∀ x ∈ Ioo p (p + h), -deriv (deriv u) x = a x) :
    Solves h (fun t => a (p + t)) (u p) (u (p + h)) (fun t => u (p + t)) :=
  ⟨translate_regular hu, fun t ht => by
    rw [deriv_deriv_translate]
    exact heq _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp, rfl⟩

/-- The stability bound on a cell `[p, p + h]`: the forcing, the solution, and the candidate are
translated by the same `p` onto `[0, h]` (`translate_solves`, `translate_regular`), where
`poisson_stability` bounds their distance by the larger error at the cell's ends and the
residual. -/
theorem cell_stability {p h E R : ℝ} {a u v : ℝ → ℝ} (hu : RegularOn p (p + h) u)
    (heq : ∀ x ∈ Ioo p (p + h), -deriv (deriv u) x = a x) (hv : RegularOn p (p + h) v)
    (hr : ∀ x ∈ Ioo p (p + h), |-deriv (deriv v) x - a x| ≤ R)
    (h0 : |v p - u p| ≤ E) (h1 : |v (p + h) - u (p + h)| ≤ E) :
    ∀ x ∈ Icc p (p + h), |v x - u x| ≤ E + h ^ 2 / 8 * R := by
  have st := poisson_stability (translate_solves hu heq) (translate_regular hv)
    (fun t ht => by
      rw [deriv_deriv_translate]
      exact hr _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by simpa using h0) h1
  intro x hx
  have := st (x - p) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simpa using this

/-- The bound on `[0, 1]` from the cells of the uniform grid: a candidate `v` regular on each
closed cell, with residual at most `R` inside each cell and nodal errors at most `E`, lies within
`E + R / (8 m²)` of the solution at every point of `[0, 1]`. -/
theorem grid_bound {m : ℕ} (hm : 0 < m) {a u v : ℝ → ℝ} {E R : ℝ} (hu : Solves 1 a 0 0 u)
    (hv : ∀ j < m, RegularOn ((j : ℝ) / m) (((j : ℝ) + 1) / m) v)
    (hr : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m), |-deriv (deriv v) x - a x| ≤ R)
    (hn : ∀ i ≤ m, |v ((i : ℝ) / m) - u ((i : ℝ) / m)| ≤ E) :
    ∀ x ∈ Icc (0 : ℝ) 1, |v x - u x| ≤ E + R / (8 * m ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  intro x hx
  obtain ⟨j, hj, hxj⟩ : ∃ j < m, x ∈ Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
    by_cases h : ⌊x * m⌋₊ < m
    · refine ⟨⌊x * m⌋₊, h, ?_, ?_⟩
      · rw [div_le_iff₀ hm']
        exact Nat.floor_le (by nlinarith [hx.1])
      · rw [le_div_iff₀ hm']
        exact (Nat.lt_floor_add_one _).le
    · refine ⟨m - 1, by omega, ?_, ?_⟩
      · rw [div_le_iff₀ hm']
        have h1 : (m : ℝ) ≤ ⌊x * m⌋₊ := by exact_mod_cast not_lt.mp h
        have h2 : (⌊x * m⌋₊ : ℝ) ≤ x * m := Nat.floor_le (by nlinarith [hx.1])
        have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [h3]
        nlinarith
      · have h3 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [h3, div_self hm'.ne']
        exact hx.2
  have hp : ((j : ℝ) + 1) / m = (j : ℝ) / m + 1 / m := by ring
  have hureg : RegularOn ((j : ℝ) / m) ((j : ℝ) / m + 1 / m) u := by
    rw [← hp]
    exact ⟨hu.regular.continuousOn.mono (cell_subset hm hj),
      hu.regular.differentiableOn.mono (cell_open_subset hm hj),
      hu.regular.differentiableOn_deriv.mono (cell_open_subset hm hj)⟩
  have hvreg := hv j hj
  rw [hp] at hvreg
  have hb := cell_stability (p := (j : ℝ) / m) (h := 1 / m) (E := E) (R := R) (a := a) hureg
    (fun y hy => hu.equation y (cell_open_subset hm hj (by rw [hp]; exact hy))) hvreg
    (fun y hy => hr j hj y (by rw [hp]; exact hy)) (hn j hj.le)
    (by have := hn (j + 1) hj; push_cast at this; rwa [hp] at this) x (by rw [← hp]; exact hxj)
  have e : (1 / (m : ℝ)) ^ 2 / 8 * R = R / (8 * m ^ 2) := by field_simp
  rwa [e] at hb

/-! ### The combined bound -/

/-- The bound from enclosures on the grid of `m` cells of `[0, 1]`, over real numbers: `aLo j ≤ a ≤
aHi j` and `dLo j ≤ v'' ≤ dHi j` inside each cell `j`, `v` regular on each closed cell, `vLo i ≤
v (i / m) ≤ vHi i` at each node, proposals `L` and `U` that bracket 0 at both ends and satisfy the
two comparison inequalities at every interior node, and `E` and `R` at least the nodal and
residual terms.  Every solution of `-u'' = a` on `(0, 1)` with zero boundary values then lies
between `L` and `U` at the nodes and within `E + R / (8 m²)` of `v` on `[0, 1]`. -/
theorem comparison_bound {m : ℕ} (hm : 0 < m) {a u v : ℝ → ℝ}
    {aLo aHi dLo dHi vLo vHi L U : ℕ → ℝ} {E R : ℝ} (hu : Solves 1 a 0 0 u)
    (ha : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m), aLo j ≤ a x ∧ a x ≤ aHi j)
    (hv : ∀ j < m, RegularOn ((j : ℝ) / m) (((j : ℝ) + 1) / m) v)
    (hd : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m),
      dLo j ≤ deriv (deriv v) x ∧ deriv (deriv v) x ≤ dHi j)
    (hn : ∀ i ≤ m, vLo i ≤ v ((i : ℝ) / m) ∧ v ((i : ℝ) / m) ≤ vHi i)
    (hL0 : L 0 ≤ 0) (hU0 : 0 ≤ U 0) (hLm : L m ≤ 0) (hUm : 0 ≤ U m)
    (hU : ∀ j, j + 1 < m →
      (1 / (m : ℝ)) ^ 2 / 2 * (aHi j + aHi (j + 1)) ≤ 2 * U (j + 1) - U j - U (j + 2))
    (hL : ∀ j, j + 1 < m →
      2 * L (j + 1) - L j - L (j + 2) ≤ (1 / (m : ℝ)) ^ 2 / 2 * (aLo j + aLo (j + 1)))
    (hE : ∀ i ≤ m, vHi i - L i ≤ E ∧ U i - vLo i ≤ E)
    (hR : ∀ j < m, dHi j + aHi j ≤ R ∧ -dLo j - aLo j ≤ R) :
    (∀ i ≤ m, L i ≤ u ((i : ℝ) / m) ∧ u ((i : ℝ) / m) ≤ U i) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |v x - u x| ≤ E + R / (8 * m ^ 2) := by
  have nb := nodal_bounds hm hu ha hL0 hU0 hLm hUm hU hL
  refine ⟨nb, grid_bound hm hu hv (fun j hj x hx => ?_) (fun i hi => ?_)⟩
  · obtain ⟨a1, a2⟩ := ha j hj x hx
    obtain ⟨d1, d2⟩ := hd j hj x hx
    obtain ⟨r1, r2⟩ := hR j hj
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨n1, n2⟩ := hn i hi
    obtain ⟨b1, b2⟩ := nb i hi
    obtain ⟨e1, e2⟩ := hE i hi
    rw [abs_le]
    constructor <;> linarith

end Library.Numerics.Poisson.Comparison
