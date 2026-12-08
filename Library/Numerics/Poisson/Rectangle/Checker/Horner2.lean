module

public import Library.Numerics.Poisson.Rectangle.Checker.Poly2
public import Library.Numerics.Poisson.Checker.Residual

@[expose] public section

/-!
The enclosures of the two-dimensional checker's intervals.  `fstate` is the state of Horner's rule
with interval coefficients given by a function, so that a row, a column, and the outer recurrence
of `horner2` and `horner2T` are instances of it; each state encloses the partial sum `hseq` of the
polynomial family (`fstate_encloses`).  With coefficient intervals that enclose `c i j`, `horner2`
and `horner2T` enclose `Σᵢ Σⱼ c i j xⁱ yʲ` at every point of the box (`horner2_encloses`,
`horner2T_encloses`).  The intervals of `resCoeff2` and `diffCoeff2` enclose the coefficients
`rc2` of the residual and the differences of the coefficients of `v` and `g`
(`resCoeff2_encloses`, `diffCoeff2_encloses`).
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval LeanExe.Dialect
open Library.Numerics.Polynomial (hseq hseq_zero hseq_succ hseq_full encloses_point
  point_zero_encloses encloses_rejected)
open Library.Numerics.Poisson.Checker (toFloat_value)

/-! ### Words as indices -/

theorem toNat_sub_one' {n : UInt64} (h : 1 ≤ n.toNat) : (n - 1).toNat = n.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
  simp

theorem toNat_sub_two' {n : UInt64} {k : ℕ} (hk : k + 2 ≤ n.toNat) :
    (n - 2 - UInt64.ofNat k).toNat = n.toNat - 2 - k := by
  have e := Library.Numerics.Polynomial.toNat_sub_two (N := n.toNat) (k := k) n.toNat_lt hk
  rwa [show n.toNat.toUInt64 = n from UInt64.ofNat_toNat] at e

theorem idx2 {i j n : UInt64} (hi : i.toNat < n.toNat) (hj : j.toNat < n.toNat)
    (hn : n.toNat ≤ 2 ^ 16) : (i * n + j).toNat = i.toNat * n.toNat + j.toNat := by
  have hm : i.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul (by omega) hn
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem toNat_ofNat_small {k : ℕ} (hk : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)

/-! ### Horner's rule with coefficients given by a function -/

/-- The state of Horner's rule after `k` steps over the coefficient intervals `c 0, …, c n`. -/
def fstate (c : ℕ → Interval) (X : Interval) (n : ℕ) : ℕ → Interval
  | 0 => c n
  | k + 1 => add (mul X (fstate c X n k)) (c (n - 1 - k))

theorem fstate_encloses (c : ℕ → Interval) (X : Interval) (n : ℕ) {t : ℝ} (ht : Encloses X t)
    {r : ℕ → ℝ} (hc : ∀ i ≤ n, Encloses (c i) (r i)) (k : ℕ) (hk : k ≤ n) :
    Encloses (fstate c X n k) (hseq r n t k) := by
  induction k with
  | zero => rw [hseq_zero]; exact hc n le_rfl
  | succ k ih =>
    rw [hseq_succ _ _ _ (by omega)]
    exact encloses_add (encloses_mul ht (ih (by omega))) (hc _ (by omega))

/-- The final state of `fstate` encloses `Σ_{i ≤ n} r i tⁱ`. -/
theorem fstate_final (c : ℕ → Interval) (X : Interval) (n : ℕ) {t : ℝ} (ht : Encloses X t)
    {r : ℕ → ℝ} (hc : ∀ i ≤ n, Encloses (c i) (r i)) :
    Encloses (fstate c X n n) (∑ i ∈ Finset.range (n + 1), r i * t ^ i) := by
  rw [← hseq_full]
  exact fstate_encloses c X n ht hc n le_rfl

theorem rowI_eq (C : Array Interval) {n i : UInt64} (h1 : 1 ≤ n.toNat) (hi : i.toNat < n.toNat)
    (hn : n.toNat ≤ 2 ^ 16) (Y : Interval) :
    rowI C n i Y = fstate (fun j => C[i.toNat * n.toNat + j]!) Y (n.toNat - 1) (n.toNat - 1) := by
  unfold rowI
  have hs := toNat_sub_one' h1
  have hl := loop_induction (n := n - 1)
    (init := C[(i * n + (n - 1)).toNat]!)
    (f := fun k p => add (mul Y p) C[(i * n + (n - 2 - k)).toNat]!)
    (fun k s => s = fstate (fun j => C[i.toNat * n.toNat + j]!) Y (n.toNat - 1) k)
    (by simp only [fstate]; rw [idx2 hi (by rw [hs]; omega) hn, hs])
    (fun k s hk hs' => by
      rw [hs] at hk
      subst hs'
      simp only [fstate]
      rw [idx2 hi (by rw [toNat_sub_two' (by omega)]; omega) hn, toNat_sub_two' (by omega),
        show n.toNat - 2 - k = n.toNat - 1 - 1 - k by omega])
  rw [hs] at hl
  exact hl

theorem colI_eq (C : Array Interval) {n j : UInt64} (h1 : 1 ≤ n.toNat) (hj : j.toNat < n.toNat)
    (hn : n.toNat ≤ 2 ^ 16) (X : Interval) :
    colI C n j X = fstate (fun i => C[i * n.toNat + j.toNat]!) X (n.toNat - 1) (n.toNat - 1) := by
  unfold colI
  have hs := toNat_sub_one' h1
  have hl := loop_induction (n := n - 1)
    (init := C[((n - 1) * n + j).toNat]!)
    (f := fun k p => add (mul X p) C[((n - 2 - k) * n + j).toNat]!)
    (fun k s => s = fstate (fun i => C[i * n.toNat + j.toNat]!) X (n.toNat - 1) k)
    (by simp only [fstate]; rw [idx2 (by rw [hs]; omega) hj hn, hs])
    (fun k s hk hs' => by
      rw [hs] at hk
      subst hs'
      simp only [fstate]
      rw [idx2 (by rw [toNat_sub_two' (by omega)]; omega) hj hn, toNat_sub_two' (by omega),
        show n.toNat - 2 - k = n.toNat - 1 - 1 - k by omega])
  rw [hs] at hl
  exact hl

/-- `fstate` reads its coefficients only at indices up to `N`. -/
theorem fstate_congr {c c' : ℕ → Interval} (X : Interval) (N : ℕ) (h : ∀ i ≤ N, c i = c' i) :
    ∀ k ≤ N, fstate c X N k = fstate c' X N k
  | 0, _ => by simp only [fstate]; exact h N le_rfl
  | k + 1, hk => by
    simp only [fstate]
    rw [fstate_congr X N h k (by omega), h (N - 1 - k) (by omega)]

theorem one_le_of_ne_zero {n : UInt64} (h0 : ¬n = 0) : 1 ≤ n.toNat := by
  rcases Nat.eq_zero_or_pos n.toNat with h | h
  · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) h0
  · exact h

/-- **`horner2` as nested Horner's rules**: Horner's rule in `x` over the rows' Horner's rules in
`y`, for accepted `X` and `Y` and `1 ≤ n`. -/
theorem horner2_eq (C : Array Interval) {n : UInt64} (h1 : 1 ≤ n.toNat) (hn : n.toNat ≤ 2 ^ 16)
    {X Y : Interval} (hX : X.status = 0) (hY : Y.status = 0) :
    horner2 C n X Y = fstate (fun i => fstate (fun j => C[i * n.toNat + j]!) Y (n.toNat - 1)
      (n.toNat - 1)) X (n.toNat - 1) (n.toNat - 1) := by
  unfold horner2
  rw [ite_eq_left (by simp [hX, hY])]
  have hb : (n == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; rw [h] at h1; simp at h1
  rw [ite_eq_right (by simp [hb])]
  have hsn := toNat_sub_one' h1
  have hl := loop_induction (n := n - 1) (init := rowI C n (n - 1) Y)
    (f := fun k q => add (mul X q) (rowI C n (n - 2 - k) Y))
    (fun k s => s = fstate (fun i => rowI C n (UInt64.ofNat i) Y) X (n.toNat - 1) k)
    (by simp only [fstate]; rw [show n - 1 = UInt64.ofNat (n.toNat - 1) by
        apply UInt64.toNat_inj.mp; rw [hsn, toNat_ofNat_small (by omega)]])
    (fun k s hk hs' => by
      rw [hsn] at hk
      subst hs'
      simp only [fstate]
      rw [show n - 2 - UInt64.ofNat k = UInt64.ofNat (n.toNat - 1 - 1 - k) by
        apply UInt64.toNat_inj.mp
        rw [toNat_sub_two' (by omega), toNat_ofNat_small (by omega)]
        omega])
  rw [hsn] at hl
  rw [hl]
  refine fstate_congr X _ (fun i hi => ?_) _ le_rfl
  have hi' := toNat_ofNat_small (k := i) (by have := n.toNat_lt; omega)
  rw [rowI_eq C h1 (by rw [hi']; omega) hn, hi']

/-- **`horner2T` as nested Horner's rules**: Horner's rule in `y` over the columns' Horner's rules
in `x`, for accepted `X` and `Y` and `1 ≤ n`. -/
theorem horner2T_eq (C : Array Interval) {n : UInt64} (h1 : 1 ≤ n.toNat) (hn : n.toNat ≤ 2 ^ 16)
    {X Y : Interval} (hX : X.status = 0) (hY : Y.status = 0) :
    horner2T C n X Y = fstate (fun j => fstate (fun i => C[i * n.toNat + j]!) X (n.toNat - 1)
      (n.toNat - 1)) Y (n.toNat - 1) (n.toNat - 1) := by
  unfold horner2T
  rw [ite_eq_left (by simp [hX, hY])]
  have hb : (n == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; rw [h] at h1; simp at h1
  rw [ite_eq_right (by simp [hb])]
  have hsn := toNat_sub_one' h1
  have hl := loop_induction (n := n - 1) (init := colI C n (n - 1) X)
    (f := fun k q => add (mul Y q) (colI C n (n - 2 - k) X))
    (fun k s => s = fstate (fun j => colI C n (UInt64.ofNat j) X) Y (n.toNat - 1) k)
    (by simp only [fstate]; rw [show n - 1 = UInt64.ofNat (n.toNat - 1) by
        apply UInt64.toNat_inj.mp; rw [hsn, toNat_ofNat_small (by omega)]])
    (fun k s hk hs' => by
      rw [hsn] at hk
      subst hs'
      simp only [fstate]
      rw [show n - 2 - UInt64.ofNat k = UInt64.ofNat (n.toNat - 1 - 1 - k) by
        apply UInt64.toNat_inj.mp
        rw [toNat_sub_two' (by omega), toNat_ofNat_small (by omega)]
        omega])
  rw [hsn] at hl
  rw [hl]
  refine fstate_congr Y _ (fun j hj => ?_) _ le_rfl
  have hj' := toNat_ofNat_small (k := j) (by have := n.toNat_lt; omega)
  rw [colI_eq C h1 (by rw [hj']; omega) hn, hj']

/-- With `n = 0`, both orders give the point 0. -/
theorem horner2_zero (C : Array Interval) {X Y : Interval} (hX : X.status = 0)
    (hY : Y.status = 0) : horner2 C 0 X Y = point 0.0 ∧ horner2T C 0 X Y = point 0.0 := by
  unfold horner2 horner2T
  simp [hX, hY]

/-- Coefficient intervals that enclose `c i j` at index `i n + j`. -/
def Encloses2 (C : Array Interval) (n : ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < n, ∀ j < n, Encloses C[i * n + j]! (c i j)

/-- **Interval Horner in two variables, rows first.**  `horner2 C n X Y` encloses
`Σᵢ Σⱼ c i j xⁱ yʲ` for every `x` of `X` and `y` of `Y`. -/
theorem horner2_encloses (C : Array Interval) {n : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    {c : ℕ → ℕ → ℝ} (hC : Encloses2 C n.toNat c) {X Y : Interval} {x y : ℝ} (hx : Encloses X x)
    (hy : Encloses Y y) :
    Encloses (horner2 C n X Y)
      (∑ i ∈ Finset.range n.toNat, ∑ j ∈ Finset.range n.toNat, c i j * x ^ i * y ^ j) := by
  by_cases hs : X.status = 0 ∧ Y.status = 0
  · by_cases h0 : n = 0
    · subst h0
      rw [(horner2_zero C hs.1 hs.2).1]
      simp only [UInt64.toNat_zero, Finset.range_zero, Finset.sum_empty]
      exact point_zero_encloses
    have h1 := one_le_of_ne_zero h0
    rw [horner2_eq C h1 hn hs.1 hs.2]
    have row : ∀ i ≤ n.toNat - 1, Encloses
        (fstate (fun j => C[i * n.toNat + j]!) Y (n.toNat - 1) (n.toNat - 1))
        (∑ j ∈ Finset.range n.toNat, c i j * y ^ j) := by
      intro i hi
      have := fstate_final (fun j => C[i * n.toNat + j]!) Y (n.toNat - 1) hy
        (r := fun j => c i j) (fun j hj => hC i (by omega) j (by omega))
      rwa [Nat.sub_add_cancel h1] at this
    have := fstate_final _ X (n.toNat - 1) hx row
    rw [Nat.sub_add_cancel h1] at this
    convert this using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · unfold horner2
    rw [ite_eq_right (by simpa using hs)]
    exact encloses_rejected _

/-- **Interval Horner in two variables, columns first.**  `horner2T C n X Y` encloses
`Σᵢ Σⱼ c i j xⁱ yʲ` for every `x` of `X` and `y` of `Y`. -/
theorem horner2T_encloses (C : Array Interval) {n : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    {c : ℕ → ℕ → ℝ} (hC : Encloses2 C n.toNat c) {X Y : Interval} {x y : ℝ} (hx : Encloses X x)
    (hy : Encloses Y y) :
    Encloses (horner2T C n X Y)
      (∑ i ∈ Finset.range n.toNat, ∑ j ∈ Finset.range n.toNat, c i j * x ^ i * y ^ j) := by
  by_cases hs : X.status = 0 ∧ Y.status = 0
  · by_cases h0 : n = 0
    · subst h0
      rw [(horner2_zero C hs.1 hs.2).2]
      simp only [UInt64.toNat_zero, Finset.range_zero, Finset.sum_empty]
      exact point_zero_encloses
    have h1 := one_le_of_ne_zero h0
    rw [horner2T_eq C h1 hn hs.1 hs.2]
    have col : ∀ j ≤ n.toNat - 1, Encloses
        (fstate (fun i => C[i * n.toNat + j]!) X (n.toNat - 1) (n.toNat - 1))
        (∑ i ∈ Finset.range n.toNat, c i j * x ^ i) := by
      intro j hj
      have := fstate_final (fun i => C[i * n.toNat + j]!) X (n.toNat - 1) hx
        (r := fun i => c i j) (fun i hi => hC i (by omega) j (by omega))
      rwa [Nat.sub_add_cancel h1] at this
    have := fstate_final _ Y (n.toNat - 1) hy col
    rw [Nat.sub_add_cancel h1] at this
    convert this using 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  · unfold horner2T
    rw [ite_eq_right (by simpa using hs)]
    exact encloses_rejected _

/-! ### The coefficient intervals -/

/-- The word `coeff2 c n i j` is finite with the value `cf2 c n i j`. -/
theorem coeff2_value {c : Array Float} {n i j : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    (hs : c.size = n.toNat * n.toNat) (fc : ∀ k < c.size, Finite c[k]!.toBits) :
    Finite (coeff2 c n i j).toBits ∧
      value (coeff2 c n i j).toBits = cf2 c n.toNat i.toNat j.toNat := by
  unfold coeff2 cf2
  by_cases h1 : i < n
  · by_cases h2 : j < n
    · have h1' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h1
      have h2' : j.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1', h2'⟩, idx2 h1' h2' hn]
      have : i.toNat * n.toNat + j.toNat < c.size := by
        rw [hs]; nlinarith
      exact ⟨fc _ this, rfl⟩
    · have h2' : ¬j.toNat < n.toNat := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2' h.2)]
      exact Library.Numerics.Interval.zero_lit_value
  · have h1' : ¬i.toNat < n.toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
    rw [ite_eq_right h1, ite_eq_right (fun h => h1' h.1)]
    exact Library.Numerics.Interval.zero_lit_value

theorem divmod {k n : UInt64} (hn : 0 < n.toNat) (hk : k.toNat < n.toNat * n.toNat) :
    (k / n).toNat = k.toNat / n.toNat ∧ (k % n).toNat = k.toNat % n.toNat ∧
      (k / n).toNat < n.toNat ∧ (k % n).toNat < n.toNat ∧
      k.toNat = (k / n).toNat * n.toNat + (k % n).toNat := by
  rw [UInt64.toNat_div, UInt64.toNat_mod]
  refine ⟨rfl, rfl, Nat.div_lt_of_lt_mul hk, Nat.mod_lt _ hn, ?_⟩
  rw [mul_comm]
  exact (Nat.div_add_mod _ _).symm

theorem plus_toNat {i : UInt64} {m : ℕ} (hi : i.toNat < 2 ^ 17) (hm : m ≤ 2) :
    (i + UInt64.ofNat m).toNat = i.toNat + m := by
  rw [UInt64.toNat_add, toNat_ofNat_small (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The interval of `resCoeff2 a v n k` encloses the residual's coefficient
`rc2 a v n (k / n) (k % n)`. -/
theorem resCoeff2_encloses {a v : Array Float} {n k : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    (h0 : 0 < n.toNat) (hk : k.toNat < n.toNat * n.toNat)
    (ha : a.size = n.toNat * n.toNat) (fa : ∀ i < a.size, Finite a[i]!.toBits)
    (hv : v.size = n.toNat * n.toNat) (fv : ∀ i < v.size, Finite v[i]!.toBits) :
    Encloses (resCoeff2 a v n k) (rc2 a v n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat)) := by
  obtain ⟨d1, d2, d3, d4, -⟩ := divmod h0 hk
  set i := k / n
  set j := k % n
  unfold resCoeff2
  dsimp only
  have hi2 : (i + 2).toNat = i.toNat + 2 := plus_toNat (m := 2) (by omega) le_rfl
  have hi1 : (i + 1).toNat = i.toNat + 1 := plus_toNat (m := 1) (by omega) (by norm_num)
  have hj2 : (j + 2).toNat = j.toNat + 2 := plus_toNat (m := 2) (by omega) le_rfl
  have hj1 : (j + 1).toNat = j.toNat + 1 := plus_toNat (m := 1) (by omega) (by norm_num)
  have pt : ∀ (w : UInt64) (m : ℕ), w.toNat = m → m ≤ 2 ^ 53 →
      Encloses (point w.toFloat) (m : ℝ) := by
    intro w m hw hm
    have e : w = UInt64.ofNat m := by
      apply UInt64.toNat_inj.mp; rw [hw, toNat_ofNat_small (by omega)]
    rw [e]
    have := encloses_point (UInt64.ofNat m).toFloat
    rwa [(toFloat_value hm).2] at this
  have pi2 := pt (i + 2) (i.toNat + 2) hi2 (by omega)
  have pi1 := pt (i + 1) (i.toNat + 1) hi1 (by omega)
  have pj2 := pt (j + 2) (j.toNat + 2) hj2 (by omega)
  have pj1 := pt (j + 1) (j.toNat + 1) hj1 (by omega)
  obtain ⟨-, w1⟩ := coeff2_value (c := v) (i := i + 2) (j := j) hn hv fv
  obtain ⟨-, w2⟩ := coeff2_value (c := v) (i := i) (j := j + 2) hn hv fv
  obtain ⟨-, w3⟩ := coeff2_value (c := a) (i := i) (j := j) hn ha fa
  have e1 := encloses_point (coeff2 v n (i + 2) j)
  have e2 := encloses_point (coeff2 v n i (j + 2))
  have e3 := encloses_point (coeff2 a n i j)
  rw [w1, hi2] at e1
  rw [w2, hj2] at e2
  rw [w3] at e3
  have h := encloses_neg (encloses_add (encloses_add (encloses_mul (encloses_mul pi2 pi1) e1)
    (encloses_mul (encloses_mul pj2 pj1) e2)) e3)
  unfold rc2
  rw [← d1, ← d2]
  push_cast at h ⊢
  exact h

/-- The interval of `diffCoeff2 v g n k` encloses `cf2 v - cf2 g` at `(k / n, k % n)`. -/
theorem diffCoeff2_encloses {v g : Array Float} {n k : UInt64} (hn : n.toNat ≤ 2 ^ 16)
    (h0 : 0 < n.toNat) (hk : k.toNat < n.toNat * n.toNat)
    (hv : v.size = n.toNat * n.toNat) (fv : ∀ i < v.size, Finite v[i]!.toBits)
    (hg : g.size = n.toNat * n.toNat) (fg : ∀ i < g.size, Finite g[i]!.toBits) :
    Encloses (diffCoeff2 v g n k) (cf2 v n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat) -
      cf2 g n.toNat (k.toNat / n.toNat) (k.toNat % n.toNat)) := by
  obtain ⟨d1, d2, d3, d4, -⟩ := divmod h0 hk
  unfold diffCoeff2
  obtain ⟨-, w1⟩ := coeff2_value (c := v) (i := k / n) (j := k % n) hn hv fv
  obtain ⟨-, w2⟩ := coeff2_value (c := g) (i := k / n) (j := k % n) hn hg fg
  have e1 := encloses_point (coeff2 v n (k / n) (k % n))
  have e2 := encloses_point (coeff2 g n (k / n) (k % n))
  rw [w1, d1, d2] at e1
  rw [w2, d1, d2] at e2
  exact encloses_sub e1 e2

/-- The built coefficient arrays enclose the coefficients at every index. -/
theorem build_encloses2 {n : UInt64} (hn : n.toNat ≤ 2 ^ 16) {f : UInt64 → Interval}
    {c : ℕ → ℕ → ℝ}
    (hf : ∀ k : UInt64, k.toNat < n.toNat * n.toNat →
      Encloses (f k) (c (k.toNat / n.toNat) (k.toNat % n.toNat))) :
    Encloses2 (LeanExe.build (n * n) f) n.toNat c := by
  intro i hi j hj
  have hnn : (n * n).toNat = n.toNat * n.toNat := by
    have : n.toNat * n.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hn hn
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hk : i * n.toNat + j < n.toNat * n.toNat := by nlinarith
  rw [build_get (by rw [hnn]; exact hk)]
  have e := hf (UInt64.ofNat (i * n.toNat + j)) (by rw [toNat_ofNat_small (by nlinarith)]; exact hk)
  rw [toNat_ofNat_small (by nlinarith)] at e
  have h1 : (i * n.toNat + j) / n.toNat = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj]; simp
  have h2 : (i * n.toNat + j) % n.toNat = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rwa [h1, h2] at e

end Library.Numerics.Poisson.Rectangle.Checker
