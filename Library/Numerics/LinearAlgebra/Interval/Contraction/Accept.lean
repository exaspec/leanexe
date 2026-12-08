module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Proof
public import Library.Numerics.LinearAlgebra.Interval.Accept

@[expose] public section

/-!
Distances and acceptance of the weighted sum.  An accepted product of the interval library has
each end within `M 2^-51 + 2^-1073` of the exact smallest or largest corner product, with `M` the
product of the operands' largest magnitudes (`mul_near`), since each end is the smallest or
largest of four outward-rounded corners (`Interval.mulEnd_lower`), each within that distance of
its exact corner (`outMul_near` of the interval dot product), and the smallest of four values
changes by at most the largest of their changes (`min4_dist`).  The sum is then the loop of the
interval dot product with these terms, and `step_dist` and `step_arith` of that family give the
distance `k (S_k 2^-49 + 2^-1071)` after `k` terms and the acceptance below `2^898`.  The widening
by `[-r, r]` is one more step with a term of magnitude `r`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### One product -/

theorem min4_dist {x1 x2 x3 x4 y1 y2 y3 y4 e : ℝ} (h1 : |x1 - y1| ≤ e) (h2 : |x2 - y2| ≤ e)
    (h3 : |x3 - y3| ≤ e) (h4 : |x4 - y4| ≤ e) :
    |min (min x1 x2) (min x3 x4) - min (min y1 y2) (min y3 y4)| ≤ e :=
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le h1 h2)) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h3 h4)))

theorem max4_dist {x1 x2 x3 x4 y1 y2 y3 y4 e : ℝ} (h1 : |x1 - y1| ≤ e) (h2 : |x2 - y2| ≤ e)
    (h3 : |x3 - y3| ≤ e) (h4 : |x4 - y4| ≤ e) :
    |max (max x1 x2) (max x3 x4) - max (max y1 y2) (max y3 y4)| ≤ e :=
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((abs_max_sub_max_le_max _ _ _ _).trans
    (max_le h1 h2)) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le h3 h4)))

theorem corner_le {a b c d x y : ℝ} (hx : x = a ∨ x = b) (hy : y = c ∨ y = d) :
    |x * y| ≤ max |a| |b| * max |c| |d| := by
  rw [abs_mul]
  have h1 : |x| ≤ max |a| |b| := by rcases hx with rfl | rfl <;> simp
  have h2 : |y| ≤ max |c| |d| := by rcases hy with rfl | rfl <;> simp
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))

theorem prodLow_abs (a b c d : ℝ) : |prodLow a b c d| ≤ max |a| |b| * max |c| |d| :=
  Library.Numerics.Polynomial.abs_min4 (corner_le (.inl rfl) (.inl rfl))
    (corner_le (.inl rfl) (.inr rfl)) (corner_le (.inr rfl) (.inl rfl))
    (corner_le (.inr rfl) (.inr rfl))

theorem prodHigh_abs (a b c d : ℝ) : |prodHigh a b c d| ≤ max |a| |b| * max |c| |d| :=
  Library.Numerics.Polynomial.abs_max4 (corner_le (.inl rfl) (.inl rfl))
    (corner_le (.inl rfl) (.inr rfl)) (corner_le (.inr rfl) (.inl rfl))
    (corner_le (.inr rfl) (.inr rfl))

/-- The largest magnitude of a product of `X` and `Y`'s ends. -/
noncomputable abbrev mag2 (X Y : Interval) : ℝ :=
  max |value X.lo.toBits| |value X.hi.toBits| * max |value Y.lo.toBits| |value Y.hi.toBits|

/-- **Distance of a product.**  The ends of an accepted product of the interval library lie within
`M 2^-51 + 2^-1073` of the exact smallest and largest corner products. -/
theorem mul_near {X Y : Interval} (h : (mul X Y).status = 0) :
    |value (mul X Y).lo.toBits - prodLow (value X.lo.toBits) (value X.hi.toBits)
        (value Y.lo.toBits) (value Y.hi.toBits)| ≤ mag2 X Y / 2 ^ 51 + 1 / 2 ^ 1073 ∧
      |value (mul X Y).hi.toBits - prodHigh (value X.lo.toBits) (value X.hi.toBits)
        (value Y.lo.toBits) (value Y.hi.toBits)| ≤ mag2 X Y / 2 ^ 51 + 1 / 2 ^ 1073 := by
  have hc : ∀ (up : Bool) (u v : Float), (outMul up u v).status = 0 →
      (u = X.lo ∨ u = X.hi) → (v = Y.lo ∨ v = Y.hi) →
      |value (outMul up u v).value.toBits - value u.toBits * value v.toBits| ≤
        mag2 X Y / 2 ^ 51 + 1 / 2 ^ 1073 := fun up u v hs hu hv => by
    have := outMul_near hs
    have hm := corner_le (a := value X.lo.toBits) (b := value X.hi.toBits)
      (c := value Y.lo.toBits) (d := value Y.hi.toBits) (x := value u.toBits)
      (y := value v.toBits) (by rcases hu with rfl | rfl <;> simp) (by rcases hv with rfl | rfl <;> simp)
    linarith
  unfold mul at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  rw [he]
  unfold mulEnd at hl hh ⊢
  obtain ⟨s1, s2, s3, s4⟩ := extreme_accepted hl
  obtain ⟨t1, t2, t3, t4⟩ := extreme_accepted hh
  have fl := fun {u v : Float} (hs : (outMul false u v).status = 0) => (lower (outMul_accepted hs).2.2).1
  have fh := fun {u v : Float} (hs : (outMul true u v).status = 0) => (upper (outMul_accepted hs).2.2).1
  obtain ⟨-, vl⟩ := extreme_lower hl (fl s1) (fl s2) (fl s3) (fl s4)
  obtain ⟨-, vh⟩ := extreme_upper hh (fh t1) (fh t2) (fh t3) (fh t4)
  refine ⟨?_, ?_⟩
  · show |value (extreme false _ _ _ _).value.toBits - _| ≤ _
    rw [vl]
    exact min4_dist (hc _ _ _ s1 (.inl rfl) (.inl rfl)) (hc _ _ _ s2 (.inl rfl) (.inr rfl))
      (hc _ _ _ s3 (.inr rfl) (.inl rfl)) (hc _ _ _ s4 (.inr rfl) (.inr rfl))
  · show |value (extreme true _ _ _ _).value.toBits - _| ≤ _
    rw [vh]
    exact max4_dist (hc _ _ _ t1 (.inl rfl) (.inl rfl)) (hc _ _ _ t2 (.inl rfl) (.inr rfl))
      (hc _ _ _ t3 (.inr rfl) (.inl rfl)) (hc _ _ _ t4 (.inr rfl) (.inr rfl))

/-- The ends of an accepted product are finite. -/
theorem mul_finite {X Y : Interval} (h : (mul X Y).status = 0) :
    Finite (mul X Y).lo.toBits ∧ Finite (mul X Y).hi.toBits := by
  unfold mul at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  rw [he]
  unfold mulEnd at hl hh ⊢
  obtain ⟨s1, s2, s3, s4⟩ := extreme_accepted hl
  obtain ⟨t1, t2, t3, t4⟩ := extreme_accepted hh
  have fl := fun {u v : Float} (hs : (outMul false u v).status = 0) => (lower (outMul_accepted hs).2.2).1
  have fh := fun {u v : Float} (hs : (outMul true u v).status = 0) => (upper (outMul_accepted hs).2.2).1
  exact ⟨(extreme_lower hl (fl s1) (fl s2) (fl s3) (fl s4)).1,
    (extreme_upper hh (fh t1) (fh t2) (fh t3) (fh t4)).1⟩

/-- A product of accepted intervals with finite ends whose largest corner magnitude is at most
`2^899` is accepted. -/
theorem mul_accepts {X Y : Interval} (sX : X.status = 0) (sY : Y.status = 0)
    (f1 : Finite X.lo.toBits) (f2 : Finite X.hi.toBits) (f3 : Finite Y.lo.toBits)
    (f4 : Finite Y.hi.toBits) (hM : mag2 X Y ≤ 2 ^ 899) : (mul X Y).status = 0 := by
  have hX : Library.Numerics.Polynomial.Bounded X (max |value X.lo.toBits| |value X.hi.toBits|) :=
    ⟨sX, f1, f2, le_max_left _ _, le_max_right _ _⟩
  have hY : Library.Numerics.Polynomial.Bounded Y (max |value Y.lo.toBits| |value Y.hi.toBits|) :=
    ⟨sY, f3, f4, le_max_left _ _, le_max_right _ _⟩
  refine (Library.Numerics.Polynomial.mul_bounded hX hY ?_).1
  rw [Library.Numerics.Polynomial.Rounding.u_eq, Library.Numerics.Polynomial.Rounding.η_eq]
  have h0 : 0 ≤ mag2 X Y := mul_nonneg ((abs_nonneg _).trans (le_max_left _ _))
    ((abs_nonneg _).trans (le_max_left _ _))
  show (1 + 1 / 2 ^ 53) * mag2 X Y + 1 / 2 ^ 1075 < 2 ^ 900
  nlinarith

/-! ### The loop -/

/-- The exact lower end of the first `k` terms. -/
noncomputable def lowS (wlo whi flo fhi : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, prodLow (val wlo i) (val whi i) (val flo i) (val fhi i)

/-- The exact upper end of the first `k` terms. -/
noncomputable def highS (wlo whi flo fhi : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, prodHigh (val wlo i) (val whi i) (val flo i) (val fhi i)

/-- The magnitude of the first `k` terms. -/
noncomputable def magS (wlo whi flo fhi : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, max |val wlo i| |val whi i| * max |val flo i| |val fhi i|

theorem magS_nonneg (wlo whi flo fhi : Array Float) (k : ℕ) : 0 ≤ magS wlo whi flo fhi k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((abs_nonneg _).trans (le_max_left _ _))
    ((abs_nonneg _).trans (le_max_left _ _))

theorem magS_mono (wlo whi flo fhi : Array Float) {k k' : ℕ} (h : k ≤ k') :
    magS wlo whi flo fhi k ≤ magS wlo whi flo fhi k' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ =>
    mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) ((abs_nonneg _).trans (le_max_left _ _))

theorem abs_lowS_le (wlo whi flo fhi : Array Float) (k : ℕ) :
    |lowS wlo whi flo fhi k| ≤ magS wlo whi flo fhi k :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => prodLow_abs _ _ _ _)

theorem abs_highS_le (wlo whi flo fhi : Array Float) (k : ℕ) :
    |highS wlo whi flo fhi k| ≤ magS wlo whi flo fhi k :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => prodHigh_abs _ _ _ _)

/-- An accepted state after `k` terms has ends within `k (S_k 2^-49 + 2^-1071)` of the exact
partial ends. -/
def NearS (wlo whi flo fhi : Array Float) (k : ℕ) (s : Interval) : Prop :=
  s.status = 0 →
    |value s.lo.toBits - lowS wlo whi flo fhi k| ≤
        k * (magS wlo whi flo fhi k / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value s.hi.toBits - highS wlo whi flo fhi k| ≤
        k * (magS wlo whi flo fhi k / 2 ^ 49 + 1 / 2 ^ 1071)

theorem nearS_zero (wlo whi flo fhi : Array Float) : NearS wlo whi flo fhi 0 ⟨0, 0.0, 0.0⟩ :=
  fun _ => by constructor <;> simp [lowS, highS, zero_lit_value.2]

/-- The term at index `k`. -/
abbrev termS (wlo whi flo fhi : Array Float) (k : ℕ) : Interval :=
  mul ⟨0, wlo[k]!, whi[k]!⟩ ⟨0, flo[k]!, fhi[k]!⟩

theorem nearS_step {wlo whi flo fhi : Array Float} {k : ℕ} (hk : k < 2 ^ 29) {s : Interval}
    (h : NearS wlo whi flo fhi k s) :
    NearS wlo whi flo fhi (k + 1) (add s (termS wlo whi flo fhi k)) := by
  intro hs'
  obtain ⟨ss, ts, -⟩ := add_sound hs'
  obtain ⟨el, eh⟩ := h ss
  obtain ⟨dl, dh⟩ := mul_near ts
  have hS0 := magS_nonneg wlo whi flo fhi k
  unfold add at hs' ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted hs'
  rw [he, show magS wlo whi flo fhi (k + 1) = magS wlo whi flo fhi k +
      max |val wlo k| |val whi k| * max |val flo k| |val fhi k| from Finset.sum_range_succ _ _,
    Nat.cast_succ]
  refine ⟨?_, ?_⟩
  · rw [show lowS wlo whi flo fhi (k + 1) = lowS wlo whi flo fhi k +
        prodLow (val wlo k) (val whi k) (val flo k) (val fhi k) from Finset.sum_range_succ _ _]
    exact step_dist hk hS0 (abs_lowS_le _ _ _ _ k) (prodLow_abs _ _ _ _) el dl (outAdd_near h1)
  · rw [show highS wlo whi flo fhi (k + 1) = highS wlo whi flo fhi k +
        prodHigh (val wlo k) (val whi k) (val flo k) (val fhi k) from Finset.sum_range_succ _ _]
    exact step_dist hk hS0 (abs_highS_le _ _ _ _ k) (prodHigh_abs _ _ _ _) eh dh (outAdd_near h2)

theorem sumLoop_near {wlo whi flo fhi : Array Float} (hn : wlo.size ≤ 2 ^ 29) :
    NearS wlo whi flo fhi wlo.size (sumLoop wlo whi flo fhi) := by
  have hw64 : wlo.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  rw [sumLoop_eq]
  have := LeanExe.Dialect.loop_induction (n := wlo.size.toUInt64)
    (init := (⟨0, 0.0, 0.0⟩ : Interval))
    (f := fun j s => add s (mul ⟨0, wlo[j.toNat]!, whi[j.toNat]!⟩ ⟨0, flo[j.toNat]!, fhi[j.toNat]!⟩))
    (NearS wlo whi flo fhi) (nearS_zero wlo whi flo fhi)
    (fun k s hk h => by
      rw [toNat_toUInt64 hw64] at hk
      rw [ofNat_toNat (hk.trans hw64)]
      exact nearS_step (lt_of_lt_of_le hk hn) h)
  rwa [toNat_toUInt64 hw64] at this

/-- An accepted state after `k` terms with finite ends within the distance of `NearS`. -/
def CloseS (wlo whi flo fhi : Array Float) (k : ℕ) (s : Interval) : Prop :=
  s.status = 0 ∧ Finite s.lo.toBits ∧ Finite s.hi.toBits ∧ NearS wlo whi flo fhi k s

theorem closeS_step {wlo whi flo fhi : Array Float} {k : ℕ} (hk : k < 2 ^ 29)
    (hf : Finite wlo[k]!.toBits ∧ Finite whi[k]!.toBits ∧ Finite flo[k]!.toBits ∧
      Finite fhi[k]!.toBits)
    (hm : magS wlo whi flo fhi (k + 1) ≤ 2 ^ 898) {s : Interval} (h : CloseS wlo whi flo fhi k s) :
    CloseS wlo whi flo fhi (k + 1) (add s (termS wlo whi flo fhi k)) := by
  obtain ⟨ss, fsl, fsh, hnear⟩ := h
  obtain ⟨el, eh⟩ := hnear ss
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have hS0 := magS_nonneg wlo whi flo fhi k
  have hSm : magS wlo whi flo fhi (k + 1) = magS wlo whi flo fhi k +
      max |val wlo k| |val whi k| * max |val flo k| |val fhi k| := Finset.sum_range_succ _ _
  have hm0 : 0 ≤ max |val wlo k| |val whi k| * max |val flo k| |val fhi k| :=
    mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) ((abs_nonneg _).trans (le_max_left _ _))
  have ts : (termS wlo whi flo fhi k).status = 0 := mul_accepts rfl rfl f1 f2 f3 f4 (by
    show max |val wlo k| |val whi k| * max |val flo k| |val fhi k| ≤ 2 ^ 899
    linarith)
  obtain ⟨dl, dh⟩ := mul_near ts
  obtain ⟨ftl, fth⟩ := mul_finite ts
  obtain ⟨bl, -⟩ := step_arith hk hS0 (by linarith) (abs_lowS_le _ _ _ _ k) (prodLow_abs _ _ _ _)
    el dl
  obtain ⟨bh, -⟩ := step_arith hk hS0 (by linarith) (abs_highS_le _ _ _ _ k)
    (prodHigh_abs _ _ _ _) eh dh
  obtain ⟨s1, o1, -⟩ := outAdd_close false fsl ftl bl
  obtain ⟨s2, o2, -⟩ := outAdd_close true fsh fth bh
  have he := add_accepted ss ts s1 s2
  refine ⟨by rw [he], by rw [he]; exact o1, by rw [he]; exact o2, nearS_step hk fun _ => ⟨el, eh⟩⟩

theorem sumLoop_close {wlo whi flo fhi : Array Float} (hn : wlo.size ≤ 2 ^ 29)
    (hf : FiniteTerms wlo whi flo fhi) (hm : magS wlo whi flo fhi wlo.size ≤ 2 ^ 898) :
    CloseS wlo whi flo fhi wlo.size (sumLoop wlo whi flo fhi) := by
  have hw64 : wlo.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  rw [sumLoop_eq]
  have := LeanExe.Dialect.loop_induction (n := wlo.size.toUInt64)
    (init := (⟨0, 0.0, 0.0⟩ : Interval))
    (f := fun j s => add s (mul ⟨0, wlo[j.toNat]!, whi[j.toNat]!⟩ ⟨0, flo[j.toNat]!, fhi[j.toNat]!⟩))
    (CloseS wlo whi flo fhi)
    ⟨rfl, zero_lit_value.1, zero_lit_value.1, nearS_zero wlo whi flo fhi⟩
    (fun k s hk h => by
      rw [toNat_toUInt64 hw64] at hk
      rw [ofNat_toNat (hk.trans hw64)]
      exact closeS_step (lt_of_lt_of_le hk hn) (hf k hk)
        ((magS_mono _ _ _ _ hk).trans hm) h)
  rwa [toNat_toUInt64 hw64] at this

/-! ### The widening -/

theorem neg_box {r : Float} (fr : Finite r.toBits) (hr : 0 ≤ value r.toBits) :
    Finite (-r).toBits ∧ |value (-r).toBits - -value r.toBits| ≤
      value r.toBits / 2 ^ 51 + 1 / 2 ^ 1073 ∧ |-value r.toBits| ≤ value r.toBits := by
  obtain ⟨fn, vn⟩ := neg_value fr
  refine ⟨fn, by rw [vn, sub_self, abs_zero]; positivity, by rw [abs_neg, abs_of_nonneg hr]⟩

theorem pos_box {r : Float} (hr : 0 ≤ value r.toBits) :
    |value r.toBits - value r.toBits| ≤ value r.toBits / 2 ^ 51 + 1 / 2 ^ 1073 ∧
      |value r.toBits| ≤ value r.toBits :=
  ⟨by rw [sub_self, abs_zero]; positivity, (abs_of_nonneg hr).le⟩

/-- An accepted widening of a state within the distance of `NearS` after `n < 2^29` terms has
ends within `(n + 1) ((S_n + r) 2^-49 + 2^-1071)` of the exact ends moved by `r`. -/
theorem widen_near {wlo whi flo fhi : Array Float} {n : ℕ} (hn : n < 2 ^ 29) {s : Interval}
    {r : Float} (fr : Finite r.toBits) (hr : 0 ≤ value r.toBits) (h : (widen s r).status = 0)
    (hs : NearS wlo whi flo fhi n s) :
    |value (widen s r).lo.toBits - (lowS wlo whi flo fhi n - value r.toBits)| ≤
        (n + 1) * ((magS wlo whi flo fhi n + value r.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value (widen s r).hi.toBits - (highS wlo whi flo fhi n + value r.toBits)| ≤
        (n + 1) * ((magS wlo whi flo fhi n + value r.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  rw [widen_eq] at h ⊢
  obtain ⟨ss, -, -⟩ := add_sound h
  obtain ⟨el, eh⟩ := hs ss
  have hS0 := magS_nonneg wlo whi flo fhi n
  obtain ⟨-, yl, al⟩ := neg_box fr hr
  obtain ⟨yh, ah⟩ := pos_box hr
  unfold add at h ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted h
  rw [he, sub_eq_add_neg]
  exact ⟨step_dist hn hS0 (abs_lowS_le _ _ _ _ n) al el yl (outAdd_near h1),
    step_dist hn hS0 (abs_highS_le _ _ _ _ n) ah eh yh (outAdd_near h2)⟩

/-- The widening of a state that `CloseS` describes after `n < 2^29` terms, with
`S_n + r ≤ 2^898`, is accepted. -/
theorem widen_accepts {wlo whi flo fhi : Array Float} {n : ℕ} (hn : n < 2 ^ 29) {s : Interval}
    {r : Float} (fr : Finite r.toBits) (hr : 0 ≤ value r.toBits)
    (hm : magS wlo whi flo fhi n + value r.toBits ≤ 2 ^ 898) (hs : CloseS wlo whi flo fhi n s) :
    (widen s r).status = 0 := by
  obtain ⟨ss, fsl, fsh, hnear⟩ := hs
  obtain ⟨el, eh⟩ := hnear ss
  have hS0 := magS_nonneg wlo whi flo fhi n
  obtain ⟨fn, yl, al⟩ := neg_box fr hr
  obtain ⟨yh, ah⟩ := pos_box hr
  obtain ⟨bl, -⟩ := step_arith hn hS0 hm (abs_lowS_le _ _ _ _ n) al el yl
  obtain ⟨bh, -⟩ := step_arith hn hS0 hm (abs_highS_le _ _ _ _ n) ah eh yh
  obtain ⟨s1, -, -⟩ := outAdd_close false fsl fn bl
  obtain ⟨s2, -, -⟩ := outAdd_close true fsh fr bh
  rw [widen_eq, add_accepted (t := (⟨0, -r, r⟩ : Interval)) ss rfl s1 s2]

/-! ### The result -/

theorem sumLow_eq (wlo whi flo fhi : Array Float) :
    sumLow (vec wlo.size wlo) (vec wlo.size whi) (vec wlo.size flo) (vec wlo.size fhi) =
      lowS wlo whi flo fhi wlo.size :=
  Fin.sum_univ_eq_sum_range (fun i => prodLow (val wlo i) (val whi i) (val flo i) (val fhi i)) _

theorem sumHigh_eq (wlo whi flo fhi : Array Float) :
    sumHigh (vec wlo.size wlo) (vec wlo.size whi) (vec wlo.size flo) (vec wlo.size fhi) =
      highS wlo whi flo fhi wlo.size :=
  Fin.sum_univ_eq_sum_range (fun i => prodHigh (val wlo i) (val whi i) (val flo i) (val fhi i)) _

theorem sumMag_eq (wlo whi flo fhi : Array Float) :
    sumMag (vec wlo.size wlo) (vec wlo.size whi) (vec wlo.size flo) (vec wlo.size fhi) =
      magS wlo whi flo fhi wlo.size :=
  Fin.sum_univ_eq_sum_range
    (fun i => max |val wlo i| |val whi i| * max |val flo i| |val fhi i|) _

/-- **Distance.**  For fewer than `2^29` terms, the ends of an accepted result lie within
`(n + 1) ((S + r) 2^-49 + 2^-1071)` of `sumLow - r` and `sumHigh + r`, with `S` the magnitude
`sumMag` of the boxes. -/
theorem weightedSum_near {wlo whi flo fhi : Array Float} {r : Float} (hn : wlo.size < 2 ^ 29)
    (h2 : whi.size < 2 ^ 64) (h3 : flo.size < 2 ^ 64) (h4 : fhi.size < 2 ^ 64)
    (h : (weightedSum wlo whi flo fhi r).status = 0) :
    let res := weightedSum wlo whi flo fhi r
    let n := wlo.size
    let S := sumMag (vec n wlo) (vec n whi) (vec n flo) (vec n fhi)
    |value res.lo.toBits - (sumLow (vec n wlo) (vec n whi) (vec n flo) (vec n fhi) -
        value r.toBits)| ≤ (n + 1) * ((S + value r.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value res.hi.toBits - (sumHigh (vec n wlo) (vec n whi) (vec n flo) (vec n fhi) +
        value r.toBits)| ≤ (n + 1) * ((S + value r.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  intro res n S
  have h1 : wlo.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨hV, -⟩ := weightedSum_sound h1 h2 h3 h4 h
  have hv := (validSum_iff h1 h2 h3 h4).mpr hV
  have hres : res = widen (sumLoop wlo whi flo fhi) r := by
    show weightedSum wlo whi flo fhi r = _
    rw [weightedSum_eq, ite_eq_left hv]
  have h' : (widen (sumLoop wlo whi flo fhi) r).status = 0 := by rw [← hres]; exact h
  have := widen_near hn hV.2.2.2.1 hV.2.2.2.2.1 h' (sumLoop_near hn.le)
  rw [← sumLow_eq, ← sumHigh_eq, ← sumMag_eq, ← hres] at this
  exact this

/-- **Acceptance.**  Valid input of fewer than `2^29` terms with `S + r ≤ 2^898` is accepted. -/
theorem weightedSum_accepts {wlo whi flo fhi : Array Float} {r : Float} (hn : wlo.size < 2 ^ 29)
    (hV : ValidSum wlo whi flo fhi r)
    (hm : sumMag (vec wlo.size wlo) (vec wlo.size whi) (vec wlo.size flo) (vec wlo.size fhi) +
      value r.toBits ≤ 2 ^ 898) :
    (weightedSum wlo whi flo fhi r).status = 0 := by
  have h1 : wlo.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨e2, e3, e4, fr, hr, hall⟩ := hV
  have hv := (validSum_iff h1 (by omega) (by omega) (by omega)).mpr ⟨e2, e3, e4, fr, hr, hall⟩
  rw [weightedSum_eq, ite_eq_left hv]
  rw [sumMag_eq] at hm
  have hf : FiniteTerms wlo whi flo fhi := fun j hj => by
    obtain ⟨f1, f2, f3, f4, -⟩ := hall j hj
    exact ⟨f1, f2, f3, f4⟩
  exact widen_accepts hn fr hr hm
    (sumLoop_close hn.le hf (by linarith))

end Library.Numerics.LinearAlgebra.Interval.Contraction
