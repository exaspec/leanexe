module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Program
public import Library.Numerics.LinearAlgebra.Interval.Contraction.Spec
public import Library.Numerics.LinearAlgebra.Interval.Proof

@[expose] public section

/-!
Soundness of the weighted sum.  `validSum_iff` equates the program's check with `ValidSum`; the
loop invariant states that an accepted partial sum of `k` terms contains `Σ_{i<k} wᵢ fᵢ` for
every weight and value of the first `k` intervals (`sumLoop_sound`), each term by `mul_sound` of
the interval library; and the widening by `[-r, r]` contains every real within `r` of a contained
sum (`widen_contains`).  `weightedSum_sound` states the conditional composition for the program,
and `weightedSum_ends` the inclusion of `[sumLow - r, sumHigh + r]`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)

/-! ### The check -/

theorem validSum_iff {wlo whi flo fhi : Array Float} {r : Float} (h1 : wlo.size < 2 ^ 64)
    (h2 : whi.size < 2 ^ 64) (h3 : flo.size < 2 ^ 64) (h4 : fhi.size < 2 ^ 64) :
    validSum wlo whi flo fhi r = true ↔ ValidSum wlo whi flo fhi r := by
  unfold validSum ValidSum
  simp only
  have hsz : ∀ a : ℕ, a < 2 ^ 64 →
      ((a.toUInt64 == wlo.size.toUInt64) = true ↔ a = wlo.size) := fun a ha =>
    ⟨size_eq_of_toUInt64 ha h1, fun e => by rw [e]; simp⟩
  by_cases hs : (whi.size.toUInt64 == wlo.size.toUInt64 && flo.size.toUInt64 == wlo.size.toUInt64 &&
      fhi.size.toUInt64 == wlo.size.toUInt64 && finite r && decide (0.0 ≤ r)) = true
  · rw [ite_eq_left hs, LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h1]
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨e2, e3⟩, e4⟩, fr⟩, hr⟩ := hs
    rw [finite_iff] at fr
    have hr' := (value_nonneg_iff fr).mp (of_decide_eq_true hr)
    refine ⟨fun H => ⟨(hsz _ h2).mp e2, (hsz _ h3).mp e3, (hsz _ h4).mp e4, fr, hr',
      fun j hj => ?_⟩, fun ⟨_, _, _, _, _, H⟩ k hk => ?_⟩
    · have := H j hj
      rw [ofNat_toNat (hj.trans h1)] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, l1⟩, l2⟩ := this
      rw [finite_iff] at f1 f2 f3 f4
      exact ⟨f1, f2, f3, f4, (le_iff_value f1 f2).mp (of_decide_eq_true l1),
        (le_iff_value f3 f4).mp (of_decide_eq_true l2)⟩
    · rw [ofNat_toNat (hk.trans h1)]
      obtain ⟨f1, f2, f3, f4, l1, l2⟩ := H k hk
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨(finite_iff _).mpr f1, (finite_iff _).mpr f2⟩, (finite_iff _).mpr f3⟩,
        (finite_iff _).mpr f4⟩, decide_eq_true ((le_iff_value f1 f2).mpr l1)⟩,
        decide_eq_true ((le_iff_value f3 f4).mpr l2)⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro e2 e3 e4 fr hr _
    apply hs
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨(hsz _ h2).mpr e2, (hsz _ h3).mpr e3⟩, (hsz _ h4).mpr e4⟩, (finite_iff _).mpr fr⟩,
      decide_eq_true ((value_nonneg_iff fr).mpr hr)⟩

/-! ### The terms and the loop -/

/-- An accepted product of the intervals `[a, b]` and `[c, d]` of finite ends contains `x y` for
every `x` and `y` of them. -/
theorem term_contains {a b c d : Float} (h : (mul ⟨0, a, b⟩ ⟨0, c, d⟩).status = 0)
    (fa : Finite a.toBits) (fb : Finite b.toBits) (fc : Finite c.toBits) (fd : Finite d.toBits)
    {x y : ℝ} (hx1 : value a.toBits ≤ x) (hx2 : x ≤ value b.toBits) (hy1 : value c.toBits ≤ y)
    (hy2 : y ≤ value d.toBits) : Contains (mul ⟨0, a, b⟩ ⟨0, c, d⟩) (x * y) :=
  (mul_sound h).2.2 x y ⟨rfl, fa, fb, hx1, hx2⟩ ⟨rfl, fc, fd, hy1, hy2⟩

/-- The finiteness of the four arrays' elements, which valid input gives. -/
def FiniteTerms (wlo whi flo fhi : Array Float) : Prop :=
  ∀ j < wlo.size, Finite wlo[j]!.toBits ∧ Finite whi[j]!.toBits ∧ Finite flo[j]!.toBits ∧
    Finite fhi[j]!.toBits

theorem sumLoop_eq (wlo whi flo fhi : Array Float) :
    sumLoop wlo whi flo fhi = LeanExe.loop wlo.size.toUInt64 (⟨0, 0.0, 0.0⟩ : Interval) fun j s =>
      add s (mul ⟨0, wlo[j.toNat]!, whi[j.toNat]!⟩ ⟨0, flo[j.toNat]!, fhi[j.toNat]!⟩) := rfl

/-- **The loop invariant.**  An accepted state after `k` terms contains `Σ_{i<k} wᵢ fᵢ` for every
`w` and `f` in the first `k` intervals. -/
theorem sumLoop_sound {wlo whi flo fhi : Array Float} (hn : wlo.size < 2 ^ 64)
    (hf : FiniteTerms wlo whi flo fhi) :
    (sumLoop wlo whi flo fhi).status = 0 → ∀ w f : ℕ → ℝ,
      (∀ i < wlo.size, (value wlo[i]!.toBits ≤ w i ∧ w i ≤ value whi[i]!.toBits) ∧
        (value flo[i]!.toBits ≤ f i ∧ f i ≤ value fhi[i]!.toBits)) →
        Contains (sumLoop wlo whi flo fhi) (∑ i ∈ Finset.range wlo.size, w i * f i) := by
  rw [sumLoop_eq]
  have := LeanExe.Dialect.loop_induction (n := wlo.size.toUInt64)
    (init := (⟨0, 0.0, 0.0⟩ : Interval))
    (f := fun j s => add s (mul ⟨0, wlo[j.toNat]!, whi[j.toNat]!⟩ ⟨0, flo[j.toNat]!, fhi[j.toNat]!⟩))
    (fun k s => s.status = 0 → ∀ w f : ℕ → ℝ,
      (∀ i < k, (value wlo[i]!.toBits ≤ w i ∧ w i ≤ value whi[i]!.toBits) ∧
        (value flo[i]!.toBits ≤ f i ∧ f i ≤ value fhi[i]!.toBits)) →
        Contains s (∑ i ∈ Finset.range k, w i * f i))
    (fun _ _ _ _ => by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨rfl, zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.le, zero_lit_value.2.ge⟩)
    (fun k s hk ih hs w f hz => by
      rw [toNat_toUInt64 hn] at hk
      rw [ofNat_toNat (hk.trans hn)] at hs ⊢
      obtain ⟨h1, h2, hadd⟩ := add_sound hs
      obtain ⟨f1, f2, f3, f4⟩ := hf k hk
      obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ := hz k (by omega)
      rw [Finset.sum_range_succ]
      exact hadd _ _ (ih h1 w f fun i hi => hz i (by omega))
        (term_contains h2 f1 f2 f3 f4 x1 x2 y1 y2))
  rwa [toNat_toUInt64 hn] at this

/-! ### The widening -/

theorem widen_eq (s : Interval) (r : Float) : widen s r = add s ⟨0, -r, r⟩ := rfl

/-- An accepted widening of a state that contains `S` contains every real within `r` of `S`. -/
theorem widen_contains {s : Interval} {r : Float} (h : (widen s r).status = 0)
    (fr : Finite r.toBits) {S : ℝ} (hs : Contains s S) {I : ℝ} (hI : |I - S| ≤ value r.toBits) :
    Contains (widen s r) I := by
  rw [widen_eq] at h ⊢
  obtain ⟨-, -, hadd⟩ := add_sound h
  obtain ⟨fn, vn⟩ := neg_value fr
  have ht : Contains ⟨0, -r, r⟩ (I - S) := by
    obtain ⟨l, u⟩ := abs_le.mp hI
    exact ⟨rfl, fn, fr, by rw [vn]; exact l, u⟩
  have := hadd S (I - S) hs ht
  rwa [add_sub_cancel] at this

/-! ### The result -/

theorem weightedSum_eq (wlo whi flo fhi : Array Float) (r : Float) :
    weightedSum wlo whi flo fhi r =
      if validSum wlo whi flo fhi r then widen (sumLoop wlo whi flo fhi) r else ⟨3, 0.0, 0.0⟩ := rfl

/-- The status of `weightedSum` is 0, 1, or 3, and it is 3 exactly when the input check fails. -/
theorem weightedSum_status (wlo whi flo fhi : Array Float) (r : Float) :
    ((weightedSum wlo whi flo fhi r).status = 0 ∨ (weightedSum wlo whi flo fhi r).status = 1 ∨
        (weightedSum wlo whi flo fhi r).status = 3) ∧
      ((weightedSum wlo whi flo fhi r).status = 3 ↔ validSum wlo whi flo fhi r = false) := by
  rw [weightedSum_eq]
  cases hv : validSum wlo whi flo fhi r
  · simp
  · simp only [ite_true, Bool.true_eq_false, iff_false]
    rcases add_status (sumLoop wlo whi flo fhi) ⟨0, -r, r⟩ with h | h <;>
      simp [widen_eq, h]

/-- **The status of invalid input.**  For arrays of fewer than `2^64` elements, the status is 3
exactly when the input is not `ValidSum`. -/
theorem weightedSum_invalid_iff {wlo whi flo fhi : Array Float} {r : Float}
    (h1 : wlo.size < 2 ^ 64) (h2 : whi.size < 2 ^ 64) (h3 : flo.size < 2 ^ 64)
    (h4 : fhi.size < 2 ^ 64) :
    (weightedSum wlo whi flo fhi r).status = 3 ↔ ¬ValidSum wlo whi flo fhi r := by
  rw [(weightedSum_status wlo whi flo fhi r).2, ← validSum_iff h1 h2 h3 h4]
  simp

/-- The extension of a vector of `Fin n` to the natural numbers, 0 past `n`. -/
noncomputable def ext {n : ℕ} (v : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then v ⟨i, h⟩ else 0

theorem dot_ext {n : ℕ} (w f : Fin n → ℝ) :
    w ⬝ᵥ f = ∑ i ∈ Finset.range n, ext w i * ext f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ext w i * ext f i)]
  simp [dotProduct, ext]

/-- **Soundness.**  An accepted result comes from valid input and contains every real `I` within
`r` of `w ⬝ᵥ f`, for every weight vector `w` and value vector `f` of the input boxes. -/
theorem weightedSum_sound {wlo whi flo fhi : Array Float} {r : Float} (h1 : wlo.size < 2 ^ 64)
    (h2 : whi.size < 2 ^ 64) (h3 : flo.size < 2 ^ 64) (h4 : fhi.size < 2 ^ 64)
    (h : (weightedSum wlo whi flo fhi r).status = 0) :
    ValidSum wlo whi flo fhi r ∧
      ∀ w ∈ Set.Icc (vec wlo.size wlo) (vec wlo.size whi),
      ∀ f ∈ Set.Icc (vec wlo.size flo) (vec wlo.size fhi),
      ∀ I : ℝ, |I - w ⬝ᵥ f| ≤ value r.toBits → Contains (weightedSum wlo whi flo fhi r) I := by
  rw [weightedSum_eq] at h ⊢
  by_cases hv : validSum wlo whi flo fhi r = true
  · rw [ite_eq_left hv] at h ⊢
    have hV := (validSum_iff h1 h2 h3 h4).mp hv
    have hf : FiniteTerms wlo whi flo fhi := fun j hj => by
      obtain ⟨f1, f2, f3, f4, -⟩ := hV.2.2.2.2.2 j hj
      exact ⟨f1, f2, f3, f4⟩
    refine ⟨hV, fun w hw f hfv I hI => ?_⟩
    have hs : (sumLoop wlo whi flo fhi).status = 0 := by
      rw [widen_eq] at h
      exact (add_sound h).1
    have hc := sumLoop_sound h1 hf hs (ext w) (ext f) fun i hi => by
      simp only [ext, hi, dite_true]
      exact ⟨⟨hw.1 ⟨i, hi⟩, hw.2 ⟨i, hi⟩⟩, ⟨hfv.1 ⟨i, hi⟩, hfv.2 ⟨i, hi⟩⟩⟩
    rw [← dot_ext] at hc
    exact widen_contains h hV.2.2.2.1 hc hI
  · rw [ite_eq_right hv] at h
    exact absurd h (by decide)

/-- The boxes of valid input are ordered. -/
theorem boxes_of_valid {wlo whi flo fhi : Array Float} {r : Float}
    (hV : ValidSum wlo whi flo fhi r) :
    vec wlo.size wlo ≤ vec wlo.size whi ∧ vec wlo.size flo ≤ vec wlo.size fhi :=
  ⟨fun j => (hV.2.2.2.2.2 j.val j.isLt).2.2.2.2.1, fun j => (hV.2.2.2.2.2 j.val j.isLt).2.2.2.2.2⟩

/-- **The exact range, widened.**  An accepted result has finite ordered ends, its lower end at
most `sumLow - r` and its upper end at least `sumHigh + r`. -/
theorem weightedSum_ends {wlo whi flo fhi : Array Float} {r : Float} (h1 : wlo.size < 2 ^ 64)
    (h2 : whi.size < 2 ^ 64) (h3 : flo.size < 2 ^ 64) (h4 : fhi.size < 2 ^ 64)
    (h : (weightedSum wlo whi flo fhi r).status = 0) :
    let res := weightedSum wlo whi flo fhi r
    let n := wlo.size
    Finite res.lo.toBits ∧ Finite res.hi.toBits ∧ value res.lo.toBits ≤ value res.hi.toBits ∧
      value res.lo.toBits ≤ sumLow (vec n wlo) (vec n whi) (vec n flo) (vec n fhi) - value r.toBits ∧
      sumHigh (vec n wlo) (vec n whi) (vec n flo) (vec n fhi) + value r.toBits ≤
        value res.hi.toBits := by
  intro res n
  obtain ⟨hV, hc⟩ := weightedSum_sound h1 h2 h3 h4 h
  obtain ⟨hw, hf⟩ := boxes_of_valid hV
  have hr := hV.2.2.2.2.1
  obtain ⟨w1, hw1, f1, hf1, e1⟩ := exists_sumLow hw hf
  obtain ⟨w2, hw2, f2, hf2, e2⟩ := exists_sumHigh hw hf
  have c1 := hc w1 hw1 f1 hf1 (w1 ⬝ᵥ f1 - value r.toBits) (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr])
  have c2 := hc w2 hw2 f2 hf2 (w2 ⬝ᵥ f2 + value r.toBits) (by
    rw [add_sub_cancel_left, abs_of_nonneg hr])
  rw [e1] at c1
  rw [e2] at c2
  have hle : sumLow (vec n wlo) (vec n whi) (vec n flo) (vec n fhi) ≤
      sumHigh (vec n wlo) (vec n whi) (vec n flo) (vec n fhi) :=
    (sumLow_le hw1 hf1).trans (le_sumHigh hw1 hf1)
  exact ⟨c1.2.1, c1.2.2.1, by linarith [c1.2.2.2.1, c2.2.2.2.2], c1.2.2.2.1, c2.2.2.2.2⟩

end Library.Numerics.LinearAlgebra.Interval.Contraction
