module

public import Library.Numerics.LinearAlgebra.Interval.Program
public import Library.Numerics.LinearAlgebra.Interval.Spec
public import Library.Numerics.Interval.ArithEncloses
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
Soundness of the interval dot product.  `validDot_iff` equates the program's input check with
`Valid`, `dotTerm_sound` bounds one sign-selected term by the products with the ends of its
interval, and the loop invariant states that an accepted partial sum of `k` terms contains
`Σ_{i<k} wᵢ zᵢ` for every `z` in the first `k` intervals (`loop_sound`).  `intervalDot_sound`
states the result for the vectors and the box of the specification, and `intervalDot_ends` the
inclusion of the exact range.
-/

namespace Library.Numerics.LinearAlgebra.Interval

open Library.Numerics.Bounds Library.Numerics.Interval
open CodeLib.IEEE64 (value Finite)

theorem toNat_toUInt64 {n : ℕ} (h : n < 2 ^ 64) : n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)

theorem ofNat_toNat {k : ℕ} (h : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k :=
  UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)

theorem size_eq_of_toUInt64 {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (a.toUInt64 == b.toUInt64) = true) : a = b := by
  have := congrArg UInt64.toNat (beq_iff_eq.mp h)
  rwa [toNat_toUInt64 ha, toNat_toUInt64 hb] at this

/-! ### The input check -/

theorem validDot_iff {w lo hi : Array Float} (hw : w.size < 2 ^ 64) (hl : lo.size < 2 ^ 64)
    (hh : hi.size < 2 ^ 64) : validDot w lo hi = true ↔ Valid w lo hi := by
  unfold validDot Valid
  simp only
  by_cases hs : (lo.size.toUInt64 == w.size.toUInt64 && hi.size.toUInt64 == w.size.toUInt64) = true
  · rw [ite_eq_left hs, LeanExe.Dialect.loop_and_iff, toNat_toUInt64 hw]
    simp only [Bool.and_eq_true] at hs
    have e1 := size_eq_of_toUInt64 hl hw hs.1
    have e2 := size_eq_of_toUInt64 hh hw hs.2
    refine ⟨fun h => ⟨e1, e2, fun i hi => ?_⟩, fun ⟨_, _, h⟩ k hk => ?_⟩
    · have := h i hi
      rw [ofNat_toNat (hi.trans hw)] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨⟨fw, fl⟩, fh⟩, hle⟩ := this
      rw [finite_iff] at fw fl fh
      exact ⟨fw, fl, fh, (le_iff_value fl fh).mp (of_decide_eq_true hle)⟩
    · rw [ofNat_toNat (hk.trans hw)]
      obtain ⟨fw, fl, fh, hle⟩ := h k hk
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨(finite_iff _).mpr fw, (finite_iff _).mpr fl⟩, (finite_iff _).mpr fh⟩,
        decide_eq_true ((le_iff_value fl fh).mpr hle)⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro e1 e2 _
    apply hs
    simp [e1, e2]

/-! ### One term -/

theorem value_nonneg_iff {w : Float} (hw : Finite w.toBits) :
    (0.0 : Float) ≤ w ↔ 0 ≤ value w.toBits := by
  rw [le_iff_value zero_lit_value.1 hw, zero_lit_value.2]

/-- An accepted term has finite operands and finite ends, its lower end is at most the product of
the weight with the end of `[l, u]` that gives the smaller product, and its upper end is at least
the product with the other end. -/
theorem dotTerm_sound {w l u : Float} (h : (dotTerm w l u).status = 0) :
    Finite w.toBits ∧ Finite l.toBits ∧ Finite u.toBits ∧ Finite (dotTerm w l u).lo.toBits ∧
      Finite (dotTerm w l u).hi.toBits ∧
      value (dotTerm w l u).lo.toBits ≤
        value w.toBits * (if 0 ≤ value w.toBits then value l.toBits else value u.toBits) ∧
      value w.toBits * (if 0 ≤ value w.toBits then value u.toBits else value l.toBits) ≤
        value (dotTerm w l u).hi.toBits := by
  unfold dotTerm at h ⊢
  by_cases hw : (0.0 : Float) ≤ w
  · rw [ite_eq_left hw] at h ⊢
    obtain ⟨-, hl, hh, he⟩ := join_accepted h
    obtain ⟨fw, fl, sl⟩ := outMul_accepted hl
    obtain ⟨-, fu, sh⟩ := outMul_accepted hh
    obtain ⟨fl', bl⟩ := lower sl
    obtain ⟨fh', bh⟩ := upper sh
    have hw0 := (value_nonneg_iff fw).mp hw
    rw [he]
    simp only [hw0, ite_true]
    exact ⟨fw, fl, fu, fl', fh', bl, bh⟩
  · rw [ite_eq_right hw] at h ⊢
    obtain ⟨-, hl, hh, he⟩ := join_accepted h
    obtain ⟨fw, fu, sl⟩ := outMul_accepted hl
    obtain ⟨-, fl, sh⟩ := outMul_accepted hh
    obtain ⟨fl', bl⟩ := lower sl
    obtain ⟨fh', bh⟩ := upper sh
    have hw0 : ¬0 ≤ value w.toBits := fun h' => hw ((value_nonneg_iff fw).mpr h')
    rw [he]
    simp only [hw0, ite_false]
    exact ⟨fw, fl, fu, fl', fh', bl, bh⟩

/-- An accepted term contains `w z` for every `z` in `[l, u]`. -/
theorem dotTerm_contains {w l u : Float} (h : (dotTerm w l u).status = 0) {z : ℝ}
    (hl : value l.toBits ≤ z) (hu : z ≤ value u.toBits) :
    Contains (dotTerm w l u) (value w.toBits * z) := by
  obtain ⟨-, -, -, f1, f2, b1, b2⟩ := dotTerm_sound h
  obtain ⟨m1, m2⟩ := mul_sel (w := value w.toBits) hl hu
  exact ⟨h, f1, f2, b1.trans m1, m2.trans b2⟩

/-! ### The loop -/

/-- The loop of `intervalDot`. -/
def dotLoop (w lo hi : Array Float) : Interval :=
  LeanExe.loop w.size.toUInt64 (⟨0, 0.0, 0.0⟩ : Interval) fun i s =>
    add s (dotTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!)

theorem intervalDot_eq (w lo hi : Array Float) :
    intervalDot w lo hi = if validDot w lo hi then dotLoop w lo hi else ⟨3, 0.0, 0.0⟩ := rfl

theorem add_status (a b : Interval) : (add a b).status = 0 ∨ (add a b).status = 1 := by
  unfold add join
  split <;> simp

theorem dotLoop_status (w lo hi : Array Float) :
    (dotLoop w lo hi).status = 0 ∨ (dotLoop w lo hi).status = 1 :=
  LeanExe.Dialect.loop_induction (n := w.size.toUInt64) (init := (⟨0, 0.0, 0.0⟩ : Interval))
    (f := fun i s => add s (dotTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!))
    (fun _ s => s.status = 0 ∨ s.status = 1) (Or.inl rfl) (fun _ _ _ _ => add_status _ _)

/-- **The loop invariant.**  An accepted state after `k` terms contains `Σ_{i<k} wᵢ zᵢ` for every
`z` with `zᵢ` in the `i`-th interval for `i < k`. -/
theorem loop_sound (w lo hi : Array Float) (hw : w.size < 2 ^ 64) :
    (dotLoop w lo hi).status = 0 → ∀ z : ℕ → ℝ,
      (∀ i < w.size, value lo[i]!.toBits ≤ z i ∧ z i ≤ value hi[i]!.toBits) →
        Contains (dotLoop w lo hi) (∑ i ∈ Finset.range w.size, value w[i]!.toBits * z i) := by
  unfold dotLoop
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64)
    (init := (⟨0, 0.0, 0.0⟩ : Interval))
    (f := fun i s => add s (dotTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!))
    (fun k s => s.status = 0 → ∀ z : ℕ → ℝ,
      (∀ i < k, value lo[i]!.toBits ≤ z i ∧ z i ≤ value hi[i]!.toBits) →
        Contains s (∑ i ∈ Finset.range k, value w[i]!.toBits * z i))
    (fun _ _ _ => by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨rfl, zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.le,
        zero_lit_value.2.ge⟩)
    (fun k s hk ih hs z hz => by
      rw [toNat_toUInt64 hw] at hk
      rw [ofNat_toNat (hk.trans hw)] at hs ⊢
      obtain ⟨h1, h2, hadd⟩ := add_sound hs
      rw [Finset.sum_range_succ]
      exact hadd _ _ (ih h1 z fun i hi => hz i (by omega))
        (dotTerm_contains h2 (hz k (by omega)).1 (hz k (by omega)).2))
  rwa [toNat_toUInt64 hw] at this

/-! ### The result -/

/-- The status of `intervalDot` is 0, 1, or 3, and it is 3 exactly when the input check fails. -/
theorem intervalDot_status (w lo hi : Array Float) :
    ((intervalDot w lo hi).status = 0 ∨ (intervalDot w lo hi).status = 1 ∨
        (intervalDot w lo hi).status = 3) ∧
      ((intervalDot w lo hi).status = 3 ↔ validDot w lo hi = false) := by
  rw [intervalDot_eq]
  cases hv : validDot w lo hi
  · simp
  · simp only [ite_true, Bool.true_eq_false, iff_false]
    rcases dotLoop_status w lo hi with h | h <;> simp [h]

/-- The dot product of `vec n w` with `z` as a sum over `Finset.range n`. -/
theorem dot_eq_range {n : ℕ} (w : Array Float) (z : Fin n → ℝ) :
    vec n w ⬝ᵥ z = ∑ i ∈ Finset.range n,
      value w[i]!.toBits * (fun i => if h : i < n then z ⟨i, h⟩ else 0) i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [dotProduct, vec]

/-- **Soundness.**  An accepted result comes from valid input and contains `w ⬝ᵥ z` for every `z`
in the box of the input intervals. -/
theorem intervalDot_sound {w lo hi : Array Float} (hw : w.size < 2 ^ 64) (hl : lo.size < 2 ^ 64)
    (hh : hi.size < 2 ^ 64) (h : (intervalDot w lo hi).status = 0) :
    Valid w lo hi ∧ ∀ z ∈ Set.Icc (vec w.size lo) (vec w.size hi),
      Contains (intervalDot w lo hi) (vec w.size w ⬝ᵥ z) := by
  rw [intervalDot_eq] at h ⊢
  by_cases hv : validDot w lo hi = true
  · rw [ite_eq_left hv] at h ⊢
    refine ⟨(validDot_iff hw hl hh).mp hv, fun z hz => ?_⟩
    have hc := loop_sound w lo hi hw h (fun i => if h : i < w.size then z ⟨i, h⟩ else 0)
      fun i hi => by
        simp only [hi, dite_true]
        exact ⟨hz.1 ⟨i, hi⟩, hz.2 ⟨i, hi⟩⟩
    rwa [dot_eq_range]
  · rw [ite_eq_right hv] at h
    exact absurd h (by decide)

/-- The ends of the box are ordered for valid input. -/
theorem vec_le_of_valid {w lo hi : Array Float} (h : Valid w lo hi) :
    vec w.size lo ≤ vec w.size hi := fun i => (h.2.2 i.val i.isLt).2.2.2

/-- **The exact range.**  An accepted result has finite ends, its lower end is at most `lowerEnd`
and its upper end at least `upperEnd`, so it contains the image of the box. -/
theorem intervalDot_ends {w lo hi : Array Float} (hw : w.size < 2 ^ 64) (hl : lo.size < 2 ^ 64)
    (hh : hi.size < 2 ^ 64) (h : (intervalDot w lo hi).status = 0) :
    Finite (intervalDot w lo hi).lo.toBits ∧ Finite (intervalDot w lo hi).hi.toBits ∧
      value (intervalDot w lo hi).lo.toBits ≤
        lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi) ∧
      upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi) ≤
        value (intervalDot w lo hi).hi.toBits := by
  obtain ⟨hv, hc⟩ := intervalDot_sound hw hl hh h
  have hle := vec_le_of_valid hv
  have c1 := hc _ (lowPoint_mem (w := vec w.size w) hle)
  have c2 := hc _ (highPoint_mem (w := vec w.size w) hle)
  rw [dot_lowPoint] at c1
  rw [dot_highPoint] at c2
  exact ⟨c1.2.1, c1.2.2.1, c1.2.2.2.1, c2.2.2.2.2⟩

/-- The empty input gives the point 0. -/
theorem intervalDot_empty : intervalDot #[] #[] #[] = ⟨0, 0.0, 0.0⟩ := by
  have h0 : (#[] : Array Float).size.toUInt64 = 0 := rfl
  have hl : ∀ {α : Type} (init : α) (f : UInt64 → α → α), LeanExe.loop 0 init f = init :=
    fun init _ => Nat.fold_zero _ init
  unfold intervalDot validDot
  simp only [h0, hl]
  rfl

end Library.Numerics.LinearAlgebra.Interval
