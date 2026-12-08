module

public import Library.Numerics.Heat.Program
public import Library.Numerics.Interval.ArithEncloses
public import Library.Numerics.Reductions.Binary64
public import Library.Numerics.Polynomial.Seq
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-!
The interval pieces of the heat checker.  `gridI len N k` encloses the grid point `L k / N`, and
`cellI len N k` every real between the grid points `k` and `k + 1`, which cover `[0, L]`
(`exists_cell`), so no fact about the rounding of the grid's ends enters a proof.  The Horner
loops of `rowI` and `boxI` enclose the partial sums of `Polynomial.hseq` (`horner_loop_encloses`),
and `absorb` keeps the invariant `Good S`: an accepted state holds a finite, nonnegative bound on
the magnitude of every value of `S`.
-/

namespace Library.Numerics.Heat

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds LeanExe.Dialect

theorem encloses_point (f : Float) : Encloses (point f) (value f.toBits) := fun h =>
  (point_sound h).2

theorem encloses_zero : Encloses (point 0.0) 0 := by
  have h := encloses_point 0.0
  rwa [zero_lit_value.2] at h

theorem encloses_rejected (t : ℝ) : Encloses rejected t := fun h => absurd h (by decide)

/-- The conversion of a word of at most `2^53` is exact. -/
theorem encloses_nat {k : UInt64} (h : k.toNat ≤ 2 ^ 53) :
    Encloses (point k.toFloat) (k.toNat : ℝ) := by
  obtain ⟨-, he⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact k h
  have h0 := le_antisymm he (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at h0
  rw [← h0]
  exact encloses_point _

/-! ### Grid points and cells -/

/-- Grid point `k` of `N` cells of `[0, L]`. -/
noncomputable def gridPt (L : ℝ) (N k : ℕ) : ℝ := L * k / N

theorem encloses_gridI (len : Float) {N k : UInt64} (hN : N.toNat ≤ 2 ^ 53)
    (hk : k.toNat ≤ 2 ^ 53) :
    Encloses (gridI len N k) (gridPt (value len.toBits) N.toNat k.toNat) :=
  encloses_div (encloses_mul (encloses_point len) (encloses_nat hk)) (encloses_nat hN)

/-- The hull of an interval of `y` and an interval of `z` encloses every real between them. -/
theorem encloses_hull {a b : Interval} {y z t : ℝ} (ha : Encloses a y) (hb : Encloses b z)
    (hyt : y ≤ t) (htz : t ≤ z) : Encloses (hull a b) t := by
  intro h
  unfold hull at h ⊢
  by_cases hs : (a.status == 0 && b.status == 0) = true
  · rw [ite_eq_left hs] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨-, -, -, hla, -⟩ := ha hs.1
    obtain ⟨-, -, -, -, hub⟩ := hb hs.2
    exact (make_sound h).2.2.2 t (by linarith) (by linarith)
  · rw [ite_eq_right hs] at h
    exact absurd h (by decide)

/-- `t` lies between grid points `k` and `k + 1`. -/
def InCell (L : ℝ) (N k : ℕ) (t : ℝ) : Prop := gridPt L N k ≤ t ∧ t ≤ gridPt L N (k + 1)

theorem encloses_cellI (len : Float) {N k : UInt64} (hN : N.toNat ≤ 2 ^ 16)
    (hk : k.toNat < N.toNat) {t : ℝ} (ht : InCell (value len.toBits) N.toNat k.toNat t) :
    Encloses (cellI len N k) t := by
  have hk1 : (k + 1).toNat = k.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    have := N.toNat_lt
    omega
  exact encloses_hull (encloses_gridI len (by omega) (by omega))
    (encloses_gridI len (by omega) (by omega)) ht.1 (by rw [hk1]; exact ht.2)

/-- Some cell of `N` cells holds `t` when the first end lies at or below it and the last at or
above it, whatever the ends between. -/
theorem exists_bracket {p : ℕ → ℝ} {t : ℝ} {N : ℕ} (hN : 0 < N) (h0 : p 0 ≤ t) (hN' : t ≤ p N) :
    ∃ c < N, p c ≤ t ∧ t ≤ p (c + 1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : p N ≤ t
    · exact ⟨N, by omega, h, hN'⟩
    · rcases Nat.eq_zero_or_pos N with rfl | hpos
      · exact absurd h0 h
      · obtain ⟨c, hc, h1, h2⟩ := ih hpos (le_of_lt (not_le.mp h))
        exact ⟨c, by omega, h1, h2⟩

/-- The cells cover `[0, L]`. -/
theorem exists_cell {L t : ℝ} {N : ℕ} (hN : 0 < N) (h0 : 0 ≤ t) (hL : t ≤ L) :
    ∃ k < N, InCell L N k t := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine exists_bracket hN (by simpa [gridPt] using h0) ?_
  rw [gridPt, mul_div_assoc, div_self hN', mul_one]
  exact hL

/-- The lower grid point of a cell lies in the cell, for `L ≥ 0`. -/
theorem inCell_left {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    InCell L N k (gridPt L N k) := by
  refine ⟨le_rfl, ?_⟩
  unfold gridPt
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  gcongr
  linarith

/-! ### Horner loops -/

/-- The loop of Horner's rule over `N` coefficient intervals `C j` encloses `Σ_{j<N} c j x^j`
for every `x` that `X` encloses, when each `C j` encloses `c j`. -/
theorem horner_loop_encloses {N : UInt64} (hN : 1 ≤ N.toNat) (C : UInt64 → Interval)
    (c : ℕ → ℝ) {X : Interval} {x : ℝ} (hX : Encloses X x)
    (hC : ∀ j : UInt64, j.toNat < N.toNat → Encloses (C j) (c j.toNat)) :
    Encloses (LeanExe.loop (N - 1) (C (N - 1)) fun k acc => add (mul X acc) (C (N - 2 - k)))
      (∑ j ∈ Finset.range N.toNat, c j * x ^ j) := by
  have h1 : (N - 1).toNat = N.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hN)]
    simp
  have hl := loop_induction (n := N - 1) (init := C (N - 1))
    (f := fun k acc => add (mul X acc) (C (N - 2 - k)))
    (fun k s => Encloses s (Library.Numerics.Polynomial.hseq c (N.toNat - 1) x k))
    (by
      rw [Library.Numerics.Polynomial.hseq_zero, ← h1]
      exact hC _ (by rw [h1]; omega))
    (fun k s hk hs => by
      rw [h1] at hk
      have hk' : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat']
        have := N.toNat_lt
        omega
      have h2 : (N - 2 - UInt64.ofNat k).toNat = N.toNat - 1 - 1 - k := by
        have hlt := N.toNat_lt
        rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le]
        · simp [hk']
          omega
        · rw [UInt64.le_iff_toNat_le]; simp; omega
        · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le]
          · simp [hk']; omega
          · rw [UInt64.le_iff_toNat_le]; simp; omega
      rw [Library.Numerics.Polynomial.hseq_succ _ _ _ (by omega)]
      refine encloses_add (encloses_mul hX hs) ?_
      rw [← h2]
      exact hC _ (by rw [h2]; omega))
  rw [h1, Library.Numerics.Polynomial.hseq_full, Nat.sub_add_cancel hN] at hl
  exact hl

/-! ### The running maximum -/

/-- An accepted state holds a finite, nonnegative bound on the magnitude of every value of `S`. -/
def Good (S : ℝ → Prop) (s : Bool × Float) : Prop :=
  s.1 = true → Finite s.2.toBits ∧ 0 ≤ value s.2.toBits ∧ ∀ y, S y → |y| ≤ value s.2.toBits

theorem good_start : Good (fun _ => False) (true, 0.0) := fun _ =>
  ⟨zero_lit_value.1, zero_lit_value.2.ge, fun _ h => h.elim⟩

theorem Good.mono {S S' : ℝ → Prop} {s : Bool × Float} (h : Good S s) (hS : ∀ y, S' y → S y) :
    Good S' s := fun hs => by
  obtain ⟨a, b, c⟩ := h hs
  exact ⟨a, b, fun y hy => c y (hS y hy)⟩

/-- `absorb` adds the values that an interval encloses, given one of them. -/
theorem good_absorb {S S' : ℝ → Prop} {s : Bool × Float} {I : Interval} (hs : Good S s)
    (hI : ∀ y, S' y → Encloses I y) {y₀ : ℝ} (hy₀ : S' y₀) :
    Good (fun y => S y ∨ S' y) (absorb s I) := by
  intro ha
  unfold absorb mag at ha ⊢
  by_cases hc : (s.1 && I.status == 0) = true
  · rw [ite_eq_left hc]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hf, h0, hb⟩ := hs hc.1
    obtain ⟨-, hlo, hhi, -, -⟩ := hI y₀ hy₀ hc.2
    obtain ⟨hnf, hnv⟩ := neg_value hlo
    obtain ⟨hmf, hmv⟩ := fmax_value hnf hhi
    obtain ⟨hrf, hrv⟩ := fmax_value hf hmf
    refine ⟨hrf, ?_, ?_⟩
    · rw [hrv]; exact le_max_of_le_left h0
    · intro y hy
      rw [hrv]
      rcases hy with hy | hy
      · exact le_max_of_le_left (hb y hy)
      · obtain ⟨-, -, -, l, u⟩ := hI y hy hc.2
        rw [hmv, hnv]
        refine le_max_of_le_right (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [le_max_left (-value I.lo.toBits) (value I.hi.toBits)]
        · linarith [le_max_right (-value I.lo.toBits) (value I.hi.toBits)]
  · rw [ite_eq_right hc] at ha
    exact absurd ha (by simp)

/-- `absorb2` adds the values that two intervals enclose, given one of them. -/
theorem good_absorb2 {S S' : ℝ → Prop} {s : Bool × Float} {I J : Interval} (hs : Good S s)
    (hI : ∀ y, S' y → Encloses I y) (hJ : ∀ y, S' y → Encloses J y) {y₀ : ℝ} (hy₀ : S' y₀) :
    Good (fun y => S y ∨ S' y) (absorb2 s I J) := by
  intro ha
  unfold absorb2 mag at ha ⊢
  by_cases hc : (s.1 && I.status == 0 && J.status == 0) = true
  · rw [ite_eq_left hc]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨h1, hIs⟩, hJs⟩ := hc
    obtain ⟨hf, h0, hb⟩ := hs h1
    obtain ⟨-, hlo, hhi, -, -⟩ := hI y₀ hy₀ hIs
    obtain ⟨-, hlo', hhi', -, -⟩ := hJ y₀ hy₀ hJs
    obtain ⟨hnf, hnv⟩ := neg_value hlo
    obtain ⟨hnf', hnv'⟩ := neg_value hlo'
    obtain ⟨hmf, hmv⟩ := fmax_value hnf hhi
    obtain ⟨hmf', hmv'⟩ := fmax_value hnf' hhi'
    obtain ⟨hnf2, hnv2⟩ := fmin_value hmf hmf'
    obtain ⟨hrf, hrv⟩ := fmax_value hf hnf2
    refine ⟨hrf, ?_, ?_⟩
    · rw [hrv]; exact le_max_of_le_left h0
    · intro y hy
      rw [hrv]
      rcases hy with hy | hy
      · exact le_max_of_le_left (hb y hy)
      · obtain ⟨-, -, -, l, u⟩ := hI y hy hIs
        obtain ⟨-, -, -, l', u'⟩ := hJ y hy hJs
        rw [hnv2, hmv, hmv', hnv, hnv']
        refine le_max_of_le_right (le_min (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩))
        · linarith [le_max_left (-value I.lo.toBits) (value I.hi.toBits)]
        · linarith [le_max_right (-value I.lo.toBits) (value I.hi.toBits)]
        · linarith [le_max_left (-value J.lo.toBits) (value J.hi.toBits)]
        · linarith [le_max_right (-value J.lo.toBits) (value J.hi.toBits)]
  · rw [ite_eq_right hc] at ha
    exact absurd ha (by simp)

end Library.Numerics.Heat
