module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Budget
public import Library.Numerics.LinearAlgebra.Interval.Channel.Proof
public import Library.Numerics.Reductions.Binary64

@[expose] public section

/-!
Soundness of `chanAffine32`.  For output `e = i s + k`, the program's three loops are left-to-right
sums of rounded products of the row's weights with the sign-selected ends and of the weights'
magnitudes with the larger magnitude of each interval (`loop_lo`, `loop_hi`, `loop_mag`), so
`Library.Numerics.Reductions.Binary32.dot_bound` bounds their errors by `err n S` against the
exact ends and the magnitude of the coordinate (`row_sums`).  `lower_end` and `upper_end` then
give the packed ends.  `ok_iff` and `accept_iff` equate the program's checks with `Accepts`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

open CodeLib.IEEE32 (value Finite)
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open LeanExe.ProofKit
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### The terms of row `i` and box `k`, zero beyond `n` -/

/-- Weight `c` of row `i`. -/
def xw (W : Array Float32) (n i c : ℕ) : Float32 := if c < n then W[i * n + c]! else 0.0

/-- The end of interval `c` of box `k` that the sign of weight `c` selects for the lower end. -/
def ylo (W lo hi : Array Float32) (n s i k c : ℕ) : Float32 :=
  if c < n then (if 0.0 ≤ W[i * n + c]! then lo[c * s + k]! else hi[c * s + k]!) else 0.0

/-- The end selected for the upper end. -/
def yhi (W lo hi : Array Float32) (n s i k c : ℕ) : Float32 :=
  if c < n then (if 0.0 ≤ W[i * n + c]! then hi[c * s + k]! else lo[c * s + k]!) else 0.0

/-- The magnitude of weight `c`. -/
def xa (W : Array Float32) (n i c : ℕ) : Float32 := if c < n then W[i * n + c]!.abs else 0.0

/-- The larger magnitude of the ends of interval `c` of box `k`. -/
def ym (lo hi : Array Float32) (n s k c : ℕ) : Float32 :=
  if c < n then
    (if lo[c * s + k]!.abs ≤ hi[c * s + k]!.abs then hi[c * s + k]!.abs else lo[c * s + k]!.abs)
  else 0.0

theorem zero_val : Finite (0.0 : Float32).toBits ∧ v32 0.0 = 0 := by
  have hb : (0.0 : Float32).toBits = 0 := by decide +kernel
  unfold v32
  rw [hb]
  exact ⟨by unfold CodeLib.IEEE32.Finite; decide +kernel, by simp [value]; decide +kernel⟩

/-- The row facts that the checks give. -/
def RowOk (W lo hi : Array Float32) (n s i k : ℕ) : Prop :=
  ∀ j < n, Small W[i * n + j]! ∧ Small lo[j * s + k]! ∧ Small hi[j * s + k]! ∧
    v32 lo[j * s + k]! ≤ v32 hi[j * s + k]!

theorem term_vals {W lo hi : Array Float32} {n s i k : ℕ} (h : RowOk W lo hi n s i k) (c : ℕ) :
    Finite (xw W n i c).toBits ∧ Finite (ylo W lo hi n s i k c).toBits ∧
      Finite (yhi W lo hi n s i k c).toBits ∧ Finite (xa W n i c).toBits ∧
      Finite (ym lo hi n s k c).toBits ∧
      v32 (xw W n i c) = (if c < n then v32 W[i * n + c]! else 0) ∧
      v32 (ylo W lo hi n s i k c) = (if c < n then
        (if 0 ≤ v32 W[i * n + c]! then v32 lo[c * s + k]! else v32 hi[c * s + k]!) else 0) ∧
      v32 (yhi W lo hi n s i k c) = (if c < n then
        (if 0 ≤ v32 W[i * n + c]! then v32 hi[c * s + k]! else v32 lo[c * s + k]!) else 0) ∧
      v32 (xa W n i c) = (if c < n then |v32 W[i * n + c]!| else 0) ∧
      v32 (ym lo hi n s k c) = (if c < n then
        max |v32 lo[c * s + k]!| |v32 hi[c * s + k]!| else 0) := by
  obtain ⟨f0, v0⟩ := zero_val
  by_cases hc : c < n
  · obtain ⟨⟨fw, -⟩, ⟨fl, -⟩, ⟨fh, -⟩, -⟩ := h c hc
    obtain ⟨faw, vaw⟩ := abs_val fw
    obtain ⟨fal, val⟩ := abs_val fl
    obtain ⟨fah, vah⟩ := abs_val fh
    have hsign : (0.0 : Float32) ≤ W[i * n + c]! ↔ 0 ≤ v32 W[i * n + c]! := by
      rw [le_val f0 fw, v0]
    have hmag : lo[c * s + k]!.abs ≤ hi[c * s + k]!.abs ↔
        |v32 lo[c * s + k]!| ≤ |v32 hi[c * s + k]!| := by
      rw [le_val fal fah, val, vah]
    have ex : xw W n i c = W[i * n + c]! := by simp [xw, hc]
    have el : ylo W lo hi n s i k c =
        (if 0.0 ≤ W[i * n + c]! then lo[c * s + k]! else hi[c * s + k]!) := by simp [ylo, hc]
    have eh : yhi W lo hi n s i k c =
        (if 0.0 ≤ W[i * n + c]! then hi[c * s + k]! else lo[c * s + k]!) := by simp [yhi, hc]
    have ea : xa W n i c = W[i * n + c]!.abs := by simp [xa, hc]
    have em : ym lo hi n s k c = (if lo[c * s + k]!.abs ≤ hi[c * s + k]!.abs then
        hi[c * s + k]!.abs else lo[c * s + k]!.abs) := by simp [ym, hc]
    rw [ex, el, eh, ea, em, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
    refine ⟨fw, ?_, ?_, faw, ?_, rfl, ?_, ?_, vaw, ?_⟩
    · split_ifs <;> assumption
    · split_ifs <;> assumption
    · split_ifs <;> assumption
    · by_cases hs : 0 ≤ v32 W[i * n + c]!
      · rw [ite_eq_left (hsign.mpr hs), ite_eq_left hs]
      · rw [ite_eq_right (fun h' => hs (hsign.mp h')), ite_eq_right hs]
    · by_cases hs : 0 ≤ v32 W[i * n + c]!
      · rw [ite_eq_left (hsign.mpr hs), ite_eq_left hs]
      · rw [ite_eq_right (fun h' => hs (hsign.mp h')), ite_eq_right hs]
    · by_cases hm : |v32 lo[c * s + k]!| ≤ |v32 hi[c * s + k]!|
      · rw [ite_eq_left (hmag.mpr hm), vah, max_eq_right hm]
      · rw [ite_eq_right (fun h' => hm (hmag.mp h')), val, max_eq_left (le_of_lt (not_le.mp hm))]
  · simp only [xw, ylo, yhi, xa, ym, hc, ite_false]
    exact ⟨f0, f0, f0, f0, f0, v0, v0, v0, v0, v0⟩

/-! ### The loops as folds -/

theorem loop_lo (W lo hi : Array Float32) (N S I K : UInt64) (i k : ℕ)
    (hI : ∀ j < N.toNat, (I * N + UInt64.ofNat j).toNat = i * N.toNat + j)
    (hK : ∀ j < N.toNat, (UInt64.ofNat j * S + K).toNat = j * S.toNat + k) :
    LeanExe.loop N 0.0 (fun j acc => acc + W[(I * N + j).toNat]! *
        (if 0.0 ≤ W[(I * N + j).toNat]! then lo[(j * S + K).toNat]! else hi[(j * S + K).toNat]!)) =
      (List.range N.toNat).foldl (fun acc c =>
        acc + xw W N.toNat i c * ylo W lo hi N.toNat S.toNat i k c) 0.0 := by
  rw [Library.Numerics.Reductions.Binary64.loop_eq_foldl]
  refine List.foldl_ext _ _ _ fun acc c hc => ?_
  have hc' := List.mem_range.mp hc
  simp only [xw, ylo, hc', ite_true, hI c hc', hK c hc']

theorem loop_hi (W lo hi : Array Float32) (N S I K : UInt64) (i k : ℕ)
    (hI : ∀ j < N.toNat, (I * N + UInt64.ofNat j).toNat = i * N.toNat + j)
    (hK : ∀ j < N.toNat, (UInt64.ofNat j * S + K).toNat = j * S.toNat + k) :
    LeanExe.loop N 0.0 (fun j acc => acc + W[(I * N + j).toNat]! *
        (if 0.0 ≤ W[(I * N + j).toNat]! then hi[(j * S + K).toNat]! else lo[(j * S + K).toNat]!)) =
      (List.range N.toNat).foldl (fun acc c =>
        acc + xw W N.toNat i c * yhi W lo hi N.toNat S.toNat i k c) 0.0 := by
  rw [Library.Numerics.Reductions.Binary64.loop_eq_foldl]
  refine List.foldl_ext _ _ _ fun acc c hc => ?_
  have hc' := List.mem_range.mp hc
  simp only [xw, yhi, hc', ite_true, hI c hc', hK c hc']

theorem loop_mag (W lo hi : Array Float32) (N S I K : UInt64) (i k : ℕ)
    (hI : ∀ j < N.toNat, (I * N + UInt64.ofNat j).toNat = i * N.toNat + j)
    (hK : ∀ j < N.toNat, (UInt64.ofNat j * S + K).toNat = j * S.toNat + k) :
    LeanExe.loop N 0.0 (fun j acc => acc + W[(I * N + j).toNat]!.abs *
        (if lo[(j * S + K).toNat]!.abs ≤ hi[(j * S + K).toNat]!.abs then hi[(j * S + K).toNat]!.abs
          else lo[(j * S + K).toNat]!.abs)) =
      (List.range N.toNat).foldl (fun acc c =>
        acc + xa W N.toNat i c * ym lo hi N.toNat S.toNat k c) 0.0 := by
  rw [Library.Numerics.Reductions.Binary64.loop_eq_foldl]
  refine List.foldl_ext _ _ _ fun acc c hc => ?_
  have hc' := List.mem_range.mp hc
  simp only [xa, ym, hc', ite_true, hI c hc', hK c hc']

/-! ### The sums against the exact ends -/

/-- The row of the matrix and the box as real vectors. -/
theorem sum_range_fin (n : ℕ) (f : ℕ → ℝ) :
    ∑ c ∈ Finset.range n, (if c < n then f c else 0) = ∑ j : Fin n, f j.val := by
  rw [Finset.sum_congr rfl fun c hc => ite_eq_left (Finset.mem_range.mp hc), ← Fin.sum_univ_eq_sum_range]

theorem row_sums {W lo hi : Array Float32} {m n s i k : ℕ} (hix : i < m) (hn : n < 2 ^ 16)
    (h : RowOk W lo hi n s i k) :
    let M := mat32 m n W
    let l := col32 s k n lo
    let u := col32 s k n hi
    let S := magnitude (M ⟨i, hix⟩) l u
    0 ≤ S ∧ S ≤ 2 ^ 116 ∧ |lowerEnd (M ⟨i, hix⟩) l u| ≤ S ∧ |upperEnd (M ⟨i, hix⟩) l u| ≤ S ∧
      Finite ((List.range n).foldl (fun acc c =>
        acc + xw W n i c * ylo W lo hi n s i k c) 0.0).toBits ∧
      |v32 ((List.range n).foldl (fun acc c => acc + xw W n i c * ylo W lo hi n s i k c) 0.0) -
        lowerEnd (M ⟨i, hix⟩) l u| ≤ err n S ∧
      Finite ((List.range n).foldl (fun acc c =>
        acc + xw W n i c * yhi W lo hi n s i k c) 0.0).toBits ∧
      |v32 ((List.range n).foldl (fun acc c => acc + xw W n i c * yhi W lo hi n s i k c) 0.0) -
        upperEnd (M ⟨i, hix⟩) l u| ≤ err n S ∧
      Finite ((List.range n).foldl (fun acc c =>
        acc + xa W n i c * ym lo hi n s k c) 0.0).toBits ∧
      |v32 ((List.range n).foldl (fun acc c => acc + xa W n i c * ym lo hi n s k c) 0.0) - S| ≤
        err n S := by
  intro M l u S
  have tv := term_vals h
  -- the terms' values as functions of the index below `n`
  have hS : S = ∑ c ∈ Finset.range n, |v32 (xa W n i c) * v32 (ym lo hi n s k c)| := by
    rw [show S = ∑ j : Fin n, |v32 W[i * n + j.val]!| *
        max |v32 lo[j.val * s + k]!| |v32 hi[j.val * s + k]!| from rfl, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc' := j.isLt
    obtain ⟨-, -, -, -, -, -, -, -, h1, h2⟩ := tv j.val
    have hm0 : 0 ≤ max |v32 lo[j.val * s + k]!| |v32 hi[j.val * s + k]!| :=
      le_trans (abs_nonneg _) (le_max_left _ _)
    rw [h1, h2, ite_eq_left hc', ite_eq_left hc', abs_mul, abs_abs, abs_of_nonneg hm0]
  have hL : lowerEnd (M ⟨i, hix⟩) l u =
      ∑ c ∈ Finset.range n, v32 (xw W n i c) * v32 (ylo W lo hi n s i k c) := by
    rw [show lowerEnd (M ⟨i, hix⟩) l u = ∑ j : Fin n, v32 W[i * n + j.val]! *
        (if 0 ≤ v32 W[i * n + j.val]! then v32 lo[j.val * s + k]! else v32 hi[j.val * s + k]!)
        from rfl, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc' := j.isLt
    obtain ⟨-, -, -, -, -, h1, h2, -⟩ := tv j.val
    rw [h1, h2, ite_eq_left hc', ite_eq_left hc']
  have hU : upperEnd (M ⟨i, hix⟩) l u =
      ∑ c ∈ Finset.range n, v32 (xw W n i c) * v32 (yhi W lo hi n s i k c) := by
    rw [show upperEnd (M ⟨i, hix⟩) l u = ∑ j : Fin n, v32 W[i * n + j.val]! *
        (if 0 ≤ v32 W[i * n + j.val]! then v32 hi[j.val * s + k]! else v32 lo[j.val * s + k]!)
        from rfl, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc' := j.isLt
    obtain ⟨-, -, -, -, -, h1, -, h3, -⟩ := tv j.val
    rw [h1, h3, ite_eq_left hc', ite_eq_left hc']
  -- each product is at most the magnitude term, and each magnitude term at most `2^100`
  have hterm : ∀ c, |v32 (xw W n i c) * v32 (ylo W lo hi n s i k c)| ≤
      |v32 (xa W n i c) * v32 (ym lo hi n s k c)| ∧
      |v32 (xw W n i c) * v32 (yhi W lo hi n s i k c)| ≤
      |v32 (xa W n i c) * v32 (ym lo hi n s k c)| ∧
      |v32 (xa W n i c) * v32 (ym lo hi n s k c)| ≤ 2 ^ 100 := by
    intro c
    obtain ⟨-, -, -, -, -, h1, h2, h3, h4, h5⟩ := tv c
    rw [h1, h2, h3, h4, h5]
    by_cases hc : c < n
    · obtain ⟨⟨-, bw⟩, ⟨-, bl⟩, ⟨-, bh⟩, -⟩ := h c hc
      simp only [hc, ite_true, abs_mul, abs_abs]
      have hm0 : 0 ≤ max |v32 lo[c * s + k]!| |v32 hi[c * s + k]!| :=
        le_trans (abs_nonneg _) (le_max_left _ _)
      rw [abs_of_nonneg hm0]
      have hsl : |if 0 ≤ v32 W[i * n + c]! then v32 lo[c * s + k]! else v32 hi[c * s + k]!| ≤
          max |v32 lo[c * s + k]!| |v32 hi[c * s + k]!| := by
        split_ifs; exacts [le_max_left _ _, le_max_right _ _]
      have hsu : |if 0 ≤ v32 W[i * n + c]! then v32 hi[c * s + k]! else v32 lo[c * s + k]!| ≤
          max |v32 lo[c * s + k]!| |v32 hi[c * s + k]!| := by
        split_ifs; exacts [le_max_right _ _, le_max_left _ _]
      have hmb : max |v32 lo[c * s + k]!| |v32 hi[c * s + k]!| ≤ 2 ^ 50 := max_le bl bh
      refine ⟨mul_le_mul_of_nonneg_left hsl (abs_nonneg _),
        mul_le_mul_of_nonneg_left hsu (abs_nonneg _), ?_⟩
      calc |v32 W[i * n + c]!| * max |v32 lo[c * s + k]!| |v32 hi[c * s + k]!| ≤ 2 ^ 50 * 2 ^ 50 :=
            mul_le_mul bw hmb hm0 (by positivity)
        _ = 2 ^ 100 := by norm_num
    · simp only [hc, ite_false, mul_zero, abs_zero]
      exact ⟨le_rfl, le_rfl, by positivity⟩
  have hSb : S ≤ 2 ^ 116 := by
    rw [hS]
    calc ∑ c ∈ Finset.range n, |v32 (xa W n i c) * v32 (ym lo hi n s k c)|
        ≤ ∑ c ∈ Finset.range n, (2 : ℝ) ^ 100 := Finset.sum_le_sum fun c _ => (hterm c).2.2
      _ = n * 2 ^ 100 := by simp
      _ ≤ 2 ^ 16 * 2 ^ 100 := by
          have : (n : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hn.le
          nlinarith
      _ = 2 ^ 116 := by norm_num
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hPl : ∑ c ∈ Finset.range n, |v32 (xw W n i c) * v32 (ylo W lo hi n s i k c)| ≤ S := by
    rw [hS]; exact Finset.sum_le_sum fun c _ => (hterm c).1
  have hPu : ∑ c ∈ Finset.range n, |v32 (xw W n i c) * v32 (yhi W lo hi n s i k c)| ≤ S := by
    rw [hS]; exact Finset.sum_le_sum fun c _ => (hterm c).2.1
  have hK : n < 2 ^ 22 := by omega
  have hγ : (0 : ℝ) ≤ (n : ℝ) / (2 ^ 24 - n) := by
    have : (n : ℝ) < 2 ^ 16 := by exact_mod_cast hn
    have : (0 : ℝ) < 2 ^ 24 - n := by linarith
    positivity
  have mono : ∀ P, P ≤ S → (n : ℝ) / (2 ^ 24 - n) * P + n / 2 ^ 149 ≤ err n S := fun P hP => by
    unfold err; nlinarith
  obtain ⟨fl, el⟩ := Library.Numerics.Reductions.Binary32.dot_bound n (xw W n i)
    (ylo W lo hi n s i k) (fun c => (tv c).1) (fun c => (tv c).2.1) hK
    (hPl.trans (hSb.trans (by norm_num)))
  obtain ⟨fu, eu⟩ := Library.Numerics.Reductions.Binary32.dot_bound n (xw W n i)
    (yhi W lo hi n s i k) (fun c => (tv c).1) (fun c => (tv c).2.2.1) hK
    (hPu.trans (hSb.trans (by norm_num)))
  obtain ⟨fm, em⟩ := Library.Numerics.Reductions.Binary32.dot_bound n (xa W n i)
    (ym lo hi n s k) (fun c => (tv c).2.2.2.1) (fun c => (tv c).2.2.2.2.1) hK
    ((le_of_eq hS.symm).trans (hSb.trans (by norm_num)))
  have hSm : ∑ c ∈ Finset.range n, v32 (xa W n i c) * v32 (ym lo hi n s k c) = S := by
    rw [hS]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨-, -, -, -, -, -, -, -, h4, h5⟩ := tv c
    rw [abs_of_nonneg]
    rw [h4, h5]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    · simp
  refine ⟨hS0, hSb, ?_, ?_, fl, ?_, fu, ?_, fm, ?_⟩
  · rw [hL]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hPl
  · rw [hU]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hPu
  · rw [hL]; exact el.trans (mono _ hPl)
  · rw [hU]; exact eu.trans (mono _ hPu)
  · have := em.trans (mono _ (le_of_eq hS.symm))
    have hSm' : ∑ c ∈ Finset.range n, value (xa W n i c).toBits * value (ym lo hi n s k c).toBits =
        S := hSm
    rwa [hSm'] at this

end Library.Numerics.LinearAlgebra.Interval.Channel32
