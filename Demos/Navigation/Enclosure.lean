module

public import Demos.Navigation.Readout
public import Demos.Gate.EliminationProof

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

abbrev ix (i : Fin 7) := i.val.toUInt64
abbrev slot (i j : Fin 7) := 7 * ix i + ix j

/-- Numerical enclosures for the entries of one matrix endpoint. -/
def Covers (a : Array Interval) (W : Mat 7 7) : Prop :=
  ∀ i j, Encloses (at7 a (ix i) (ix j)) (W i j)

theorem index_facts : ∀ i j : Fin 7,
    (slot i j).toNat < (49 : UInt64).toNat ∧
    (slot i j) / 7 = ix i ∧ (slot i j) % 7 = ix j ∧
    (slot i j = 48 ↔ i = 6 ∧ j = 6) ∧ (ix i = ix j ↔ i = j) ∧
    (ix i = 6 ↔ i = 6) := by decide +kernel

theorem lookup7 {α : Type} [Inhabited α] (f : UInt64 → α) (i j : Fin 7) :
    (LeanExe.build 49 f)[(slot i j).toNat]! = f (slot i j) := by
  rw [build_get (index_facts i j).1, UInt64.ofNat_toNat]

theorem accepted_at {w : Array Interval} (h : accepted w = true) (i j : Fin 7) :
    (at7 w (ix i) (ix j)).status = 0 := by
  unfold accepted at h
  have k := loop_and_iff.mp h _ (index_facts i j).1
  rw [UInt64.ofNat_toNat] at k
  exact beq_iff_eq.mp k

theorem zero_pt : Encloses (point 0.0) 0 := by
  have e := binary64_laws.pt 0.0
  exact (show realOf 0.0 = 0 from zero_lit_value.2) ▸ e

/-- The accumulator starts at zero and takes seven rounded additions. -/
theorem sum7 (f : UInt64 → Interval) (x : Fin 7 → ℝ)
    (step : ∀ i, Encloses (f (ix i)) (x i)) :
    Encloses (LeanExe.loop 7 (point 0.0) fun k a => add a (f k)) (∑ i, x i) := by
  rw [Finset.sum_fin_eq_sum_range]
  let g := fun i => if h : i < 7 then x ⟨i,h⟩ else 0
  refine loop_induction (n := 7)
    (P := fun k v => Encloses v (∑ i ∈ Finset.range k, g i)) ?_ ?_
  · simpa using zero_pt
  · intro i v hi hv
    change i < 7 at hi
    rw [Finset.sum_range_succ, show g i = x ⟨i,hi⟩ by simp [g, hi]]
    exact encloses_add hv (step ⟨i,hi⟩)

/-- Real additive term of the augmented prediction. The known impulse
only touches the mean, and independent process noise only the three
velocity variances. -/
noncomputable def drift (kick : Array Float) (q : Float) : Mat 7 7 := fun i j =>
  if i = 6 ∧ j = 6 then 0
  else if i = j ∧ 3 ≤ ix i then realOf q
  else if i = 6 ∧ 3 ≤ ix j then realOf kick[(ix j - 3).toNat]!
  else if j = 6 ∧ 3 ≤ ix i then realOf kick[(ix i - 3).toNat]!
  else 0

theorem last_preserved {F : Mat 7 7} (e : ∀ j, F 6 j = if j = 6 then 1 else 0)
    (W : Mat 7 7) : (F * W * Fᵀ) 6 6 = W 6 6 := by
  simp [Matrix.mul_apply, e]

theorem predict_covers {F : Mat 7 7} {f : Array Interval} (hf : Covers f F)
    (last : ∀ j, F 6 j = if j = 6 then 1 else 0)
    (w kick : Array Float) (q : Float) :
    Covers (predict f w kick q) (Model.predict (stored w) F (drift kick q)) := by
  let fw := LeanExe.build 49 fun t =>
    LeanExe.loop 7 (point 0.0) fun k acc =>
      add acc (mul (at7 f (t / 7) k) (point w[(7*k+t%7).toNat]!))
  have left : Covers fw (F * stored w) := by
    intro i j
    unfold at7 fw
    rw [lookup7 _ i j, (index_facts i j).2.1, (index_facts i j).2.2.1, Matrix.mul_apply]
    exact sum7 _ _ fun k => encloses_mul (hf i k) (binary64_laws.pt _)
  intro i j
  have dot : Encloses (LeanExe.loop 7 (point 0.0) fun k a =>
      add a (mul (at7 fw (ix i) k) (at7 f (ix j) k))) ((F * stored w * Fᵀ) i j) := by
    rw [Matrix.mul_apply]
    exact sum7 _ _ fun k => encloses_mul (left i k) (hf j k)
  obtain ⟨_, row, col, corner, same, lastI⟩ := index_facts i j
  have lastJ := (index_facts j i).2.2.2.2.2
  unfold predict at7 Model.predict
  rw [lookup7 _ i j, Matrix.add_apply]
  simp only [row, col, beq_iff_eq, corner, Bool.and_eq_true, decide_eq_true_eq, same,
    lastI, lastJ, drift]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [last_preserved last, add_zero]
    exact binary64_laws.pt _
  · split
    · exact encloses_add dot (binary64_laws.pt _)
    · split
      · exact encloses_add dot (binary64_laws.pt _)
      · split
        · exact encloses_add dot (binary64_laws.pt _)
        · rwa [add_zero]

#print axioms predict_covers
end Demos.Navigation
