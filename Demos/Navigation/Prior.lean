module

public import Demos.Navigation.Advance

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

open Model (Bracket corrected distance shiftBlock)
open CodeLib.IEEE64 (Finite value)

/-- Prior with six supplied means, one variance for each position,
one for each velocity, no cross-covariances, and zero accumulated cost. -/
noncomputable def prior (x : Array Float) (p v : Float) : Mat 7 7 := fun i j =>
  if i = 6 ∧ j.val < 6 then realOf x[j.val]!
  else if j = 6 ∧ i.val < 6 then realOf x[i.val]!
  else if i = j ∧ i.val < 6 then (if i.val < 3 then realOf p else realOf v)
  else 0

theorem prior_sym (x : Array Float) (p v : Float) :
    (prior x p v)ᵀ = prior x p v := by
  ext i j
  simp only [Matrix.transpose_apply, prior]
  by_cases eq : i = j
  · subst j
    rfl
  · split_ifs <;> first | rfl | omega

theorem initial_sound (x : Array Float) (p v : Float) :
    (initial x p v).status = 0 → Tracks (initial x p v) (prior x p v) := by
  unfold initial
  split
  · intro _
    dsimp only [Tracks]
    have idx : ∀ i : Fin 7, (ix i = 6 ↔ i = 6) ∧ (ix i < 6 ↔ i.val < 6) ∧
        (ix i < 3 ↔ i.val < 3) ∧ (ix i).toNat = i.val := by decide +kernel
    suffices ∀ w : Array Float, stored w = prior x p v →
        (stored w)ᵀ = stored w ∧ (prior x p v)ᵀ = prior x p v ∧
        (stored w)ᵀ = stored w ∧ Bracket (stored w) (prior x p v) (stored w) by
      apply this
      ext i j
      unfold stored
      rw [lookup7 _ i j]
      simp only [(index_facts i j).2.1, (index_facts i j).2.2.1, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, (idx i).1, (idx j).1, (idx i).2.1, (idx j).2.1,
        (idx i).2.2.1, (idx i).2.2.2, (idx j).2.2.2, (index_facts i j).2.2.2.2.1,
        prior, apply_ite realOf, show realOf 0.0 = 0 from zero_lit_value.2]
    intro w hw
    rw [hw]
    have h := prior_sym x p v
    exact ⟨h,h,h,(fun _ => le_rfl),(fun _ => le_rfl)⟩
  · simp

#print axioms initial_sound
end Demos.Navigation
