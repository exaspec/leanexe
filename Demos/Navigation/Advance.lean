module

public import Demos.Navigation.Observation
public import Demos.Gate.Checks

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

open Model (Bracket corrected distance shiftBlock)
open CodeLib.IEEE64 (Finite value)

theorem noise_sym {r : Array Float} (z : Array Float) (ok : noiseOK r = true) :
    (shiftBlock r z)ᵀ = shiftBlock r z := by
  unfold noiseOK at ok
  split at ok
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have hs := Gate.symmetric_sound (s := r) (d := 3) (by decide) (Gate.allFinite_sound h.1.2) h.2
    ext i j
    simp only [Matrix.transpose_apply, shiftBlock]
    by_cases ij : i.val < 3 ∧ j.val < 3
    · have eq := hs j.val i.val
      simp only [Gate.matOf, show (3 : UInt64).toNat = 3 from rfl, ij.1, ij.2,
        and_self, ite_true, Nat.mul_comm _ 3] at eq ⊢
      exact eq
    · split_ifs <;> first | rfl | omega
  · contradiction

theorem drift_sym (kick : Array Float) (q : Float) :
    (drift kick q)ᵀ = drift kick q := by
  ext i j
  simp only [Matrix.transpose_apply, drift]
  by_cases eq : i = j
  · subst j
    rfl
  · simp only [eq, Ne.symm eq, false_and, ite_false]
    split_ifs <;> first | rfl | grind

theorem predict_sym {W : Mat 7 7} (hw : Wᵀ = W) (F : Mat 7 7)
    (kick : Array Float) (q : Float) :
    (Model.predict W F (drift kick q))ᵀ = Model.predict W F (drift kick q) := by
  simp only [Model.predict, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, drift_sym, hw, Matrix.mul_assoc]

/-- Real step, including coasting, rejection and an update at equality. -/
noncomputable def exactAdvance (A F : Mat 7 7) (q : Float) (kick r z : Array Float)
    (g : Float) : Mat 7 7 :=
  let P := Model.predict A F (drift kick q)
  if z.size.toUInt64 == 0 then P else choose P r z g

def StepSound (s : Track) (A F : Mat 7 7) (q : Float) (kick r z : Array Float) (g : Float) : Prop :=
  s.status = 0 → Tracks s (exactAdvance A F q kick r z g) ∧
    if z.size.toUInt64 == 0 then s.verdict = 0
    else Report s (Model.predict A F (drift kick q)) r z g

/-- The checked runtime inputs supply noise symmetry and threshold
finiteness. No prior assumption about which branch will win is needed. -/
theorem advance_sound {s : Track} {A F : Mat 7 7} {f : Array Interval}
    (q : Float) (kick r z : Array Float) (g : Float)
    (old : s.status = 0 → Tracks s A) (hf : Covers f F)
    (last : ∀ j, F 6 j = if j = 6 then 1 else 0) :
    StepSound (advance s f q kick r z g) A F q kick r z g := by
  unfold StepSound advance exactAdvance
  dsimp only
  split
  · rename_i ok
    have h := old (beq_iff_eq.mp ok)
    have lo := predict_covers hf last s.lower kick q
    have hi := predict_covers hf last s.upper kick q
    have sl := predict_sym h.1 F kick q
    have sp := predict_sym h.2.1 F kick q
    have su := predict_sym h.2.2.1 F kick q
    have b : Bracket _ _ _ := ⟨Model.predict_mono h.2.2.2.1 F (drift kick q),
      Model.predict_mono h.2.2.2.2 F (drift kick q)⟩
    split
    · rename_i valid
      split
      · split
        · intro h0
          exact ⟨finish_tracks s 0 _ lo hi sl sp su b h0, (finish_report _ _ _ _ _ h0).1⟩
        · rename_i present
          simp only [Bool.and_eq_true, Bool.or_eq_true, present, Bool.false_eq_true, false_or] at valid
          have sr := noise_sym z valid.2.2
          have fg := (finite_iff g).mp valid.1.1.2
          have coast : Model.predict A F (drift kick q) 6 6 = A 6 6 := by
            rw [Model.predict, Matrix.add_apply, last_preserved last]
            simp [drift]
          exact observe_sound r z g h coast b sl sp su sr fg lo hi
      · simp
    · simp
  · rename_i bad
    simp [beq_iff_eq] at bad
    exact fun h => (bad h).elim

#print axioms advance_sound
end Demos.Navigation
