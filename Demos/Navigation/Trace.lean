module

public import Demos.Navigation.Prior
public import Demos.Navigation.HCW
public import Library.Numerics.Interval.Trigonometry

@[expose] public section
namespace Demos.Navigation

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Filters.Kalman (binary64_laws realOf)
open LeanExe.Dialect Matrix

set_option exponentiation.threshold 4096

open Model (Bracket corrected distance shiftBlock)
open CodeLib.IEEE64 (Finite value)

theorem transition_sound (n dt : Float) :
    Covers (transition n dt) (flow (realOf n) (realOf dt)) := by
  have hu := encloses_mul (binary64_laws.pt n) (binary64_laws.pt dt)
  exact transition_of_trig n dt (encloses_sinI hu) (encloses_cosI hu)

/-- One exported navigation call. A successful step binds both the saved
matrices and the reported decision to the same real prediction. -/
theorem navigate_sound {s : Track} {A : Mat 7 7} (n dt q : Float)
    (kick r z : Array Float) (g : Float) (old : s.status = 0 → Tracks s A) :
    StepSound (navigate s n dt q kick r z g) A (flow (realOf n) (realOf dt)) q kick r z g := by
  unfold navigate navigateWith
  split
  · exact advance_sound q kick r z g old (transition_sound n dt) (flow_last _ _)
  · simp [StepSound]

/-- Samples may have different time steps, thresholds, process noise
and measurement covariances. An empty observation is a gap. -/
structure Frame where
  rate : Float
  dt : Float
  q : Float
  kick : Array Float
  r : Array Float
  z : Array Float
  g : Float

def applyFrame (s : Track) (f : Frame) : Track :=
  navigate s f.rate f.dt f.q f.kick f.r f.z f.g

noncomputable def exactFrame (W : Mat 7 7) (f : Frame) : Mat 7 7 :=
  exactAdvance W (flow (realOf f.rate) (realOf f.dt)) f.q f.kick f.r f.z f.g

theorem fold_sound (fs : List Frame) {s : Track} {A : Mat 7 7}
    (old : s.status = 0 → Tracks s A) :
    (fs.foldl applyFrame s).status = 0 →
      Tracks (fs.foldl applyFrame s) (fs.foldl exactFrame A) := by
  induction fs generalizing s A with
  | nil => exact old
  | cons f fs ih =>
    exact ih (s := applyFrame s f) (A := exactFrame A f) fun ok =>
      (navigate_sound f.rate f.dt f.q f.kick f.r f.z f.g old ok).1

/-- After any finite trace from initialization, successful readout
encloses the exact real recurrence at the specified coordinate. -/
theorem trace_coordinate (fs : List Frame) (x : Array Float) (p v : Float) (i : Fin 6) :
    Encloses (coordinate (fs.foldl applyFrame (initial x p v)) i.val.toUInt64)
      ((fs.foldl exactFrame (prior x p v)) i.castSucc 6) := by
  intro ok
  have status : (fs.foldl applyFrame (initial x p v)).status = 0 := by
    unfold coordinate at ok
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1.1
    · contradiction
  obtain ⟨lo, mid, hi, br⟩ := fold_sound fs (initial_sound x p v) status
  exact coordinate_sound _ _ i br lo mid hi ok

#print axioms navigate_sound
#print axioms trace_coordinate
end Demos.Navigation
