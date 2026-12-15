import Library.Numerics.Float64.Bessel.OrderAccuracy
import Library.Numerics.Float64.Bessel.Compiled
import Library.Numerics.Float64.Bessel.ScaledMaster

/-!
Check the computed answers against the real Bessel functions. The rational decisions
evaluate both the algorithm and a separate enclosure derived from the defining series.
The arguments to the order-ten computations are the binary64 encoding of ten.
-/

namespace Library.Numerics.Float64.Bessel.OrderAccuracy

open BesselOrderN OrderBounds CodeLib.IEEE64

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- A concrete point in the region 2 ≤ x < 2n omitted by jn_master. -/
theorem j10 : Accurate (jn 10 (Float.ofBits 4621819117588971520)) (Jn 10 10) 6 := by
  have h := jn_ok 10 36 10 (by decide +kernel) (by decide +kernel) (by decide)
  rw [Rat.cast_ofNat] at h
  exact sound h (by decide +kernel) (by decide +kernel)

theorem y10 : Accurate (yn 10 (Float.ofBits 4621819117588971520)) (Yn 10 10) 2 := by
  have h := yn_ok 10 36 2 48 10 (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel)
  rw [Rat.cast_ofNat] at h
  exact sound h (by decide +kernel) (by decide +kernel)

theorem scaled10 : Accurate (ynScaled 10 (Float.ofBits 4621819117588971520)) (Yn 10 10) 2 := by
  rw [ynScaled_eq_of_not_infinite _ _ (by decide +kernel)]
  exact y10

#print axioms scaled10
#print axioms j10
#print axioms y10

/-- Positive and negative odd orders have opposite signs. -/
def Boundary (w : UInt64) (k : ℕ) : Prop :=
  Accurate (ynScaled 171 (Float.ofBits w)) (Yn (value w) 171) k ∧
  Accurate (ynScaled 0xffffff55 (Float.ofBits w)) (YZ (-171) (value w)) k

private theorem neg171 (x : ℝ) : YZ (-171) x = -(Yn x 171) := by
  norm_num [YZ]

theorem below : Boundary 4611459840658124028 17 := by
  have h := yn_certificate 4611459840658124028 18 0 22 171 17
    (ynScaled 171 (Float.ofBits 4611459840658124028))
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Boundary, neg171]
  exact ⟨h, opposite h (by decide +kernel) (by decide +kernel)⟩

theorem center : Boundary 4611459840658124029 3 := by
  have h := yn_certificate 4611459840658124029 18 0 22 171 3
    (ynScaled 171 (Float.ofBits 4611459840658124029))
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Boundary, neg171]
  exact ⟨h, opposite h (by decide +kernel) (by decide +kernel)⟩

theorem above : Boundary 4611459840658124030 23 := by
  have h := yn_certificate 4611459840658124030 18 0 22 171 23
    (ynScaled 171 (Float.ofBits 4611459840658124030))
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Boundary, neg171]
  exact ⟨h, opposite h (by decide +kernel) (by decide +kernel)⟩

#print axioms below
#print axioms center
#print axioms above

/-- The three input words at the old overflow boundary, indexed by the error budget. -/
inductive NearOverflow : UInt64 → ℕ → Prop where
  | pred : NearOverflow 4611459840658124028 17
  | exactInput : NearOverflow 4611459840658124029 3
  | succ : NearOverflow 4611459840658124030 23

theorem NearOverflow.accurate {w : UInt64} {k : ℕ} (h : NearOverflow w k) : Boundary w k := by
  cases h
  · exact below
  · exact center
  · exact above

/-- The seven checked arguments of the scaled export and their real specifications. -/
inductive Point : UInt64 × Float → ℝ → ℕ → Prop where
  | ten : Point (10, Float.ofBits 4621819117588971520) (Yn 10 10) 2
  | pos {w k} : NearOverflow w k → Point (171, Float.ofBits w) (Yn (value w) 171) k
  | neg {w k} : NearOverflow w k → Point (0xffffff55, Float.ofBits w) (YZ (-171) (value w)) k

/-- Real relative error of the scaled Wasm call on the checked domain. -/
theorem scaled_call :
    Verified.Master scaledCompiled.module scaledCompiled.tables "ynScaled"
      scaledCompiled.ynScaled.bound (fun p => ∃ v k, Point p v k)
      (fun p (r : Float) => ∀ v k, Point p v k → Accurate r v k) := by
  refine ynScaled_master.mono (fun _ _ => trivial) ?_
  intro p _ r hr v k hp
  rw [hr.1]
  cases hp with
  | ten => exact scaled10
  | pos h => exact h.accurate.1
  | neg h => exact h.accurate.2

def atTen (p : UInt64 × Float) : Prop := p = (10, Float.ofBits 4621819117588971520)

set_option maxRecDepth 100000 in
theorem j10_call :
    Verified.Master compiled.module compiled.tables "jn" compiled.jn.bound atTen
      (fun _ (r : Float) => Accurate r (Jn 10 10) 6) := by
  refine .of_trapFree compiled.jn.trapFree (Verified.tables_at [0, 1, 4, 5, 2, 3] (by decide) rfl)
    (by decide +kernel) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) ?_
  intro _ _ _ p _ hp
  unfold atTen at hp
  subst p
  exact j10

set_option maxRecDepth 100000 in
theorem y10_call :
    Verified.Master compiled.module compiled.tables "yn" compiled.yn.bound atTen
      (fun _ (r : Float) => Accurate r (Yn 10 10) 2) := by
  refine .of_trapFree compiled.yn.trapFree (Verified.tables_at [0, 1, 4, 5, 2, 3] (by decide) rfl)
    (by decide +kernel) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) ?_
  intro _ _ _ p _ hp
  unfold atTen at hp
  subst p
  exact y10

#print axioms j10_call
#print axioms y10_call
#print axioms scaled_call

end Library.Numerics.Float64.Bessel.OrderAccuracy
