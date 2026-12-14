import Library.Numerics.Float64.Bessel.Scaled

/-!
The three consecutive binary64 arguments centered on 0x1.f324ae2682cfdp+0.
The reference words are rounded by TestSupport.Numerics.BesselReference and
checked independently by the accuracy driver. These closed computations bound
the distance to those words. They assume no model of the real Bessel function.
-/

namespace Library.Numerics.Float64.Bessel.Boundary

def within23 (actual : Float) (reference : UInt64) : Prop :=
  actual.isFinite = true ∧ actual.toBits.toNat ≤ reference.toNat + 23 ∧
    reference.toNat ≤ actual.toBits.toNat + 23

instance (actual : Float) (reference : UInt64) : Decidable (within23 actual reference) := by
  unfold within23
  infer_instance

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem boundary0 :
    within23 (ynScaled 171 (Float.ofBits 4611459840658124028)) 18442240338974192392 ∧
    within23 (ynScaled 0xffffff55 (Float.ofBits 4611459840658124028)) 9218868302119416584 := by
  decide +kernel

#print axioms boundary0

theorem boundary1 :
    within23 (ynScaled 171 (Float.ofBits 4611459840658124029)) 18442240338974192216 ∧
    within23 (ynScaled 0xffffff55 (Float.ofBits 4611459840658124029)) 9218868302119416408 := by
  decide +kernel

#print axioms boundary1

theorem boundary2 :
    within23 (ynScaled 171 (Float.ofBits 4611459840658124030)) 18442240338974192041 ∧
    within23 (ynScaled 0xffffff55 (Float.ofBits 4611459840658124030)) 9218868302119416233 := by
  decide +kernel

#print axioms boundary2

end Library.Numerics.Float64.Bessel.Boundary
