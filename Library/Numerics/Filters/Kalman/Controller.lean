module

public import LeanExe.Base

@[expose] public section

namespace Library.Numerics.Filters.Kalman

/-- Steady scalar filter with P = Q = 2 and R = 4 in squared sensor units.
Gain 1/2. Round a tie toward the previous sample estimate. No signed conversion. -/
def tick (s z : UInt64) : UInt64 :=
  if s < z then s + (z - s) / 2 else s - (s - z) / 2

/-- Two times the absolute rounding error is at most one, with no wrap. -/
theorem tick_error (s z : UInt64) :
    2 * (tick s z).toNat ≤ s.toNat + z.toNat + 1 ∧
    s.toNat + z.toNat ≤ 2 * (tick s z).toNat + 1 := by
  unfold tick
  have hs : s.toNat < 2 ^ 64 := s.toNat_lt_size
  have hz : z.toNat < 2 ^ 64 := z.toNat_lt_size
  have two : (2 : UInt64).toNat = 2 := rfl
  split
  · rename_i h
    have h' := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_add, UInt64.toNat_div, two, UInt64.toNat_sub_of_le z s (UInt64.le_iff_toNat_le.mpr (by omega)),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i h
    have h' : z ≤ s := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.lt_iff_toNat_lt] at h; omega)
    have h'' := UInt64.le_iff_toNat_le.mp h'
    have hsub : (s - z) / 2 ≤ s := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, two, UInt64.toNat_sub_of_le _ _ h']
      omega
    rw [UInt64.toNat_sub_of_le _ _ hsub, UInt64.toNat_div, two, UInt64.toNat_sub_of_le _ _ h']
    omega

#print axioms tick_error
end Library.Numerics.Filters.Kalman
