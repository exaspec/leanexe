module

public import Library.Numerics.Float64.Bessel.Scaled

@[expose] public section

namespace Library.Numerics.Float64.Bessel

/-- Every replacement lies in the finite binade of exponent 1023 and preserves
the sign of an original infinity. In particular a retry cannot introduce a NaN. -/
def Recovered (original trial : UInt64) : Prop :=
  (original = 0x7ff0000000000000 ∧ 0x7fe0000000000000 ≤ trial ∧ trial < 0x7ff0000000000000) ∨
  (original = 0xfff0000000000000 ∧ 0xffe0000000000000 ≤ trial ∧ trial < 0xfff0000000000000)

private theorem recovery_bits (u v : UInt64)
    (hu : u <<< 1 = 0xffe0000000000000) (hv : v >>> 52 = (u >>> 52) - 1) :
    Recovered u v := by
  have uBound := u.toNat_lt
  have vBound := v.toNat_lt
  unfold Recovered
  simp only [← UInt64.toNat_inj, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt64.toNat_sub, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow, Nat.reduceSub] at hu hv ⊢
  omega

theorem ynScaled_recovery (n : UInt64) (x : Float) :
    ynScaled n x = yn n x ∨ Recovered (yn n x).toBits (ynScaled n x).toBits := by
  simp only [ynScaled, ynScaledWith, yn, bne_iff_ne, beq_iff_eq]
  split
  · exact Or.inl rfl
  next hi =>
    split
    · exact Or.inl rfl
    split
    · exact Or.inl rfl
    split <;> split
    all_goals
      first
      | exact Or.inl rfl
      | exact Or.inr (recovery_bits _ _ (Classical.byContradiction hi) (by assumption))

#print axioms ynScaled_recovery

end Library.Numerics.Float64.Bessel
