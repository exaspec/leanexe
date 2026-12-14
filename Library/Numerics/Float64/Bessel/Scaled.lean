module

public import Library.Numerics.Float64.Bessel.Program

@[expose] public section

namespace Library.Numerics.Float64.Bessel

/-- Opt-in recovery when the last product overflows just before a cancellation.
Only an infinite result at positive finite x and |n| ≥ 2 can trigger the two
shorter recurrences. Accept only a finite replacement with the original sign
in the top finite binade. An earlier overflow can still be unrecoverable. -/
def ynScaledWith (inv half logTab logTab2 tab0 tab1 : Array UInt64) (n : UInt64) (x : Float) :
    Float :=
  let original := ynWith inv half logTab logTab2 tab0 tab1 n x
  if original.toBits <<< 1 != 0xffe0000000000000 then original
  else if x.toBits == 0 || x.toBits ≥ 0x7ff0000000000000 then original
  else
    let (m, neg) := order n
    if m < 2 then original
    else
      let a := ynWith inv half logTab logTab2 tab0 tab1 (m - 2) x
      let b := ynWith inv half logTab logTab2 tab0 tab1 (m - 1) x
      let scaled := (((2 * (m - 1)).toFloat / x) * (0.5 * b) - 0.5 * a) * 2.0
      let trial := if neg && m &&& 1 == 1 then -scaled else scaled
      if trial.toBits >>> 52 == (original.toBits >>> 52) - 1 then trial else original

def ynScaled (n : UInt64) (x : Float) : Float :=
  ynScaledWith Trig.invPi Trig.halfPi Log.logTable Log.logTable2 j0Table j1Table n x

theorem ynScaled_eq_of_not_infinite (n : UInt64) (x : Float)
    (h : (yn n x).toBits <<< 1 ≠ 0xffe0000000000000) : ynScaled n x = yn n x := by
  unfold yn at h ⊢
  simp only [ynScaled, ynScaledWith, bne_iff_ne]
  split
  · rfl
  · contradiction

#print axioms ynScaled_eq_of_not_infinite

end Library.Numerics.Float64.Bessel
