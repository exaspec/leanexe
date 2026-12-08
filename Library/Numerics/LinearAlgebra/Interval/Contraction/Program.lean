module

public import Library.Numerics.Interval.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-!
Certified weighted sums for quadrature: the sum of interval weights times interval values in the
interval library's general arithmetic, widened outward by a remainder bound.  For `weightedSum` the
weights are the intervals `[wlo[j], whi[j]]` and the values `[flo[j], fhi[j]]`, and the result is
an interval of the library with status 0 when it is accepted, 1 when a rounded value or an outward
step leaves the finite range, and 3 for invalid input.  `complexWeightedSum` takes the real and
imaginary parts of complex weights and values as such intervals and returns a pair of intervals,
the real part and the imaginary part, each with its own status.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open Library.Numerics.Bounds Library.Numerics.Interval

/-- Whether `whi`, `flo`, and `fhi` have the length of `wlo`, `r` is finite and not negative,
every element is finite, `wlo[j] ≤ whi[j]`, and `flo[j] ≤ fhi[j]`. -/
def validSum (wlo whi flo fhi : Array Float) (r : Float) : Bool :=
  let n := wlo.size.toUInt64
  if whi.size.toUInt64 == n && flo.size.toUInt64 == n && fhi.size.toUInt64 == n && finite r &&
      0.0 ≤ r then
    LeanExe.loop n true fun j ok =>
      ok && (finite wlo[j.toNat]! && finite whi[j.toNat]! && finite flo[j.toNat]! &&
        finite fhi[j.toNat]! && wlo[j.toNat]! ≤ whi[j.toNat]! && flo[j.toNat]! ≤ fhi[j.toNat]!)
  else false

/-- `Σⱼ [wlo[j], whi[j]] [flo[j], fhi[j]]` in the interval library's arithmetic, the products by
its general `mul` and added in the order of the indices from the point 0. -/
def sumLoop (wlo whi flo fhi : Array Float) : Interval :=
  LeanExe.loop wlo.size.toUInt64 (⟨0, 0.0, 0.0⟩ : Interval) fun j s =>
    add s (mul ⟨0, wlo[j.toNat]!, whi[j.toNat]!⟩ ⟨0, flo[j.toNat]!, fhi[j.toNat]!⟩)

/-- The interval `s` widened by `r`: `s + [-r, r]` in the interval library's arithmetic. -/
def widen (s : Interval) (r : Float) : Interval :=
  add s ⟨0, -r, r⟩

/-- An interval of every real `I` within `r` of `Σⱼ wⱼ fⱼ`, for weights `wⱼ` in
`[wlo[j], whi[j]]` and values `fⱼ` in `[flo[j], fhi[j]]`, or status 3 for invalid input. -/
def weightedSum (wlo whi flo fhi : Array Float) (r : Float) : Interval :=
  if validSum wlo whi flo fhi r then widen (sumLoop wlo whi flo fhi) r else ⟨3, 0.0, 0.0⟩

/-- The product of the complex intervals `a + i b` and `c + i d`: `(a c - b d, a d + b c)` in
the interval library's arithmetic. -/
def cmul (a b c d : Interval) : Interval × Interval :=
  (sub (mul a c) (mul b d), add (mul a d) (mul b c))

/-- Whether the real parts `wrl`, `wrh`, `frl`, `frh` with remainder `rre` and the imaginary parts
`wil`, `wih`, `fil`, `fih` with remainder `rim` are valid input of `weightedSum`, all of one
length. -/
def validComplex (wrl wrh wil wih frl frh fil fih : Array Float) (rre rim : Float) : Bool :=
  if wil.size.toUInt64 == wrl.size.toUInt64 then
    validSum wrl wrh frl frh rre && validSum wil wih fil fih rim
  else false

/-- `Σⱼ wⱼ fⱼ` for the complex weights `wⱼ` of real parts in `[wrl[j], wrh[j]]` and imaginary parts
in `[wil[j], wih[j]]` and the complex values `fⱼ` of `[frl[j], frh[j]]` and `[fil[j], fih[j]]`:
the products by `cmul`, their real and imaginary parts added in the order of the indices from the
point 0. -/
def complexLoop (wrl wrh wil wih frl frh fil fih : Array Float) : Interval × Interval :=
  LeanExe.loop wrl.size.toUInt64 ((⟨0, 0.0, 0.0⟩ : Interval), (⟨0, 0.0, 0.0⟩ : Interval))
    fun j s =>
      let t := cmul ⟨0, wrl[j.toNat]!, wrh[j.toNat]!⟩ ⟨0, wil[j.toNat]!, wih[j.toNat]!⟩
        ⟨0, frl[j.toNat]!, frh[j.toNat]!⟩ ⟨0, fil[j.toNat]!, fih[j.toNat]!⟩
      (add s.1 t.1, add s.2 t.2)

/-- Intervals of the real and imaginary parts of every complex `I` whose real part lies within `rre`
and imaginary part within `rim` of those of `Σⱼ wⱼ fⱼ`, or status 3 in both for invalid input. -/
def complexWeightedSum (wrl wrh wil wih frl frh fil fih : Array Float) (rre rim : Float) :
    Interval × Interval :=
  if validComplex wrl wrh wil wih frl frh fil fih rre rim then
    let s := complexLoop wrl wrh wil wih frl frh fil fih
    (widen s.1 rre, widen s.2 rim)
  else (⟨3, 0.0, 0.0⟩, ⟨3, 0.0, 0.0⟩)

end Library.Numerics.LinearAlgebra.Interval.Contraction
