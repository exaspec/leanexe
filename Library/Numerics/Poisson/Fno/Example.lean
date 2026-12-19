module

public import Library.Numerics.Poisson.Fno.Input
public import Library.Numerics.Fourier.Layer.Example
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux
import all Init.Data.SInt.Float

@[expose] public section

/-!
A known-solution example, by the kernel's evaluation of the programs.  The forcing is
`a(x) = sin(2πx)` on `[0, 1]` with zero boundary values, whose solution is
`u(x) = sin(2πx) / (4π²)`.  The network is one Fourier layer with one channel, `W = 0`, `b = 0`, and
the multipliers `R_(±1) = r`, `R_0 = 0`, for the binary64 word `r` nearest `1/(4π²)`, so its exact
prediction is `r sin(2πx)`.  The mesh `{0, 0, 1/4, 1/2, 3/4, 1, 1}` repeats its ends, so the end
cells are the points 0 and 1.  The kernel finds that `trigJets` accepts the coefficient boxes of
`sin(2πx)` and that the checker reports status 0 at the tolerance `1/2`; `trig_certificate` then
bounds `|v - u|` by the reported bound, at most `1/2`, at every point of `[0, 1]`.  The program
reports the bound 0.42, which exceeds the solution's magnitude `1/(4π²)`, since the residual's
enclosure on four cells is of order zero; for the same layer with the bias 1, whose error is within
`10⁻¹⁷` of 1, it reports 1.42.  The theorems state the bounds `1/2` and `3/2`, and those reported
values come from evaluation of the program.  Each evaluation needs the bodies of `Nat.fold` and of
core's float conversions, which the `import all` lines make visible, and more than the default
budget of heartbeats.
-/

namespace Library.Numerics.Poisson.Fno

open Set
open CodeLib.IEEE64 (value)
open Library.Numerics.Interval (one_value zero_lit_value)
open Library.Numerics.Fourier.Spectral (half_value)
open Library.Numerics.Fourier.Layer (trigJets sinRe sinIm sinCoeff sinCoeff_in trigSeries_sin)

/-- The mesh of `[0, 1]` with the point cells `[0, 0]` and `[1, 1]` and four cells of width
`1/4`. -/
def sineMesh : Array Float := #[0.0, 0.0, 0.25, 0.5, 0.75, 1.0, 1.0]

/-- One Fourier layer from one channel to one channel with the modes `-1, 0, 1`. -/
def exactKinds : Array UInt64 := #[2]

def exactWidths : Array UInt64 := #[1, 1]

def exactModes : Array UInt64 := #[1]

/-- `W = 0`, `b = 0`, the real parts `r, 0, r` and the imaginary parts 0 of `R_(-1), R_0, R_1`,
with `r` the binary64 word nearest `1/(4π²)`. -/
def exactParams : Array Float :=
  #[0.0, 0.0, Float.ofBits 0x3F99F02F6222C720, 0.0, Float.ofBits 0x3F99F02F6222C720, 0.0, 0.0, 0.0]

set_option maxHeartbeats 4000000 in
theorem sine_accepted :
    let q := trigJets sineMesh 1.0 sinRe sinRe sinIm sinIm
    q.status = 0 ∧ (fnoPoissonCheck sineMesh 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi
      exactKinds exactWidths exactModes exactParams 0.0 0.0 0.5).status = 0 := by
  decide +kernel

theorem sine_d1 (x : ℝ) :
    HasDerivAt (fun y => Real.sin (2 * Real.pi * y) / (4 * Real.pi ^ 2))
      (Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi ^ 2)) x := by
  have h : HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  exact h.sin.div_const _

theorem sine_d2 (x : ℝ) :
    HasDerivAt (fun y => Real.cos (2 * Real.pi * y) * (2 * Real.pi) / (4 * Real.pi ^ 2))
      (-Real.sin (2 * Real.pi * x) * (2 * Real.pi) * (2 * Real.pi) / (4 * Real.pi ^ 2)) x := by
  have h : HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  exact (h.cos.mul_const _).div_const _

/-- `u(x) = sin(2πx) / (4π²)` solves `-u'' = sin(2πx)` on `(0, 1)` with `u(0) = u(1) = 0`. -/
theorem sine_solves :
    Solves 1 (fun x => Real.sin (2 * Real.pi * x)) 0 0
      (fun x => Real.sin (2 * Real.pi * x) / (4 * Real.pi ^ 2)) where
  regular := Regular.of_hasDerivAt sine_d1 sine_d2
  equation x _ := by
    rw [deriv_deriv_of_hasDerivAt sine_d1 sine_d2 x]
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  left := by simp
  right := by
    simp only [mul_one, Real.sin_two_pi, zero_div]

/-- **The known-solution example.**  On `{0, 0, 1/4, 1/2, 3/4, 1, 1}`, the checker accepts at the
tolerance `1/2` the one-layer network whose multipliers `R_(±1)` are the word nearest `1/(4π²)`, for
the forcing `sin(2πx)`, and the network's exact continuum prediction lies within the reported bound,
at most `1/2`, of the solution `sin(2πx) / (4π²)` at every point of `[0, 1]`. -/
theorem sine_certificate :
    let q := trigJets sineMesh 1.0 sinRe sinRe sinIm sinIm
    let r := fnoPoissonCheck sineMesh 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi exactKinds
      exactWidths exactModes exactParams 0.0 0.0 0.5
    r.status = 0 ∧ value r.bound.toBits ≤ 1 / 2 ∧
    ∀ t ∈ Icc 0 1, |prediction exactParams exactKinds exactWidths exactModes 1.0
      (fun _ x => Real.sin (2 * Real.pi * x)) t - Real.sin (2 * Real.pi * t) / (4 * Real.pi ^ 2)| ≤
      value r.bound.toBits :=
  have h := trig_certificate one_value.2 zero_lit_value.2 zero_lit_value.2 half_value.2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) sine_accepted.1 (Or.inl sine_accepted.2)
  ⟨sine_accepted.2, h.1 sine_accepted.2, fun t ht =>
    h.2 sinCoeff sinCoeff_in _ (fun x => (trigSeries_sin x).symm) _ sine_solves t ht⟩

/-- The same layer with the bias `b = 1`: its prediction `1 + r sin(2πx)` misses the solution by
`1 + (r - 1/(4π²)) sin(2πx)`, within `10⁻¹⁷` of 1 at every point. -/
def shiftParams : Array Float :=
  #[0.0, 1.0, Float.ofBits 0x3F99F02F6222C720, 0.0, Float.ofBits 0x3F99F02F6222C720, 0.0, 0.0, 0.0]

set_option maxHeartbeats 4000000 in
theorem shift_accepted :
    let q := trigJets sineMesh 1.0 sinRe sinRe sinIm sinIm
    (fnoPoissonCheck sineMesh 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi exactKinds exactWidths
      exactModes shiftParams 0.0 0.0 1.5).status = 0 := by
  decide +kernel

set_option exponentiation.threshold 2048 in
theorem three_halves_value : value (1.5 : Float).toBits = 3 / 2 := by
  have hb : (1.5 : Float).toBits = 0x3FF8000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FF8000000000000 = 3 * 2 ^ 1073 := by decide +kernel
  simp only [hb, value, hs]
  push_cast
  norm_num

/-- **A wrong network with a known solution.**  On the same mesh, the checker accepts the layer
with the bias 1 at the tolerance `3/2`, and its prediction lies within the reported bound, at most
`3/2`, of the solution `sin(2πx) / (4π²)` at every point of `[0, 1]`.  The prediction misses the
solution by `1 + (r - 1/(4π²)) sin(2πx)` (`shiftParams`), so the conclusion at `t = 0` forces the
bound to be at least 1; the reported value, 1.42, comes from evaluation of the program. -/
theorem shift_certificate :
    let q := trigJets sineMesh 1.0 sinRe sinRe sinIm sinIm
    let r := fnoPoissonCheck sineMesh 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi exactKinds
      exactWidths exactModes shiftParams 0.0 0.0 1.5
    r.status = 0 ∧ value r.bound.toBits ≤ 3 / 2 ∧
    ∀ t ∈ Icc 0 1, |prediction shiftParams exactKinds exactWidths exactModes 1.0
      (fun _ x => Real.sin (2 * Real.pi * x)) t - Real.sin (2 * Real.pi * t) / (4 * Real.pi ^ 2)| ≤
      value r.bound.toBits :=
  have h := trig_certificate one_value.2 zero_lit_value.2 zero_lit_value.2 three_halves_value
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) sine_accepted.1 (Or.inl shift_accepted)
  ⟨shift_accepted, h.1 shift_accepted, fun t ht =>
    h.2 sinCoeff sinCoeff_in _ (fun x => (trigSeries_sin x).symm) _ sine_solves t ht⟩

end Library.Numerics.Poisson.Fno
