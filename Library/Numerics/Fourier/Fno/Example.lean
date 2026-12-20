module

public import Library.Numerics.Fourier.Fno.Accept
public import Library.Numerics.Fourier.Layer.Example
import all Init.Data.Nat.Fold

@[expose] public section

/-!
Examples.  `sinInput_sound` takes the fixed input `z(x) = sin(2πx)` on `[0, 1]` through the Fourier
layer's `trigJets` with the coefficient boxes of `sin(2πx)` and discharges the input premise of
`fno_ibp_sound` for any network that accepts those jets: the output jets enclose the exact model of
the network applied to `sin(2πx)` with its first two derivatives on every cell.
-/

set_option exponentiation.threshold 4096

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Integration (node)
open Library.Numerics.Fourier.Layer (cellAt trigJets TrigJetsSpec trigJets_spec trigSeries
  InputJets sinRe sinIm sinCoeff sinCoeff_in trigSeries_sin)

/-- **The fixed input.**  When `trigJets` accepts the coefficient boxes of `sin(2πx)` on a mesh of
`[0, 1]` and `fno` accepts its jets, the output jets enclose every channel of the network's exact
model applied to `sin(2πx)` on every cell, and at every real point of `[0, 1]` some cell's
intervals contain each channel's value and first two derivatives. -/
theorem sinInput_sound (xs : Array Float) (kinds widths modes : Array UInt64) (P : Array Float)
    (h0 : xs.size < 2 ^ 29) (hk : kinds.size < 2 ^ 29) (hw : widths.size < 2 ^ 29)
    (hm : modes.size < 2 ^ 29) (hP : P.size < 2 ^ 29)
    (hq : (trigJets xs 1.0 sinRe sinRe sinIm sinIm).status = 0)
    (hs : (fno xs 1.0 (trigJets xs 1.0 sinRe sinRe sinIm sinIm).vlo
      (trigJets xs 1.0 sinRe sinRe sinIm sinIm).vhi (trigJets xs 1.0 sinRe sinRe sinIm sinIm).d1lo
      (trigJets xs 1.0 sinRe sinRe sinIm sinIm).d1hi (trigJets xs 1.0 sinRe sinRe sinIm sinIm).d2lo
      (trigJets xs 1.0 sinRe sinRe sinIm sinIm).d2hi kinds widths modes P).status = 0) :
    let q := trigJets xs 1.0 sinRe sinRe sinIm sinIm
    let r := fno xs 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi kinds widths modes P
    let u := netMap P kinds widths modes 1 (fun _ x => Real.sin (2 * Real.pi * x)) kinds.size
    FieldJets xs (xs.size - 1) widths[kinds.size]!.toNat r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi u ∧
      ∀ c < widths[kinds.size]!.toNat, ∀ x ∈ Set.Icc 0 1, ∃ i < xs.size - 1,
        x ∈ Set.Icc (node xs i) (node xs (i + 1)) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi (c * (xs.size - 1) + i)).val
          (u c x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi (c * (xs.size - 1) + i)).d1
          (deriv (u c) x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi (c * (xs.size - 1) + i)).d2
          (deriv (deriv (u c)) x) := by
  intro q r u
  obtain ⟨-, -, -, hacc⟩ := trigJets_spec xs 1.0 sinRe sinRe sinIm sinIm (by omega)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨-, hsz, hin⟩ := hacc hq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsz
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsz
  have hL : value (1.0 : Float).toBits = 1 := one_value.2
  obtain ⟨hv, -, hz⟩ := fno_ibp_sound xs 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi kinds widths
    modes P h0 hk hw hm hP (by rw [s1]; omega) (by rw [s2]; omega) (by rw [s3]; omega)
    (by rw [s4]; omega) (by rw [s5]; omega) (by rw [s6]; omega) hs
  obtain ⟨hs2, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨hvsz, -⟩, -⟩⟩ := hv
  -- the input field has one channel
  have hw0 : widths[0]!.toNat = 1 := by
    rw [s1] at hvsz
    have : widths[0]!.toNat * (xs.size - 1) = 1 * (xs.size - 1) := by rw [← hvsz]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have hj := hin sinCoeff (by rw [show sinRe.size / 2 = 1 from rfl]; exact sinCoeff_in)
  rw [show sinRe.size / 2 = 1 from rfl, hL] at hj
  have hfun : trigSeries 1 1 sinCoeff = fun x => Real.sin (2 * Real.pi * x) :=
    funext trigSeries_sin
  rw [hfun] at hj
  have hfield : FieldJets xs (xs.size - 1) widths[0]!.toNat q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi
      (fun _ x => Real.sin (2 * Real.pi * x)) := by
    intro c hc i hi
    rw [hw0] at hc
    obtain rfl : c = 0 := by omega
    rw [zero_mul, zero_add]
    exact hj i (by rw [s1]; exact hi)
  have := hz _ hfield
  rw [hL] at this
  obtain ⟨hF, hpt⟩ := this
  exact ⟨hF, fun c hc x hx => hpt c hc x hx⟩

/-! ### An accepted network -/

/-- The mesh `{0, 1/2, 1}` of `[0, 1]`. -/
def mesh2 : Array Float := #[0.0, 0.5, 1.0]

/-- The jets of the constant input `1/2` on the two cells. -/
def halfIn : Array Float := #[0.5, 0.5]
def zeroIn : Array Float := #[0.0, 0.0]

/-- The synthetic network of the cases with one Fourier layer: lifting from 1 to 2 channels, a
Fourier layer with the modes `0, ±1`, tanh, and projection to 1 channel, with weights that are
multiples of `1/16` and multipliers that are such multiples divided by 3. -/
def net1Kinds : Array UInt64 := #[0, 2, 1, 0]
def net1Widths : Array UInt64 := #[1, 2, 2, 2, 1]
def net1Modes : Array UInt64 := #[0, 1, 0, 0]
def net1Params : Array Float := #[Float.ofBits 0x3FC8000000000000, Float.ofBits 0x3FD8000000000000,
  Float.ofBits 0xBFE0000000000000, Float.ofBits 0xBFD4000000000000, Float.ofBits 0x3FC0000000000000,
  Float.ofBits 0x3FD4000000000000, Float.ofBits 0x3FE0000000000000, Float.ofBits 0xBFD8000000000000,
  Float.ofBits 0xBFC8000000000000, Float.ofBits 0x0000000000000000, Float.ofBits 0xBFB5555555555555,
  Float.ofBits 0xBF95555555555555, Float.ofBits 0x3FA5555555555555, Float.ofBits 0x3FBAAAAAAAAAAAAB,
  Float.ofBits 0x3FC5555555555555, Float.ofBits 0xBFC0000000000000, Float.ofBits 0xBFB0000000000000,
  Float.ofBits 0x0000000000000000, Float.ofBits 0x3FB0000000000000, Float.ofBits 0x3FC0000000000000,
  Float.ofBits 0xBFC5555555555555, Float.ofBits 0xBFBAAAAAAAAAAAAB, Float.ofBits 0xBFA5555555555555,
  Float.ofBits 0x3F95555555555555, Float.ofBits 0x3FB5555555555555, Float.ofBits 0x3FC2AAAAAAAAAAAB,
  Float.ofBits 0xBFC2AAAAAAAAAAAB, Float.ofBits 0xBFB5555555555555, Float.ofBits 0xBF95555555555555,
  Float.ofBits 0x3FA5555555555555, Float.ofBits 0x3FBAAAAAAAAAAAAB, Float.ofBits 0x3FC5555555555555,
  Float.ofBits 0xBFC0000000000000, Float.ofBits 0xBFB0000000000000, Float.ofBits 0x0000000000000000,
  Float.ofBits 0x3FC8000000000000, Float.ofBits 0x3FD8000000000000]

theorem net1_valid : ValidFno mesh2 1.0 halfIn halfIn zeroIn zeroIn zeroIn zeroIn net1Kinds
    net1Widths net1Modes net1Params :=
  (validFno_iff (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp (by decide +kernel)

theorem net1_params_le : ∀ j < net1Params.size, |value net1Params[j]!.toBits| ≤ 1 := by
  have hchk : ∀ j < net1Params.size, net1Params[j]! ≤ 1.0 ∧ -1.0 ≤ net1Params[j]! := by
    decide +kernel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfin, -⟩ := net1_valid
  intro j hj
  obtain ⟨a, b⟩ := hchk j hj
  rw [le_iff_value (hfin j hj) one_value.1, one_value.2] at a
  rw [le_iff_value neg_one_lit.1 (hfin j hj), neg_one_lit.2] at b
  exact abs_le.mpr ⟨b, a⟩

theorem net1_limits : FnoLimits mesh2 1.0 halfIn halfIn zeroIn zeroIn zeroIn zeroIn net1Kinds
    net1Widths net1Modes net1Params 1 1 := by
  have hL : value (1.0 : Float).toBits = 1 := one_value.2
  have hh : ∀ k < 2, |value halfIn[k]!.toBits| ≤ 1 := fun k hk => by
    have : halfIn[k]! = 0.5 := by interval_cases k <;> rfl
    rw [this, half_value.2]; norm_num
  have hz : ∀ k < 2, |value zeroIn[k]!.toBits| ≤ 1 := fun k hk => by
    have : zeroIn[k]! = 0.0 := by interval_cases k <;> rfl
    rw [this, zero_lit_value.2]; norm_num
  have w0 : net1Widths[0]!.toNat = 1 := by decide
  refine ⟨by rw [hL]; norm_num, by rw [hL]; norm_num, le_rfl, by norm_num, net1_params_le, le_rfl,
    ?_, ?_⟩
  · rw [w0, show mesh2.size - 1 = 2 from rfl, one_mul]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hh, hh, hz, hz, hz, hz⟩
  · rw [hL]
    intro l hl
    have hl' : l < 4 := hl
    have k0 : net1Kinds[0]!.toNat = 0 := by decide
    have k1 : net1Kinds[1]!.toNat = 2 := by decide
    have k2 : net1Kinds[2]!.toNat = 1 := by decide
    have k3 : net1Kinds[3]!.toNat = 0 := by decide
    have v0 : net1Widths[0]!.toNat = 1 := by decide
    have v1 : net1Widths[1]!.toNat = 2 := by decide
    have v2 : net1Widths[2]!.toNat = 2 := by decide
    have m0 : net1Modes[0]!.toNat = 0 := by decide
    have m1 : net1Modes[1]!.toNat = 1 := by decide
    have m2 : net1Modes[2]!.toNat = 0 := by decide
    interval_cases l <;>
      simp only [budget, layerBound, chanBound, specT, omegaB, limitOf, k0, k1, k2, k3, v0, v1, v2,
        m0, m1, m2] <;> norm_num

/-- **An accepted network.**  The synthetic network with one Fourier layer is accepted on the mesh
`{0, 1/2, 1}` for the constant input `1/2` by `fno_accepts` within its stated limits, and its
output jets enclose the exact model applied to the constant `1/2` on both cells. -/
theorem net1_accepted :
    let r := fno mesh2 1.0 halfIn halfIn zeroIn zeroIn zeroIn zeroIn net1Kinds net1Widths net1Modes
      net1Params
    r.status = 0 ∧ FieldJets mesh2 2 1 r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
      (netMap net1Params net1Kinds net1Widths net1Modes 1 (fun _ _ => 1 / 2) 4) := by
  intro r
  have hacc := (fno_accepts mesh2 1.0 halfIn halfIn zeroIn zeroIn zeroIn zeroIn net1Kinds
    net1Widths net1Modes net1Params (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) net1_valid
    net1_limits).1
  obtain ⟨-, -, hz⟩ := fno_ibp_sound mesh2 1.0 halfIn halfIn zeroIn zeroIn zeroIn zeroIn net1Kinds
    net1Widths net1Modes net1Params (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hacc
  have hin : FieldJets mesh2 (mesh2.size - 1) net1Widths[0]!.toNat halfIn halfIn zeroIn zeroIn
      zeroIn zeroIn fun _ _ => 1 / 2 := by
    intro c hc i hi
    have hc0 : c = 0 := by
      have : net1Widths[0]!.toNat = 1 := by decide
      omega
    have hi2 : i < 2 := hi
    subst hc0
    have e1 : halfIn[0 * (mesh2.size - 1) + i]! = 0.5 := by interval_cases i <;> rfl
    have e2 : zeroIn[0 * (mesh2.size - 1) + i]! = 0.0 := by interval_cases i <;> rfl
    have ch : Contains (⟨0, 0.5, 0.5⟩ : Interval) (1 / 2) :=
      ⟨rfl, half_value.1, half_value.1, half_value.2.le, half_value.2.ge⟩
    unfold cellAt
    rw [e1, e2]
    exact jetOn_const ch zero_contains zero_contains _ _
  have := (hz _ hin).1
  rw [one_value.2] at this
  exact ⟨hacc, this⟩

end Library.Numerics.Fourier.Fno
