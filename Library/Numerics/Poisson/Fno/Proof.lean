module

public import Library.Numerics.Poisson.Fno.Spec
public import Library.Numerics.Fourier.Fno.Proof
public import Library.Numerics.Poisson.Network.Proof

@[expose] public section

/-!
The parts of the checker's soundness: the input check against `ValidPoissonFno`, the regularity of a
function that jets enclose on the cells of a mesh, and the bounds of one cell's residual, of the
boundary gaps, and of the loop over the cells.
-/

namespace Library.Numerics.Poisson.Fno

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Integration (node ValidNodes)
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64)
open Library.Numerics.Fourier.Fno (ValidFno validFno validFno_iff)
open Library.Numerics.Poisson.Checker (slope_bound)
open Library.Numerics.Poisson.Network (neg_one_not contains_point)
open Library.Numerics.Poisson.Rectangle.Checker (maxLoop)
open Library.Numerics.Interval.Cells (slope)

/-- The program's input check is `ValidPoissonFno`. -/
theorem poissonFnoOk_iff {xs vlo vhi d1lo d1hi d2lo d2hi P : Array Float} {L g₀ g₁ tol : Float}
    {kinds widths modes : Array UInt64} (h0 : xs.size < 2 ^ 64) (hk : kinds.size < 2 ^ 64)
    (hw : widths.size < 2 ^ 64) (hm : modes.size < 2 ^ 64) (hP : P.size < 2 ^ 64)
    (h1 : vlo.size < 2 ^ 64) (h2 : vhi.size < 2 ^ 64) (h3 : d1lo.size < 2 ^ 64)
    (h4 : d1hi.size < 2 ^ 64) (h5 : d2lo.size < 2 ^ 64) (h6 : d2hi.size < 2 ^ 64) :
    poissonFnoOk xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol = true ↔
      ValidPoissonFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol := by
  have hiff := validFno_iff (xs := xs) (L := L) (vlo := vlo) (vhi := vhi) (d1lo := d1lo)
    (d1hi := d1hi) (d2lo := d2lo) (d2hi := d2hi) (kinds := kinds) (widths := widths)
    (modes := modes) (P := P) h0 hk hw hm hP h1 h2 h3 h4 h5 h6
  have e1 : ∀ w : UInt64, w = 1 ↔ w.toNat = 1 := fun w =>
    ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.mp (by rw [h]; rfl)⟩
  unfold poissonFnoOk ValidPoissonFno
  by_cases hv : validFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P = true
  · rw [ite_eq_left hv]
    simp only [Bool.and_eq_true, beq_iff_eq, finite_iff, UInt64.toNat_zero, toNat_toUInt64 hk, e1]
    constructor
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
      exact ⟨hiff.mp hv, a, b, c, d, e⟩
    · rintro ⟨-, a, b, c, d, e⟩
      exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  · rw [ite_eq_right hv]
    simp only [Bool.false_eq_true, false_iff, not_and]
    exact fun h => absurd (hiff.mpr h) hv

/-- A function that jets enclose on cells covering `[0, L]` is continuous on `[0, L]` and twice
differentiable on `(0, L)`: the jet family's `JetOn` gives a derivative in a neighborhood of every
point of a closed cell. -/
theorem regular_of_jetOn {L : ℝ} {n : ℕ} {a : ℕ → ℝ} {J : ℕ → Jet2} {f : ℝ → ℝ}
    (hcov : ∀ x ∈ Icc 0 L, ∃ i < n, x ∈ Icc (a i) (a (i + 1)))
    (hJ : ∀ i < n, JetOn (J i) (a i) (a (i + 1)) f) : Regular L f := by
  have hd : ∀ x ∈ Icc 0 L, ∃ f₁ f₂ : ℝ → ℝ, (∀ᶠ y in nhds x, HasDerivAt f (f₁ y) y) ∧
      HasDerivAt f₁ (f₂ x) x := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcov x hx
    obtain ⟨f₁, f₂, h⟩ := hJ i hi
    exact ⟨f₁, f₂, (h x hxi).1, (h x hxi).2.1⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨f₁, -, he, -⟩ := hd x hx
    exact he.self_of_nhds.continuousAt.continuousWithinAt
  · obtain ⟨f₁, -, he, -⟩ := hd x (Ioo_subset_Icc_self hx)
    exact he.self_of_nhds.differentiableAt.differentiableWithinAt
  · obtain ⟨f₁, f₂, he, h2⟩ := hd x (Ioo_subset_Icc_self hx)
    have hev : deriv f =ᶠ[nhds x] f₁ := he.mono fun y hy => hy.deriv
    exact (h2.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

/-- A nonnegative `cellResidual` is a finite bound on `|-y - a|` for every `y` in the cell's
second-derivative interval and every `a` in its forcing interval. -/
theorem cellResidual_sound {alo ahi d2lo d2hi : Array Float} {i : UInt64}
    (h : (0.0 : Float) ≤ cellResidual alo ahi d2lo d2hi i) :
    Finite (cellResidual alo ahi d2lo d2hi i).toBits ∧
      0 ≤ value (cellResidual alo ahi d2lo d2hi i).toBits ∧
      ∀ y a, Contains (cellI d2lo d2hi i) y → Contains (cellI alo ahi i) a →
        |-y - a| ≤ value (cellResidual alo ahi d2lo d2hi i).toBits := by
  obtain ⟨fs, s0, hs⟩ := slope_bound h
  exact ⟨fs, s0, fun y a hy ha => hs _ (encloses_sub (encloses_neg fun _ => hy) fun _ => ha)⟩

/-- A nonnegative `endGap` is a finite bound on `|y - g|` for every `y` in the cell's value
interval. -/
theorem endGap_sound {vlo vhi : Array Float} {i : UInt64} {g : Float} (hg : Finite g.toBits)
    (h : (0.0 : Float) ≤ endGap vlo vhi i g) :
    Finite (endGap vlo vhi i g).toBits ∧ 0 ≤ value (endGap vlo vhi i g).toBits ∧
      ∀ y, Contains (cellI vlo vhi i) y → |y - value g.toBits| ≤ value (endGap vlo vhi i g).toBits := by
  obtain ⟨fs, s0, hs⟩ := slope_bound h
  exact ⟨fs, s0, fun y hy => hs _ (encloses_sub (fun _ => hy) fun _ => contains_point hg)⟩

/-- With its flag set, `residualMax` is a finite nonnegative word at least every cell's
`cellResidual`, each of which is nonnegative. -/
theorem residualMax_sound {alo ahi d2lo d2hi : Array Float} {n : UInt64}
    (h : (residualMax alo ahi d2lo d2hi n).1 = true) :
    Finite (residualMax alo ahi d2lo d2hi n).2.toBits ∧
      0 ≤ value (residualMax alo ahi d2lo d2hi n).2.toBits ∧
      ∀ k < n.toNat, (0.0 : Float) ≤ cellResidual alo ahi d2lo d2hi (UInt64.ofNat k) ∧
        value (cellResidual alo ahi d2lo d2hi (UInt64.ofNat k)).toBits ≤
          value (residualMax alo ahi d2lo d2hi n).2.toBits := by
  have hcell : ∀ k, decide ((0.0 : Float) ≤ cellResidual alo ahi d2lo d2hi k) = true →
      Finite (cellResidual alo ahi d2lo d2hi k).toBits :=
    fun k hk => (slope_bound (of_decide_eq_true hk)).1
  unfold residualMax at h ⊢
  obtain ⟨-, fe, ge, hk⟩ := maxLoop (ok := fun i => decide ((0.0 : Float) ≤
      cellResidual alo ahi d2lo d2hi i))
    (w := fun i => cellResidual alo ahi d2lo d2hi i) hcell (fun _ => zero_lit_value.1) h
  rw [zero_lit_value.2] at ge
  exact ⟨fe, ge, fun k hk' => ⟨of_decide_eq_true (hk k hk').1, (hk k hk').2⟩⟩

/-- The interval of a cell of the six arrays' jet at position `i`. -/
theorem cellAt_d2 {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {i : ℕ} (hi : i < 2 ^ 64) :
    (Library.Numerics.Fourier.Layer.cellAt vlo vhi d1lo d1hi d2lo d2hi i).d2 =
      cellI d2lo d2hi (UInt64.ofNat i) := by
  simp only [Library.Numerics.Fourier.Layer.cellAt, cellI,
    Library.Numerics.LinearAlgebra.Interval.ofNat_toNat hi]

theorem cellAt_val {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {i : ℕ} (hi : i < 2 ^ 64) :
    (Library.Numerics.Fourier.Layer.cellAt vlo vhi d1lo d1hi d2lo d2hi i).val =
      cellI vlo vhi (UInt64.ofNat i) := by
  simp only [Library.Numerics.Fourier.Layer.cellAt, cellI,
    Library.Numerics.LinearAlgebra.Interval.ofNat_toNat hi]

end Library.Numerics.Poisson.Fno
