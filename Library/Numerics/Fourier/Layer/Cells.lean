module

public import Library.Numerics.Fourier.Layer.Input
public import Library.Numerics.Interval.Cells.Proof

@[expose] public section

/-!
The layer's cell relation and the cell family's.  The input certificate of the layer is a jet per
closed cell of the mesh, the jet family's `JetOn`, which carries the cell family's relation `Fits`
to second order: `jets_fits` states that jets on the cells of a nondecreasing mesh give `Fits` with
the value intervals as the node intervals and any slope bounds `M_i` at least the magnitudes of the
derivative intervals' ends, such as the cell family's `slope` of each derivative interval.  So every
input that meets the layer's certificate meets the cell family's (`input_fits`), and the output jets
of an accepted layer are a cell certificate for the layer `y` (`output_fits`), on which the cell
family's `cellBounds` and `regionBound` bound `y` over the domain.  Conversely, a cell certificate
for `z` that the cell family's `cellBounds` accepts supplies the value intervals of the input jets,
to which intervals that enclose `z'` and `z''` on every closed cell add the derivatives
(`inputJets_of_fits`).
-/

namespace Library.Numerics.Fourier.Layer

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Integration (node)

/-- Jets on the cells of a nondecreasing mesh give the cell family's `Fits` with the value intervals
and any slope bounds over the derivative intervals. -/
theorem jets_fits {xs vlo vhi d1lo d1hi d2lo d2hi m : Array Float} {f : ℝ → ℝ}
    (hmono : ∀ i < vlo.size, node xs i ≤ node xs (i + 1))
    (hj : ∀ i < vlo.size,
      JetOn (cellAt vlo vhi d1lo d1hi d2lo d2hi i) (node xs i) (node xs (i + 1)) f)
    (hm : ∀ i < vlo.size, |value d1lo[i]!.toBits| ≤ value m[i]!.toBits ∧
      |value d1hi[i]!.toBits| ≤ value m[i]!.toBits) :
    Library.Numerics.Interval.Cells.Fits xs vlo vhi m f := by
  apply Library.Numerics.Interval.Cells.fits_of_hasDerivAt (f' := deriv f)
  · intro i hi
    obtain ⟨f₁, f₂, hf⟩ := hj i hi
    obtain ⟨-, -, c, -, -⟩ := hf (node xs i) ⟨le_rfl, hmono i hi⟩
    exact ⟨c.2.2.2.1, c.2.2.2.2⟩
  · intro i hi t ht
    obtain ⟨f₁, f₂, hf⟩ := hj i hi
    exact (hf t ht).1.self_of_nhds.continuousAt.continuousWithinAt
  · intro i hi t h1 h2
    have ht : t ∈ Set.Icc (node xs i) (node xs (i + 1)) := ⟨h1.le, h2.le⟩
    have hd := (hj i hi).deriv_mem ht
    obtain ⟨f₁, f₂, hf⟩ := hj i hi
    refine ⟨?_, ?_⟩
    · have := (hf t ht).1.self_of_nhds
      rw [this.deriv]
      exact this
    · obtain ⟨-, -, -, l, u⟩ := hd
      simp only [cellAt] at l u
      obtain ⟨m1, m2⟩ := hm i hi
      show |deriv f t| ≤ value m[i]!.toBits
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (value d1lo[i]!.toBits)]
      · linarith [le_abs_self (value d1hi[i]!.toBits)]

/-- Every input that meets the layer's certificate meets the cell family's `Fits` with the input's
value intervals and slope bounds over its derivative intervals. -/
theorem input_fits {xs vlo vhi d1lo d1hi d2lo d2hi m : Array Float} {L w b : Float}
    {rre rim : Array Float} (hv : ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim)
    {z : ℝ → ℝ} (hz : InputJets xs vlo vhi d1lo d1hi d2lo d2hi z)
    (hm : ∀ i < vlo.size, |value d1lo[i]!.toBits| ≤ value m[i]!.toBits ∧
      |value d1hi[i]!.toBits| ≤ value m[i]!.toBits) :
    Library.Numerics.Interval.Cells.Fits xs vlo vhi m z :=
  jets_fits (fun i hi => (mesh_of_valid hv).2.2.2.2.2 i hi) hz hm

/-- The output jets of an accepted layer are a cell certificate for the layer `y`, with their
value intervals and slope bounds over their derivative intervals. -/
theorem output_fits (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) (h0 : xs.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29)
    (h2 : vhi.size < 2 ^ 29) (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29)
    (h5 : d2lo.size < 2 ^ 29) (h6 : d2hi.size < 2 ^ 29) (h7 : rre.size < 2 ^ 29)
    (h8 : rim.size < 2 ^ 29)
    (hs : (fourierLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim).status = 0)
    {z : ℝ → ℝ} (hz : InputJets xs vlo vhi d1lo d1hi d2lo d2hi z) (m : Array Float)
    (hm : let r := fourierLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim
      ∀ i < r.vlo.size, |value r.d1lo[i]!.toBits| ≤ value m[i]!.toBits ∧
        |value r.d1hi[i]!.toBits| ≤ value m[i]!.toBits) :
    let r := fourierLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim
    Library.Numerics.Interval.Cells.Fits xs r.vlo r.vhi m
      (layer (value L.toBits) (value w.toBits) (value b.toBits) (rre.size / 2)
        (mult rre rim (rre.size / 2)) z) := by
  intro r
  obtain ⟨hv, -, hout, -, hz'⟩ := fourierLayer_sound xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim h0 h1
    h2 h3 h4 h5 h6 h7 h8 hs
  have hsz : r.vlo.size = vlo.size := (hout.1 r.vlo (List.mem_cons.mpr (Or.inl rfl))).1
  refine jets_fits (fun i hi => (mesh_of_valid hv).2.2.2.2.2 i (by rw [← hsz]; exact hi))
    (fun i hi => (hz' z hz).1 i (by rw [← hsz]; exact hi)) hm

/-- A cell certificate supplies the input's value intervals: when `z` meets the cell family's `Fits`
with node intervals `lo`, `hi` and slope bounds `m` on the mesh `xs` and the cell family's
`cellBounds` accepts, its whole-cell intervals, with derivative intervals that enclose `z'` and
`z''` at every point of every closed cell, meet the layer's input certificate. -/
theorem inputJets_of_fits {xs lo hi m d1lo d1hi d2lo d2hi : Array Float} {z : ℝ → ℝ}
    (h0 : xs.size < 2 ^ 63) (h1 : lo.size < 2 ^ 63) (h2 : hi.size < 2 ^ 63) (h3 : m.size < 2 ^ 63)
    (hs : (Library.Numerics.Interval.Cells.cellBounds xs lo hi m).status = 0)
    (hf : Library.Numerics.Interval.Cells.Fits xs lo hi m z)
    (hd : ∀ i < lo.size, ∃ z₁ z₂ : ℝ → ℝ, ∀ x ∈ Set.Icc (node xs i) (node xs (i + 1)),
      (∀ᶠ y in nhds x, HasDerivAt z (z₁ y) y) ∧ HasDerivAt z₁ (z₂ x) x ∧
      Contains (⟨0, d1lo[i]!, d1hi[i]!⟩ : Interval) (z₁ x) ∧
      Contains (⟨0, d2lo[i]!, d2hi[i]!⟩ : Interval) (z₂ x)) :
    let r := Library.Numerics.Interval.Cells.cellBounds xs lo hi m
    InputJets xs r.lo r.hi d1lo d1hi d2lo d2hi z := by
  intro r
  obtain ⟨-, -, hacc, -⟩ := Library.Numerics.Interval.Cells.cellBounds_sound h0 h1 h2 h3
  obtain ⟨-, hsz, -, hcell⟩ := hacc hs
  intro i hi
  rw [hsz] at hi
  obtain ⟨z₁, z₂, h⟩ := hd i hi
  obtain ⟨⟨fl, fh, -⟩, hb⟩ := hcell i hi
  refine ⟨z₁, z₂, fun x hx => ?_⟩
  obtain ⟨e, d, c1, c2⟩ := h x hx
  obtain ⟨b1, b2⟩ := hb z hf x hx.1 hx.2
  exact ⟨e, d, ⟨rfl, fl, fh, b1, b2⟩, c1, c2⟩

end Library.Numerics.Fourier.Layer
