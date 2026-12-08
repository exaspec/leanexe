module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Spec
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
The real specification of certified complex weighted sums.  A complex weight `w j` has its real
part in the box `[wrl, wrh]` and its imaginary part in `[wil, wih]`, and a complex value `f j` its
parts in `[frl, frh]` and `[fil, fih]`; the four parts vary independently.  The sum is
`Σⱼ wⱼ fⱼ` in `ℂ`.  Over the boxes, its real part `Σⱼ (Re wⱼ Re fⱼ - Im wⱼ Im fⱼ)` has the least
value `reLow` and the greatest value `reHigh`, and its imaginary part
`Σⱼ (Re wⱼ Im fⱼ + Im wⱼ Re fⱼ)` the least value `imLow` and the greatest value `imHigh`, since
each product involves its own two parts (`complex_sum_bounds` for the bounds, and `exists_reLow`,
`exists_reHigh`, `exists_imLow`, and `exists_imHigh` for their attainment).  A remainder applies
to each component separately, and a bound on the complex norm gives both components
(`complex_composition`).
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval

/-- The complex vector `w` has real parts in `[rl, rh]` and imaginary parts in `[il, ih]`. -/
def InBox {n : ℕ} (w : Fin n → ℂ) (rl rh il ih : Fin n → ℝ) : Prop :=
  (fun j => (w j).re) ∈ Set.Icc rl rh ∧ (fun j => (w j).im) ∈ Set.Icc il ih

/-- The smallest real part of `Σⱼ wⱼ fⱼ` over the boxes. -/
noncomputable def reLow {n : ℕ} (wrl wrh wil wih frl frh fil fih : Fin n → ℝ) : ℝ :=
  ∑ j, (prodLow (wrl j) (wrh j) (frl j) (frh j) - prodHigh (wil j) (wih j) (fil j) (fih j))

/-- The largest real part of `Σⱼ wⱼ fⱼ` over the boxes. -/
noncomputable def reHigh {n : ℕ} (wrl wrh wil wih frl frh fil fih : Fin n → ℝ) : ℝ :=
  ∑ j, (prodHigh (wrl j) (wrh j) (frl j) (frh j) - prodLow (wil j) (wih j) (fil j) (fih j))

/-- The smallest imaginary part of `Σⱼ wⱼ fⱼ` over the boxes. -/
noncomputable def imLow {n : ℕ} (wrl wrh wil wih frl frh fil fih : Fin n → ℝ) : ℝ :=
  ∑ j, (prodLow (wrl j) (wrh j) (fil j) (fih j) + prodLow (wil j) (wih j) (frl j) (frh j))

/-- The largest imaginary part of `Σⱼ wⱼ fⱼ` over the boxes. -/
noncomputable def imHigh {n : ℕ} (wrl wrh wil wih frl frh fil fih : Fin n → ℝ) : ℝ :=
  ∑ j, (prodHigh (wrl j) (wrh j) (fil j) (fih j) + prodHigh (wil j) (wih j) (frl j) (frh j))

/-- The magnitude of the real parts' products: `Σⱼ (|Re w| |Re f| + |Im w| |Im f|)` with each
factor at its largest magnitude. -/
noncomputable def reMag {n : ℕ} (wrl wrh wil wih frl frh fil fih : Fin n → ℝ) : ℝ :=
  ∑ j, (max |wrl j| |wrh j| * max |frl j| |frh j| + max |wil j| |wih j| * max |fil j| |fih j|)

/-- The magnitude of the imaginary parts' products. -/
noncomputable def imMag {n : ℕ} (wrl wrh wil wih frl frh fil fih : Fin n → ℝ) : ℝ :=
  ∑ j, (max |wrl j| |wrh j| * max |fil j| |fih j| + max |wil j| |wih j| * max |frl j| |frh j|)

/-- Valid input of the complex weighted sum: the real parts and the imaginary parts are valid input
of `weightedSum`, of one length. -/
def ValidComplex (wrl wrh wil wih frl frh fil fih : Array Float) (rre rim : Float) : Prop :=
  wil.size = wrl.size ∧ ValidSum wrl wrh frl frh rre ∧ ValidSum wil wih fil fih rim

theorem sum_re {n : ℕ} (w f : Fin n → ℂ) :
    (∑ j, w j * f j).re = ∑ j, ((w j).re * (f j).re - (w j).im * (f j).im) := by
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.mul_re _ _

theorem sum_im {n : ℕ} (w f : Fin n → ℂ) :
    (∑ j, w j * f j).im = ∑ j, ((w j).re * (f j).im + (w j).im * (f j).re) := by
  rw [Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.mul_im _ _

/-- **The bounds.**  For weights and values in the boxes, the real part of `Σⱼ wⱼ fⱼ` lies in
`[reLow, reHigh]` and its imaginary part in `[imLow, imHigh]`. -/
theorem complex_sum_bounds {n : ℕ} {wrl wrh wil wih frl frh fil fih : Fin n → ℝ}
    {w f : Fin n → ℂ} (hw : InBox w wrl wrh wil wih) (hf : InBox f frl frh fil fih) :
    let S := ∑ j, w j * f j
    (reLow wrl wrh wil wih frl frh fil fih ≤ S.re ∧ S.re ≤ reHigh wrl wrh wil wih frl frh fil fih) ∧
      (imLow wrl wrh wil wih frl frh fil fih ≤ S.im ∧ S.im ≤ imHigh wrl wrh wil wih frl frh fil fih) := by
  intro S
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := hw
  obtain ⟨⟨s1, s2⟩, ⟨t1, t2⟩⟩ := hf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [sum_re]
    exact Finset.sum_le_sum fun j _ => sub_le_sub (prodLow_le (r1 j) (r2 j) (s1 j) (s2 j))
      (le_prodHigh (i1 j) (i2 j) (t1 j) (t2 j))
  · rw [sum_re]
    exact Finset.sum_le_sum fun j _ => sub_le_sub (le_prodHigh (r1 j) (r2 j) (s1 j) (s2 j))
      (prodLow_le (i1 j) (i2 j) (t1 j) (t2 j))
  · rw [sum_im]
    exact Finset.sum_le_sum fun j _ => add_le_add (prodLow_le (r1 j) (r2 j) (t1 j) (t2 j))
      (prodLow_le (i1 j) (i2 j) (s1 j) (s2 j))
  · rw [sum_im]
    exact Finset.sum_le_sum fun j _ => add_le_add (le_prodHigh (r1 j) (r2 j) (t1 j) (t2 j))
      (le_prodHigh (i1 j) (i2 j) (s1 j) (s2 j))

/-- The complex vector with the given real and imaginary parts. -/
noncomputable def cvec {n : ℕ} (re im : Fin n → ℝ) : Fin n → ℂ := fun j => ⟨re j, im j⟩

theorem inBox_cvec {n : ℕ} {rl rh il ih re im : Fin n → ℝ} (hre : re ∈ Set.Icc rl rh)
    (him : im ∈ Set.Icc il ih) : InBox (cvec re im) rl rh il ih := ⟨hre, him⟩

/-- `reLow` is the real part of a sum of the boxes. -/
theorem exists_reLow {n : ℕ} {wrl wrh wil wih frl frh fil fih : Fin n → ℝ} (h1 : wrl ≤ wrh)
    (h2 : wil ≤ wih) (h3 : frl ≤ frh) (h4 : fil ≤ fih) :
    ∃ w f, InBox w wrl wrh wil wih ∧ InBox f frl frh fil fih ∧
      (∑ j, w j * f j).re = reLow wrl wrh wil wih frl frh fil fih := by
  choose a c ha hc hac using fun j => exists_prodLow (h1 j) (h3 j)
  choose b d hb hd hbd using fun j => exists_prodHigh (h2 j) (h4 j)
  refine ⟨cvec a b, cvec c d, ⟨⟨fun j => (ha j).1, fun j => (ha j).2⟩, ⟨fun j => (hb j).1,
    fun j => (hb j).2⟩⟩, ⟨⟨fun j => (hc j).1, fun j => (hc j).2⟩, ⟨fun j => (hd j).1,
    fun j => (hd j).2⟩⟩, ?_⟩
  rw [sum_re]
  exact Finset.sum_congr rfl fun j _ => by simp only [cvec]; rw [hac j, hbd j]

/-- `reHigh` is the real part of a sum of the boxes. -/
theorem exists_reHigh {n : ℕ} {wrl wrh wil wih frl frh fil fih : Fin n → ℝ} (h1 : wrl ≤ wrh)
    (h2 : wil ≤ wih) (h3 : frl ≤ frh) (h4 : fil ≤ fih) :
    ∃ w f, InBox w wrl wrh wil wih ∧ InBox f frl frh fil fih ∧
      (∑ j, w j * f j).re = reHigh wrl wrh wil wih frl frh fil fih := by
  choose a c ha hc hac using fun j => exists_prodHigh (h1 j) (h3 j)
  choose b d hb hd hbd using fun j => exists_prodLow (h2 j) (h4 j)
  refine ⟨cvec a b, cvec c d, ⟨⟨fun j => (ha j).1, fun j => (ha j).2⟩, ⟨fun j => (hb j).1,
    fun j => (hb j).2⟩⟩, ⟨⟨fun j => (hc j).1, fun j => (hc j).2⟩, ⟨fun j => (hd j).1,
    fun j => (hd j).2⟩⟩, ?_⟩
  rw [sum_re]
  exact Finset.sum_congr rfl fun j _ => by simp only [cvec]; rw [hac j, hbd j]

/-- `imLow` is the imaginary part of a sum of the boxes. -/
theorem exists_imLow {n : ℕ} {wrl wrh wil wih frl frh fil fih : Fin n → ℝ} (h1 : wrl ≤ wrh)
    (h2 : wil ≤ wih) (h3 : frl ≤ frh) (h4 : fil ≤ fih) :
    ∃ w f, InBox w wrl wrh wil wih ∧ InBox f frl frh fil fih ∧
      (∑ j, w j * f j).im = imLow wrl wrh wil wih frl frh fil fih := by
  choose a d ha hd had using fun j => exists_prodLow (h1 j) (h4 j)
  choose b c hb hc hbc using fun j => exists_prodLow (h2 j) (h3 j)
  refine ⟨cvec a b, cvec c d, ⟨⟨fun j => (ha j).1, fun j => (ha j).2⟩, ⟨fun j => (hb j).1,
    fun j => (hb j).2⟩⟩, ⟨⟨fun j => (hc j).1, fun j => (hc j).2⟩, ⟨fun j => (hd j).1,
    fun j => (hd j).2⟩⟩, ?_⟩
  rw [sum_im]
  exact Finset.sum_congr rfl fun j _ => by simp only [cvec]; rw [had j, hbc j]

/-- `imHigh` is the imaginary part of a sum of the boxes. -/
theorem exists_imHigh {n : ℕ} {wrl wrh wil wih frl frh fil fih : Fin n → ℝ} (h1 : wrl ≤ wrh)
    (h2 : wil ≤ wih) (h3 : frl ≤ frh) (h4 : fil ≤ fih) :
    ∃ w f, InBox w wrl wrh wil wih ∧ InBox f frl frh fil fih ∧
      (∑ j, w j * f j).im = imHigh wrl wrh wil wih frl frh fil fih := by
  choose a d ha hd had using fun j => exists_prodHigh (h1 j) (h4 j)
  choose b c hb hc hbc using fun j => exists_prodHigh (h2 j) (h3 j)
  refine ⟨cvec a b, cvec c d, ⟨⟨fun j => (ha j).1, fun j => (ha j).2⟩, ⟨fun j => (hb j).1,
    fun j => (hb j).2⟩⟩, ⟨⟨fun j => (hc j).1, fun j => (hc j).2⟩, ⟨fun j => (hd j).1,
    fun j => (hd j).2⟩⟩, ?_⟩
  rw [sum_im]
  exact Finset.sum_congr rfl fun j _ => by simp only [cvec]; rw [had j, hbc j]

/-- **The composition with a norm bound.**  A remainder bound on the complex norm,
`‖I - S‖ ≤ R`, gives the componentwise bounds `|Re (I - S)| ≤ R` and `|Im (I - S)| ≤ R`. -/
theorem complex_composition {I S : ℂ} {R : ℝ} (h : ‖I - S‖ ≤ R) :
    |I.re - S.re| ≤ R ∧ |I.im - S.im| ≤ R := by
  refine ⟨?_, ?_⟩
  · rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans h
  · rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans h

end Library.Numerics.LinearAlgebra.Interval.Contraction
