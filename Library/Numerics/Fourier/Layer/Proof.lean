module

public import Library.Numerics.Fourier.Layer.Spec
public import Library.Numerics.Fourier.Spectral.Proof
public import Library.Numerics.Interval.Jets.LayerProof
public import Library.Numerics.Interval.Jets.AffineProof
public import Library.Numerics.Interval.Jets.TanhProof

@[expose] public section

/-!
The layer's theorems.  `validLayer_iff` reads the input check as `ValidLayer`.  The input jets
discharge the premises of the coefficient family: the cells cover `[0, L]` (`cells_cover`), so a
function that meets the input certificate is continuous on `[0, L]` and integrable there
(`input_integrable`), and it lies in the cells' value intervals (`input_cellBounds`), so the
coefficient family's `fourierCoeffs_sound` places its coefficients in the computed intervals
(`input_coeffIn`) in the layout of the spectral sum's `CoeffIn`.  On each cell, `localJet_sound`
reads the jet family's `jetAffine` with the 1×1 matrix `[w]` as the jet of `w z + b`, the spectral
sum's `spectralJet_spec` gives the jet of `Re S(z)`, and the jet family's `jetAdd_sound` and
`jetTanh_sound` give the jet of the layer (`cellJet_sound`).  `fourierLayer_spec` states
`FourierLayerSpec` for the Lean function.
-/

namespace Library.Numerics.Fourier.Layer

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64 ofNat_toNat vec)
open Library.Numerics.LinearAlgebra.Interval.Affine (mat)
open Library.Numerics.Integration (node CellBounds ValidMesh ValidNodes)
open Library.Numerics.Integration.Fourier (coeff coeff_neg ValidInput fourierCoeffs
  fourierCoeffs_sound validInput_iff)
open MeasureTheory

/-! ### The input check -/

theorem mults_iff {rre rim : Array Float} (h : rre.size < 2 ^ 64) :
    (LeanExe.loop rre.size.toUInt64 true fun j ok =>
      ok && (finite rre[j.toNat]! && finite rim[j.toNat]!)) = true ↔
      ∀ j < rre.size, Finite rre[j]!.toBits ∧ Finite rim[j]!.toBits := by
  rw [LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h]
  refine forall₂_congr fun k hk => ?_
  rw [ofNat_toNat (hk.trans h), Bool.and_eq_true, finite_iff, finite_iff]

theorem validLayer_iff {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L w b : Float}
    {rre rim : Array Float} (h0 : xs.size < 2 ^ 64) (h1 : vlo.size < 2 ^ 64)
    (h2 : vhi.size < 2 ^ 64) (h3 : d1lo.size < 2 ^ 64) (h4 : d1hi.size < 2 ^ 64)
    (h5 : d2lo.size < 2 ^ 64) (h6 : d2hi.size < 2 ^ 64) (h7 : rre.size < 2 ^ 64)
    (h8 : rim.size < 2 ^ 64) :
    validLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim = true ↔
      ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim := by
  unfold validLayer ValidLayer
  simp only [Bool.and_eq_true, validInput_iff h0 h1 h2, validJetVec_iff h1 h2 h3 h4 h5 h6,
    toNat_toUInt64 h1, finite_iff, odd_iff h7, size_beq h8 h7, mults_iff h7, and_assoc]

/-! ### Statuses -/

theorem fourierLayer_eq (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) :
    fourierLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim =
      if validLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim then
        if (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).status = 0 then
          collectJets (LeanExe.build vlo.size.toUInt64 fun i =>
            cellJet Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
              vlo vhi d1lo d1hi d2lo d2hi L w b rre rim
              (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).relo
              (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).rehi
              (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).imlo
              (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).imhi i) vlo.size.toUInt64
        else ⟨1, #[], #[], #[], #[], #[], #[]⟩
      else ⟨3, #[], #[], #[], #[], #[], #[]⟩ := by
  unfold fourierLayer fourierLayerWith
  simp only [beq_iff_eq]
  rfl

/-! ### The cells and the input certificate -/

/-- The cells of a mesh cover the interval from its first to its last point. -/
theorem cells_cover (xs : Array Float) (n : ℕ) (hn : 0 < n)
    (hmono : ∀ i, i < n → node xs i ≤ node xs (i + 1)) :
    ∀ x ∈ Set.Icc (node xs 0) (node xs n), ∃ i < n, x ∈ Set.Icc (node xs i) (node xs (i + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by omega, hx⟩
    · by_cases hxm : x ≤ node xs m
      · obtain ⟨i, hi, hxi⟩ := ih hm (fun i hi => hmono i (by omega)) x ⟨hx.1, hxm⟩
        exact ⟨i, by omega, hxi⟩
      · exact ⟨m, by omega, le_of_lt (not_le.mp hxm), hx.2⟩

/-- Valid input gives a mesh of `[0, L]` with at least one cell. -/
theorem mesh_of_valid {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L w b : Float}
    {rre rim : Array Float} (hv : ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim) :
    xs.size = vlo.size + 1 ∧ 0 < vlo.size ∧ node xs 0 = 0 ∧ node xs vlo.size = value L.toBits ∧
      0 < value L.toBits ∧ (∀ i, i < vlo.size → node xs i ≤ node xs (i + 1)) := by
  obtain ⟨⟨hL, hsz, -, ⟨-, -, -, -, h0, hn, hmono⟩, -⟩, -⟩ := hv
  rw [zero_lit_value.2] at h0
  rw [hsz, Nat.add_sub_cancel] at hn
  refine ⟨hsz, ?_, h0, hn, hL, fun i hi => hmono i (by omega)⟩
  rcases Nat.eq_zero_or_pos vlo.size with h | h
  · rw [h] at hn; linarith
  · exact h

/-- A function that meets the input certificate is continuous at every point of `[0, L]`. -/
theorem input_continuousOn {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L w b : Float}
    {rre rim : Array Float} (hv : ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim)
    {z : ℝ → ℝ} (hz : InputJets xs vlo vhi d1lo d1hi d2lo d2hi z) :
    ContinuousOn z (Set.Icc 0 (value L.toBits)) := by
  obtain ⟨-, hn, h0, hN, -, hmono⟩ := mesh_of_valid hv
  intro x hx
  rw [← h0, ← hN] at hx
  obtain ⟨i, hi, hxi⟩ := cells_cover xs vlo.size hn hmono x hx
  obtain ⟨f₁, f₂, hf⟩ := hz i hi
  exact (hf x hxi).1.self_of_nhds.continuousAt.continuousWithinAt

theorem input_integrable {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L w b : Float}
    {rre rim : Array Float} (hv : ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim)
    {z : ℝ → ℝ} (hz : InputJets xs vlo vhi d1lo d1hi d2lo d2hi z) :
    IntervalIntegrable z volume 0 (value L.toBits) := by
  obtain ⟨-, -, -, -, hL, -⟩ := mesh_of_valid hv
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hL.le]
  exact input_continuousOn hv hz

theorem input_cellBounds {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {z : ℝ → ℝ}
    (hz : InputJets xs vlo vhi d1lo d1hi d2lo d2hi z) : CellBounds z xs vlo vhi := by
  intro i hi _ x hx
  obtain ⟨f₁, f₂, hf⟩ := hz i hi
  obtain ⟨-, -, c, -, -⟩ := hf x hx
  exact ⟨c.2.2.2.1, c.2.2.2.2⟩

/-- The coefficients of a function that meets the input certificate lie in the coefficient family's
intervals, in the layout of the spectral sum's `CoeffIn`. -/
theorem input_coeffIn {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L w b : Float}
    {rre rim : Array Float} (hv : ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim)
    (h0 : xs.size < 2 ^ 64) (h1 : vlo.size < 2 ^ 64) (h2 : vhi.size < 2 ^ 64)
    (h7 : rre.size < 2 ^ 64)
    (hc : (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).status = 0)
    {z : ℝ → ℝ} (hz : InputJets xs vlo vhi d1lo d1hi d2lo d2hi z) :
    let c := fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)
    c.relo.size = rre.size ∧ c.rehi.size = rre.size ∧ c.imlo.size = rre.size ∧
      c.imhi.size = rre.size ∧
      CoeffIn c.relo c.rehi c.imlo c.imhi (rre.size / 2) (coeff z (value L.toBits)) := by
  intro c
  have hK : (rre.size.toUInt64 / 2).toNat = rre.size / 2 := by
    rw [UInt64.toNat_div, toNat_toUInt64 h7]; rfl
  have hodd := hv.2.2.2.2.1
  obtain ⟨-, -, s1, s2, s3, s4, -, hin⟩ := fourierCoeffs_sound h0 h1 h2 hc
  rw [hK, show 2 * (rre.size / 2) + 1 = rre.size by omega] at s1 s2 s3 s4
  refine ⟨s1, s2, s3, s4, fun k hk => ?_⟩
  rw [Finset.mem_Icc] at hk
  have hj : (k + (rre.size / 2 : ℕ)).toNat < 2 * (rre.size.toUInt64 / 2).toNat + 1 := by
    rw [hK]; omega
  obtain ⟨cr, ci⟩ := hin z (input_integrable hv hz) (input_cellBounds hz) _ hj
  have hk' : (((k + (rre.size / 2 : ℕ)).toNat : ℕ) : ℤ) - ((rre.size.toUInt64 / 2).toNat : ℕ) = k := by
    rw [hK]; omega
  rw [hk'] at cr ci
  exact ⟨cr.2.2.2.1, cr.2.2.2.2, ci.2.2.2.1, ci.2.2.2.2⟩

/-! ### The local map -/

/-- A jet with the statuses of its intervals set to 0 encloses what the jet encloses. -/
theorem jetOn_eta {Z : Jet2} {a c : ℝ} {f : ℝ → ℝ} (hf : JetOn Z a c f) :
    JetOn ⟨⟨0, Z.val.lo, Z.val.hi⟩, ⟨0, Z.d1.lo, Z.d1.hi⟩, ⟨0, Z.d2.lo, Z.d2.hi⟩⟩ a c f := by
  obtain ⟨f₁, f₂, hf⟩ := hf
  refine ⟨f₁, f₂, fun x hx => ?_⟩
  obtain ⟨d, d2, c0, c1, c2⟩ := hf x hx
  exact ⟨d, d2, ⟨rfl, c0.2.1, c0.2.2.1, c0.2.2.2.1, c0.2.2.2.2⟩,
    ⟨rfl, c1.2.1, c1.2.2.1, c1.2.2.2.1, c1.2.2.2.2⟩, ⟨rfl, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2⟩⟩

/-- `localJet w b Z`, when accepted, encloses `w f + b` wherever `Z` encloses `f`. -/
theorem localJet_sound (w b : Float) (Z : Jet2) (hacc : Accepted (localJet w b Z)) {a c : ℝ}
    {f : ℝ → ℝ} (hf : JetOn Z a c f) :
    JetOn (localJet w b Z) a c fun t => value w.toBits * f t + value b.toBits := by
  have hb1 : ∀ v : Float, (LeanExe.build (1 : UInt64) fun _ => v).size = 1 := fun v => by
    rw [LeanExe.Dialect.build_size]; rfl
  have hg1 : ∀ v : Float, (LeanExe.build (1 : UInt64) fun _ => v)[0]! = v := fun v =>
    LeanExe.Dialect.build_get (by rw [show (1 : UInt64).toNat = 1 from rfl]; omega)
  set A := jetAffine (LeanExe.build 1 fun _ => w) (LeanExe.build 1 fun _ => b)
    (LeanExe.build 1 fun _ => Z.val.lo) (LeanExe.build 1 fun _ => Z.val.hi)
    (LeanExe.build 1 fun _ => Z.d1.lo) (LeanExe.build 1 fun _ => Z.d1.hi)
    (LeanExe.build 1 fun _ => Z.d2.lo) (LeanExe.build 1 fun _ => Z.d2.hi) 1 1 with hA
  have hloc : localJet w b Z =
      if A.status == 0 then jetAt A.vlo A.vhi A.d1lo A.d1hi A.d2lo A.d2hi 0 else rejectedJet := rfl
  by_cases hs : A.status = 0
  swap
  · rw [hloc, ite_eq_right (by simpa using hs)] at hacc
    exact absurd hacc.1 (by decide)
  rw [hloc, ite_eq_left (by simpa using hs)]
  have spec := jetAffine_sound (m := 1) (n := 1) (W := LeanExe.build 1 fun _ => w)
    (b := LeanExe.build 1 fun _ => b) (vlo := LeanExe.build 1 fun _ => Z.val.lo)
    (vhi := LeanExe.build 1 fun _ => Z.val.hi) (d1lo := LeanExe.build 1 fun _ => Z.d1.lo)
    (d1hi := LeanExe.build 1 fun _ => Z.d1.hi) (d2lo := LeanExe.build 1 fun _ => Z.d2.lo)
    (d2hi := LeanExe.build 1 fun _ => Z.d2.hi) (by rw [hb1]; norm_num) (by rw [hb1]; norm_num)
    (by rw [hb1]; norm_num) (by rw [hb1]; norm_num) (by rw [hb1]; norm_num)
    (by rw [hb1]; norm_num) (by rw [hb1]; norm_num) (by rw [hb1]; norm_num)
  rw [← hA, show (1 : UInt64).toNat = 1 from rfl] at spec
  obtain ⟨-, -, h0, -⟩ := spec
  obtain ⟨-, hfin, hbox, -⟩ := h0 hs
  have hin : JetBox 1 (LeanExe.build 1 fun _ => Z.val.lo) (LeanExe.build 1 fun _ => Z.val.hi)
      (LeanExe.build 1 fun _ => Z.d1.lo) (LeanExe.build 1 fun _ => Z.d1.hi)
      (LeanExe.build 1 fun _ => Z.d2.lo) (LeanExe.build 1 fun _ => Z.d2.hi) a c
      (fun t _ => f t) := by
    refine jetBox_of_coords (z := fun _ => f) fun i => ?_
    have hi : i.val = 0 := by omega
    unfold coordJet
    rw [hi, hg1, hg1, hg1, hg1, hg1, hg1]
    exact jetOn_eta hf
  have hout := jetOn_coord (hbox a c _ hin) ⟨0, by norm_num⟩ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hfin ⊢
    exact ⟨(hfin.1.2 0 (by norm_num)), (hfin.2.1.2 0 (by norm_num)), (hfin.2.2.1.2 0 (by norm_num)),
      (hfin.2.2.2.1.2 0 (by norm_num)), (hfin.2.2.2.2.1.2 0 (by norm_num)),
      (hfin.2.2.2.2.2.2 0 (by norm_num))⟩)
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, jetAt_eq (by norm_num)]
  convert hout using 1
  funext t
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, mat, vec, hg1]
  rfl

/-! ### One cell -/

/-- The output jet of cell `i` in the form of the specification's `Intermediates`. -/
theorem cellJet_eq (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim relo rehi imlo imhi : Array Float) (i : ℕ) (hi : i + 1 < 2 ^ 64) :
    cellJet Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs vlo vhi
        d1lo d1hi d2lo d2hi L w b rre rim relo rehi imlo imhi (UInt64.ofNat i) =
      jetTanh (jetAdd (localJet w b (cellAt vlo vhi d1lo d1hi d2lo d2hi i))
        (spectralJet L xs[i]! xs[i + 1]! rre rim relo rehi imlo imhi).re) := by
  have e1 : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
  have e2 : (UInt64.ofNat i + 1).toNat = i + 1 := by
    rw [UInt64.toNat_add, e1]; simp only [UInt64.reduceToNat]; omega
  unfold cellJet
  rw [e1, e2, jetAt_eq (by omega)]
  rfl

/-- On cell `i`, an accepted output jet comes from accepted intermediate jets and encloses the
layer for every function that meets the input certificate. -/
theorem cellJet_sound {xs vlo vhi d1lo d1hi d2lo d2hi : Array Float} {L w b : Float}
    {rre rim : Array Float} (hv : ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim)
    (h0 : xs.size < 2 ^ 64) (h1 : vlo.size < 2 ^ 64) (h2 : vhi.size < 2 ^ 64)
    (h7 : rre.size ≤ 2 ^ 53)
    (hc : (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).status = 0)
    (i : ℕ) (hi : i < vlo.size)
    (hacc : Accepted (jetTanh (jetAdd (localJet w b (cellAt vlo vhi d1lo d1hi d2lo d2hi i))
      (spectralJet L xs[i]! xs[i + 1]! rre rim
        (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).relo
        (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).rehi
        (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).imlo
        (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).imhi).re))) :
    let c := fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)
    let Z := cellAt vlo vhi d1lo d1hi d2lo d2hi i
    let S := spectralJet L xs[i]! xs[i + 1]! rre rim c.relo c.rehi c.imlo c.imhi
    Accepted (localJet w b Z) ∧ Accepted S.re ∧ Accepted (jetAdd (localJet w b Z) S.re) ∧
      JetValid (jetAdd (localJet w b Z) S.re) ∧
      ∀ z, InputJets xs vlo vhi d1lo d1hi d2lo d2hi z →
        JetOn (jetTanh (jetAdd (localJet w b Z) S.re)) (node xs i) (node xs (i + 1))
          (layer (value L.toBits) (value w.toBits) (value b.toBits) (rre.size / 2)
            (mult rre rim (rre.size / 2)) z) := by
  intro c Z S
  obtain ⟨-, -, hT, -⟩ := jetTanh_sound (jetAdd (localJet w b Z) S.re)
  obtain ⟨hVU, hTon, -⟩ := hT hacc
  have hU : Accepted (jetAdd (localJet w b Z) S.re) := ⟨hVU.1.1, hVU.2.1.1, hVU.2.2.1⟩
  obtain ⟨-, -, hAdd, -⟩ := jetAdd_sound (localJet w b Z) S.re
  obtain ⟨hVA, hVB, hon, -⟩ := hAdd hU
  have hA : Accepted (localJet w b Z) := ⟨hVA.1.1, hVA.2.1.1, hVA.2.2.1⟩
  have hB : Accepted S.re := ⟨hVB.1.1, hVB.2.1.1, hVB.2.2.1⟩
  refine ⟨hA, hB, hU, hVU, fun z hz => ?_⟩
  obtain ⟨s1, s2, s3, s4, hin⟩ := input_coeffIn hv h0 h1 h2 (by omega) hc hz
  have hspec := (spectralJet_spec L xs[i]! xs[i + 1]! rre rim c.relo c.rehi c.imlo c.imhi h7
    (by rw [hv.2.2.2.2.2.1]; omega) (by rw [s1]; omega) (by rw [s2]; omega) (by rw [s3]; omega)
    (by rw [s4]; omega)).2.2.2 _ hin
  have hS := hspec.2.1 hB
  have hL := localJet_sound w b Z hA (hz i hi)
  have := hTon _ _ _ (hon _ _ _ _ hL hS)
  exact this

/-! ### Valid output -/

/-- A valid jet encloses, on the point cell `[a, a]`, the quadratic whose value and first two
derivatives at `a` are the lower ends of the jet's intervals. -/
theorem jetOn_point {Z : Jet2} (hZ : JetValid Z) (a : ℝ) :
    JetOn Z a a fun t => value Z.val.lo.toBits + value Z.d1.lo.toBits * (t - a) +
      value Z.d2.lo.toBits / 2 * (t - a) ^ 2 := by
  obtain ⟨⟨s0, f0l, f0h, o0⟩, ⟨s1, f1l, f1h, o1⟩, ⟨s2, f2l, f2h, o2⟩⟩ := hZ
  refine ⟨fun t => value Z.d1.lo.toBits + value Z.d2.lo.toBits * (t - a),
    fun _ => value Z.d2.lo.toBits, fun x hx => ?_⟩
  obtain rfl : x = a := le_antisymm hx.2 hx.1
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => t - x) 1 t := fun t => (hasDerivAt_id t).sub_const x
  refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_, ?_, ?_, ?_⟩
  · convert (((h1 t).const_mul (value Z.d1.lo.toBits)).const_add (value Z.val.lo.toBits)).add
      (((h1 t).pow 2).const_mul (value Z.d2.lo.toBits / 2)) using 1
    push_cast
    ring
  · convert ((h1 x).const_mul (value Z.d2.lo.toBits)).const_add (value Z.d1.lo.toBits) using 1
    ring
  · simp only [sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact ⟨s0, f0l, f0h, le_rfl, o0⟩
  · simp only [sub_self, mul_zero, add_zero]
    exact ⟨s1, f1l, f1h, le_rfl, o1⟩
  · exact ⟨s2, f2l, f2h, le_rfl, o2⟩

/-- A jet that encloses some function on a nonempty cell is valid. -/
theorem jetValid_of_jetOn {R : Jet2} {a c : ℝ} {f : ℝ → ℝ} (hac : a ≤ c) (h : JetOn R a c f) :
    JetValid R := by
  obtain ⟨f₁, f₂, hf⟩ := h
  obtain ⟨-, -, c0, c1, c2⟩ := hf a ⟨le_rfl, hac⟩
  exact ⟨⟨c0.1, c0.2.1, c0.2.2.1, c0.2.2.2.1.trans c0.2.2.2.2⟩,
    ⟨c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1.trans c1.2.2.2.2⟩,
    ⟨c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1.trans c2.2.2.2.2⟩⟩

/-- An accepted tanh of a valid jet is valid. -/
theorem jetTanh_valid {Z : Jet2} (hZ : JetValid Z) (h : Accepted (jetTanh Z)) :
    JetValid (jetTanh Z) := by
  obtain ⟨-, -, hT, -⟩ := jetTanh_sound Z
  exact jetValid_of_jetOn le_rfl ((hT h).2.1 0 0 _ (jetOn_point hZ 0))

/-! ### The real sum -/

/-- For an integrable real `z` and multipliers with `R_(-k) = conj R_k` on the modes `|k| ≤ K`, the
spectral sum of `z`'s coefficients and its derivatives are real, so the layer's real part of `S(z)`
is `S(z)`. -/
theorem spectralSum_real {L : ℝ} {K : ℕ} {R : ℤ → ℂ} {z : ℝ → ℝ}
    (hR : ∀ k ∈ Finset.Icc (-(K : ℤ)) K, R (-k) = (starRingEnd ℂ) (R k))
    (hz : IntervalIntegrable z volume 0 L) (m : ℕ) (x : ℝ) :
    spectralSum L K R (coeff z L) m x = ((spectralSum L K R (coeff z L) m x).re : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    exact spectralSum_im_eq_zero L K R _ hR (fun k _ => coeff_neg hz k) m x

/-! ### The result -/

/-- An accepted jet equals the jet of the six arrays that hold its ends. -/
theorem cellAt_of_accepted {R : Jet2} (h : Accepted R) {vlo vhi d1lo d1hi d2lo d2hi : Array Float}
    {i : ℕ} (e : vlo[i]! = R.val.lo ∧ vhi[i]! = R.val.hi ∧ d1lo[i]! = R.d1.lo ∧ d1hi[i]! = R.d1.hi ∧
      d2lo[i]! = R.d2.lo ∧ d2hi[i]! = R.d2.hi) :
    cellAt vlo vhi d1lo d1hi d2lo d2hi i = R := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  obtain ⟨⟨sv, vl, vh⟩, ⟨s1, al, ah⟩, ⟨s2, bl, bh⟩⟩ := R
  simp only [Accepted] at h
  obtain ⟨hv, h1, h2⟩ := h
  simp only at hv h1 h2 e1 e2 e3 e4 e5 e6
  unfold cellAt
  rw [e1, e2, e3, e4, e5, e6, hv, h1, h2]

/-- **The relation of `fourierLayer`** for arrays of fewer than `2^29` elements. -/
theorem fourierLayer_spec (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) (h0 : xs.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29)
    (h2 : vhi.size < 2 ^ 29) (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29)
    (h5 : d2lo.size < 2 ^ 29) (h6 : d2hi.size < 2 ^ 29) (h7 : rre.size < 2 ^ 29)
    (h8 : rim.size < 2 ^ 29) :
    FourierLayerSpec xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim
      (fourierLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim) := by
  have hiff := validLayer_iff (xs := xs) (vlo := vlo) (vhi := vhi) (d1lo := d1lo) (d1hi := d1hi)
    (d2lo := d2lo) (d2hi := d2hi) (L := L) (w := w) (b := b) (rre := rre) (rim := rim)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [fourierLayer_eq]
  by_cases hv : ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim
  swap
  · rw [ite_eq_right fun h => hv (hiff.mp h)]
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hv, fun _ => rfl⟩, fun h => absurd h.1 hv,
      fun h => absurd h (by decide)⟩
  rw [ite_eq_left (hiff.mpr hv)]
  by_cases hc : (fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)).status = 0
  swap
  · rw [ite_eq_right hc]
    exact ⟨Or.inr (Or.inl rfl), ⟨fun h => absurd h (by decide), fun h => absurd hv h⟩,
      fun h => absurd h.2.1 hc, fun h => absurd h (by decide)⟩
  rw [ite_eq_left hc]
  set c := fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2) with hcdef
  set R := LeanExe.build vlo.size.toUInt64 fun i =>
    cellJet Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs vlo vhi
      d1lo d1hi d2lo d2hi L w b rre rim c.relo c.rehi c.imlo c.imhi i with hRdef
  have hn : vlo.size.toUInt64.toNat = vlo.size := toNat_toUInt64 (by omega)
  have hR : ∀ i < vlo.size, R[i]! = jetTanh (jetAdd (localJet w b
      (cellAt vlo vhi d1lo d1hi d2lo d2hi i))
      (spectralJet L xs[i]! xs[i + 1]! rre rim c.relo c.rehi c.imlo c.imhi).re) := by
    intro i hi
    rw [hRdef, LeanExe.Dialect.build_get (by rw [hn]; exact hi), cellJet_eq _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ i (by omega)]
  obtain ⟨hacc, h01, hdata⟩ := collectJets_spec R vlo.size.toUInt64
  rw [hn] at hacc hdata
  refine ⟨by rcases h01 with h | h <;> simp [h], ⟨fun h3 => ?_, fun h => absurd hv h⟩,
    fun hI => hacc.mpr fun i hi => ?_, fun hs => ?_⟩
  · rcases h01 with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
  · rw [hR i hi]
    exact (hI.2.2 i hi).2.2.2
  have hall := hacc.mp hs
  obtain ⟨hsizes, hget⟩ := hdata hs
  have hcell := fun i (hi : i < vlo.size) => cellJet_sound hv (by omega) (by omega) (by omega)
    (by omega) hc i hi (by rw [← hR i hi]; exact hall i hi)
  have hout : ∀ i < vlo.size, cellAt (collectJets R vlo.size.toUInt64).vlo
      (collectJets R vlo.size.toUInt64).vhi (collectJets R vlo.size.toUInt64).d1lo
      (collectJets R vlo.size.toUInt64).d1hi (collectJets R vlo.size.toUInt64).d2lo
      (collectJets R vlo.size.toUInt64).d2hi i = R[i]! := fun i hi =>
    cellAt_of_accepted (hall i hi) (hget i hi)
  refine ⟨hv, ⟨hc, fun i hi => ?_⟩, ⟨?_, fun k hk => ?_⟩, fun i hi => ?_,
    fun z hz => ⟨fun i hi => ?_, ?_⟩⟩
  · obtain ⟨a1, a2, a3, -, -⟩ := hcell i hi
    exact ⟨a1, a2, a3, by rw [← hR i hi]; exact hall i hi⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsizes ⊢
    have hf : ∀ k < vlo.size, ∀ I ∈ [R[k]!.val, R[k]!.d1, R[k]!.d2],
        Finite I.lo.toBits ∧ Finite I.hi.toBits := fun k hk => by
      rw [hR k hk]
      exact jetTanh_finite (hcell k hk).2.2.2.1 (by rw [← hR k hk]; exact hall k hk)
    have g := fun k hk => hget k hk
    refine ⟨⟨hsizes.1, fun k hk => ?_⟩, ⟨hsizes.2.1, fun k hk => ?_⟩, ⟨hsizes.2.2.1, fun k hk => ?_⟩,
      ⟨hsizes.2.2.2.1, fun k hk => ?_⟩, ⟨hsizes.2.2.2.2.1, fun k hk => ?_⟩,
      ⟨hsizes.2.2.2.2.2, fun k hk => ?_⟩⟩
    · rw [(g k hk).1]; exact (hf k hk _ (by simp)).1
    · rw [(g k hk).2.1]; exact (hf k hk _ (by simp)).2
    · rw [(g k hk).2.2.1]; exact (hf k hk R[k]!.d1 (by simp)).1
    · rw [(g k hk).2.2.2.1]; exact (hf k hk R[k]!.d1 (by simp)).2
    · rw [(g k hk).2.2.2.2.1]; exact (hf k hk R[k]!.d2 (by simp)).1
    · rw [(g k hk).2.2.2.2.2]; exact (hf k hk R[k]!.d2 (by simp)).2
  · obtain ⟨-, -, hT, -⟩ := jetTanh_sound (jetAdd (localJet w b
      (cellAt vlo vhi d1lo d1hi d2lo d2hi k))
      (spectralJet L xs[k]! xs[k + 1]! rre rim c.relo c.rehi c.imlo c.imhi).re)
    obtain ⟨-, -, hlo, hhi⟩ := hT (by rw [← hR k hk]; exact hall k hk)
    rw [(hget k hk).1, (hget k hk).2.1, hR k hk]
    exact ⟨hlo, hhi⟩
  · rw [hout i hi, hR i hi]
    exact jetTanh_valid (hcell i hi).2.2.2.1 (by rw [← hR i hi]; exact hall i hi)
  · rw [hout i hi, hR i hi]
    exact (hcell i hi).2.2.2.2 z hz
  · intro x hx
    obtain ⟨-, hpos, hx0, hxN, -, hmono⟩ := mesh_of_valid hv
    rw [← hx0, ← hxN] at hx
    obtain ⟨i, hi, hxi⟩ := cells_cover xs vlo.size hpos hmono x hx
    have hj : JetOn (cellAt (collectJets R vlo.size.toUInt64).vlo
        (collectJets R vlo.size.toUInt64).vhi (collectJets R vlo.size.toUInt64).d1lo
        (collectJets R vlo.size.toUInt64).d1hi (collectJets R vlo.size.toUInt64).d2lo
        (collectJets R vlo.size.toUInt64).d2hi i) (node xs i) (node xs (i + 1))
        (layer (value L.toBits) (value w.toBits) (value b.toBits) (rre.size / 2)
          (mult rre rim (rre.size / 2)) z) := by
      rw [hout i hi, hR i hi]
      exact (hcell i hi).2.2.2.2 z hz
    refine ⟨i, hi, hxi, ?_, hj.deriv_mem hxi, hj.deriv2_mem hxi⟩
    obtain ⟨f₁, f₂, hf⟩ := hj
    exact (hf x hxi).2.2.1

/-- **Soundness.**  For arrays of fewer than `2^29` elements, an accepted result of `fourierLayer`
comes from valid input with every intermediate result accepted, holds one valid jet per cell, with
finite ends in order and values in `[-1, 1]`, and for every `z` that meets the input certificate
encloses the layer `y = tanh(w z + b + Re S(z))` on every cell, so that at every real point of
`[0, L]` some cell's intervals contain `y(x)`, `y'(x)`, and `y''(x)`. -/
theorem fourierLayer_sound (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) (h0 : xs.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29)
    (h2 : vhi.size < 2 ^ 29) (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29)
    (h5 : d2lo.size < 2 ^ 29) (h6 : d2hi.size < 2 ^ 29) (h7 : rre.size < 2 ^ 29)
    (h8 : rim.size < 2 ^ 29)
    (hs : (fourierLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim).status = 0) :
    let r := fourierLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim
    ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim ∧
    Intermediates xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim ∧ TanhOut r vlo.size ∧
    (∀ i < vlo.size, JetValid (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i)) ∧
    ∀ z, InputJets xs vlo vhi d1lo d1hi d2lo d2hi z →
      let y := layer (value L.toBits) (value w.toBits) (value b.toBits) (rre.size / 2)
        (mult rre rim (rre.size / 2)) z
      (∀ i < vlo.size, JetOn (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i) (node xs i)
        (node xs (i + 1)) y) ∧
      ∀ x ∈ Set.Icc 0 (value L.toBits), ∃ i < vlo.size, x ∈ Set.Icc (node xs i) (node xs (i + 1)) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).val (y x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d1 (deriv y x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d2 (deriv (deriv y) x) :=
  (fourierLayer_spec xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim h0 h1 h2 h3 h4 h5 h6 h7
    h8).2.2.2 hs

end Library.Numerics.Fourier.Layer
