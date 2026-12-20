module

public import Library.Numerics.Fourier.Layer.Proof

@[expose] public section

/-!
The input representation.  `trigSeries L K ζ` is the trigonometric series
`z(x) = Re Σ_{|k| ≤ K} ζ_k e^(2πikx/L)`, and a family of inputs is the set of such series with
coefficients in boxes `[crl, crh] + i [cil, cih]`.  `trigJets` checks the mesh, the period, and the
boxes (`ValidTrig`) and computes jets of every member of the family on the cells of the mesh with
the spectral sum and the multipliers 1, so `trigJets_spec` discharges the layer's input certificate
`InputJets` for every member, and `trigLayer_sound` composes it with `fourierLayer_sound`: an
accepted pair of calls encloses the layer on every cell for every input of the family, a bound
uniform over the family whose coefficient and cell enclosures quantify over the same family.  Under
`ζ_(-k) = conj ζ_k` the series is real and equals the sum itself (`spectralSum_im_eq_zero`).
-/

namespace Library.Numerics.Fourier.Layer

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64 ofNat_toNat)
open Library.Numerics.Integration (node)

/-- The trigonometric series `Re Σ_{|k| ≤ K} ζ_k e^(2πikx/L)`. -/
noncomputable def trigSeries (L : ℝ) (K : ℕ) (ζ : ℤ → ℂ) (x : ℝ) : ℝ :=
  (spectralSum L K (fun _ => 1) ζ 0 x).re

/-- Valid input of `trigJets`: a mesh of at least two finite nondecreasing points, a finite
period `L > 0`, and four coefficient arrays of one odd length with finite ends in order. -/
def ValidTrig (xs : Array Float) (L : Float) (crl crh cil cih : Array Float) : Prop :=
  2 ≤ xs.size ∧ Finite L.toBits ∧ 0 < value L.toBits ∧ (∀ i < xs.size, Finite xs[i]!.toBits) ∧
    (∀ i, i + 1 < xs.size → value xs[i]!.toBits ≤ value xs[i + 1]!.toBits) ∧
    crl.size % 2 = 1 ∧ crh.size = crl.size ∧ cil.size = crl.size ∧ cih.size = crl.size ∧
    ∀ j < crl.size, Finite crl[j]!.toBits ∧ Finite crh[j]!.toBits ∧
      value crl[j]!.toBits ≤ value crh[j]!.toBits ∧ Finite cil[j]!.toBits ∧
      Finite cih[j]!.toBits ∧ value cil[j]!.toBits ≤ value cih[j]!.toBits

/-- On every cell of the mesh, the spectral sum's real jet of the sum with the multipliers 1 and the
coefficient boxes is accepted. -/
def TrigCells (xs : Array Float) (L : Float) (crl crh cil cih : Array Float) : Prop :=
  ∀ i < xs.size - 1, Accepted (spectralJet L xs[i]! xs[i + 1]!
    (LeanExe.build crl.size.toUInt64 fun _ => 1.0) (LeanExe.build crl.size.toUInt64 fun _ => 0.0)
    crl crh cil cih).re

/-- The relation of `trigJets`: the status is 0, 1, or 3, and 3 exactly for invalid input; the
result is accepted exactly when the input is valid and every cell's jet is accepted; an accepted
result holds one jet per cell of the mesh, and for every `ζ` in the boxes each cell's jet encloses
the series `trigSeries L K ζ` on the cell, `K = n / 2` for boxes of `n` entries. -/
def TrigJetsSpec (xs : Array Float) (L : Float) (crl crh cil cih : Array Float) (r : JetVec) :
    Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidTrig xs L crl crh cil cih) ∧
  (r.status = 0 ↔ ValidTrig xs L crl crh cil cih ∧ TrigCells xs L crl crh cil cih) ∧
  (r.status = 0 → ValidTrig xs L crl crh cil cih ∧
    (∀ a ∈ [r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi], a.size = xs.size - 1) ∧
    ∀ ζ : ℤ → ℂ, CoeffIn crl crh cil cih (crl.size / 2) ζ →
      InputJets xs r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
        (trigSeries (value L.toBits) (crl.size / 2) ζ))

/-- The spectral sum depends on the multipliers at the modes `|k| ≤ K` only. -/
theorem spectralSum_congr {L : ℝ} {K : ℕ} {R R' ζ : ℤ → ℂ}
    (h : ∀ k ∈ Finset.Icc (-(K : ℤ)) K, R k = R' k) (m : ℕ) (x : ℝ) :
    spectralSum L K R ζ m x = spectralSum L K R' ζ m x := by
  unfold spectralSum
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

theorem ones_mult (n : ℕ) (hn : n < 2 ^ 64) (k : ℤ) (hk : k ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) (n / 2))
    (hodd : n % 2 = 1) :
    mult (LeanExe.build n.toUInt64 fun _ => 1.0) (LeanExe.build n.toUInt64 fun _ => 0.0) (n / 2) k =
      1 := by
  rw [Finset.mem_Icc] at hk
  have hj : (k + (n / 2 : ℕ)).toNat < n.toUInt64.toNat := by rw [toNat_toUInt64 hn]; omega
  unfold mult
  rw [LeanExe.Dialect.build_get hj, LeanExe.Dialect.build_get hj, one_value.2, zero_lit_value.2]
  rfl

/-- `trigJets` in terms of the cells' real jets. -/
theorem trigJets_eq (xs : Array Float) (L : Float) (crl crh cil cih : Array Float) :
    trigJets xs L crl crh cil cih =
      if validTrig xs L (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
          (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih then
        collectJets (LeanExe.build (xs.size.toUInt64 - 1) fun i =>
          (spectralJet L xs[i.toNat]! xs[(i + 1).toNat]!
            (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
            (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih).re)
          (xs.size.toUInt64 - 1)
      else ⟨3, #[], #[], #[], #[], #[], #[]⟩ := rfl

/-- The cells of a mesh of at least two points are valid input of the spectral sum with the
multipliers 1 exactly when the mesh and the boxes are valid input of `trigJets`. -/
theorem cells_valid_iff {xs : Array Float} {L : Float} {crl crh cil cih : Array Float}
    (h1 : crl.size < 2 ^ 64) (h2x : 2 ≤ xs.size) :
    (∀ k < xs.size - 1, ValidSpectral L xs[k]! xs[k + 1]!
      (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
      (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih) ↔
      ValidTrig xs L crl crh cil cih := by
  have hb1 : (LeanExe.build crl.size.toUInt64 fun _ => (1.0 : Float)).size = crl.size := by
    rw [LeanExe.Dialect.build_size, toNat_toUInt64 h1]
  have hb0 : (LeanExe.build crl.size.toUInt64 fun _ => (0.0 : Float)).size = crl.size := by
    rw [LeanExe.Dialect.build_size, toNat_toUInt64 h1]
  have g1 : ∀ j < crl.size, (LeanExe.build crl.size.toUInt64 fun _ => (1.0 : Float))[j]! = 1.0 :=
    fun j hj => LeanExe.Dialect.build_get (by rw [toNat_toUInt64 h1]; exact hj)
  have g0 : ∀ j < crl.size, (LeanExe.build crl.size.toUInt64 fun _ => (0.0 : Float))[j]! = 0.0 :=
    fun j hj => LeanExe.Dialect.build_get (by rw [toNat_toUInt64 h1]; exact hj)
  unfold ValidSpectral ValidTrig
  rw [hb1, hb0]
  constructor
  · intro h
    obtain ⟨fL, pL, -, -, -, hodd, -, -, e4, e5, e6, hj⟩ := h 0 (by omega)
    refine ⟨h2x, fL, pL, fun i hi => ?_, fun i hi => (h i (by omega)).2.2.2.2.1, hodd, e4, e5, e6,
      fun j hj' => ?_⟩
    · by_cases hlt : i < xs.size - 1
      · exact (h i hlt).2.2.1
      · have := (h (xs.size - 2) (by omega)).2.2.2.1
        rwa [show xs.size - 2 + 1 = i by omega] at this
    · obtain ⟨-, -, a1, a2, a3, a4, a5, a6⟩ := hj j hj'
      exact ⟨a1, a2, a3, a4, a5, a6⟩
  · rintro ⟨-, fL, pL, hfin, hmono, hodd, e4, e5, e6, hbox⟩ k hk
    refine ⟨fL, pL, hfin k (by omega), hfin (k + 1) (by omega), hmono k (by omega), hodd, rfl, rfl,
      e4, e5, e6, fun j hj => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hbox j hj
    exact ⟨by rw [g1 j hj]; exact one_value.1, by rw [g0 j hj]; exact zero_lit_value.1, a1, a2, a3,
      a4, a5, a6⟩

/-- `validTrig` reads the input check as `ValidTrig`. -/
theorem validTrig_iff {xs : Array Float} {L : Float} {crl crh cil cih : Array Float}
    (h0 : xs.size < 2 ^ 63) (h1 : crl.size < 2 ^ 63) (h2 : crh.size < 2 ^ 64)
    (h3 : cil.size < 2 ^ 64) (h4 : cih.size < 2 ^ 64) :
    validTrig xs L (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
        (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih = true ↔
      ValidTrig xs L crl crh cil cih := by
  have hx : xs.size.toUInt64.toNat = xs.size := toNat_toUInt64 (by omega)
  have hle : (2 ≤ xs.size.toUInt64) ↔ 2 ≤ xs.size := by
    rw [UInt64.le_iff_toNat_le, hx]; rfl
  have hb : ∀ v : Float, (LeanExe.build crl.size.toUInt64 fun _ => v).size = crl.size := fun v => by
    rw [LeanExe.Dialect.build_size, toNat_toUInt64 (by omega)]
  unfold validTrig
  by_cases h2x : 2 ≤ xs.size
  swap
  · rw [ite_eq_right fun h => h2x (hle.mp h)]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 h2x⟩
  rw [ite_eq_left (hle.mpr h2x)]
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hx]; simp; omega), hx]; rfl
  rw [LeanExe.Dialect.loop_and_iff, hn, ← cells_valid_iff (by omega) h2x]
  refine forall₂_congr fun k hk => ?_
  have e1 : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
  have e2 : (UInt64.ofNat k + 1).toNat = k + 1 := by
    rw [UInt64.toNat_add, e1]; simp only [UInt64.reduceToNat]; omega
  rw [e1, e2, validSpectral_iff (by rw [hb]; omega) (by rw [hb]; omega) (by omega) h2 h3 h4]

/-- **The input family.**  `TrigJetsSpec` for the Lean function, for meshes of fewer than `2^63`
points and boxes of at most `2^53` entries. -/
theorem trigJets_spec (xs : Array Float) (L : Float) (crl crh cil cih : Array Float)
    (h0 : xs.size < 2 ^ 63) (h1 : crl.size ≤ 2 ^ 53) (h2 : crh.size < 2 ^ 64)
    (h3 : cil.size < 2 ^ 64) (h4 : cih.size < 2 ^ 64) :
    TrigJetsSpec xs L crl crh cil cih (trigJets xs L crl crh cil cih) := by
  have hx : xs.size.toUInt64.toNat = xs.size := toNat_toUInt64 (by omega)
  have hiff := validTrig_iff (xs := xs) (L := L) (crl := crl) (crh := crh) (cil := cil)
    (cih := cih) h0 (by omega) h2 h3 h4
  rw [trigJets_eq]
  by_cases hv : ValidTrig xs L crl crh cil cih
  swap
  · rw [ite_eq_right fun h => hv (hiff.mp h)]
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hv, fun _ => rfl⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h.1 hv⟩, fun h => absurd h (by decide)⟩
  rw [ite_eq_left (hiff.mpr hv)]
  have h2x : 2 ≤ xs.size := hv.1
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hx]; simp; omega), hx]; rfl
  set R := LeanExe.build (xs.size.toUInt64 - 1) fun i =>
    (spectralJet L xs[i.toNat]! xs[(i + 1).toNat]! (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
      (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih).re with hRdef
  have hR : ∀ i < xs.size - 1, R[i]! = (spectralJet L xs[i]! xs[i + 1]!
      (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
      (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih).re := by
    intro i hi
    have e1 : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
    have e2 : (UInt64.ofNat i + 1).toNat = i + 1 := by
      rw [UInt64.toNat_add, e1]; simp only [UInt64.reduceToNat]; omega
    rw [hRdef, LeanExe.Dialect.build_get (by rw [hn]; exact hi), e1, e2]
  obtain ⟨hacc, h01, hdata⟩ := collectJets_spec R (xs.size.toUInt64 - 1)
  rw [hn] at hacc hdata
  refine ⟨by rcases h01 with h | h <;> simp [h], ⟨fun h3 => ?_, fun h => absurd hv h⟩,
    ⟨fun hs => ⟨hv, fun i hi => ?_⟩, fun h => hacc.mpr fun i hi => ?_⟩, fun hs => ?_⟩
  · rcases h01 with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
  · rw [← hR i hi]
    exact hacc.mp hs i hi
  · rw [hR i hi]
    exact h.2 i hi
  obtain ⟨hsizes, hget⟩ := hdata hs
  have hall := hacc.mp hs
  refine ⟨hv, hsizes, fun ζ hζ i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsizes
  rw [hsizes.1] at hi
  have hc : cellAt (collectJets R (xs.size.toUInt64 - 1)).vlo
      (collectJets R (xs.size.toUInt64 - 1)).vhi (collectJets R (xs.size.toUInt64 - 1)).d1lo
      (collectJets R (xs.size.toUInt64 - 1)).d1hi (collectJets R (xs.size.toUInt64 - 1)).d2lo
      (collectJets R (xs.size.toUInt64 - 1)).d2hi i = R[i]! :=
    cellAt_of_accepted (hall i hi) (hget i hi)
  rw [hc, hR i hi]
  have hb1 : (LeanExe.build crl.size.toUInt64 fun _ => (1.0 : Float)).size = crl.size := by
    rw [LeanExe.Dialect.build_size, toNat_toUInt64 (by omega)]
  have hb0 : (LeanExe.build crl.size.toUInt64 fun _ => (0.0 : Float)).size = crl.size := by
    rw [LeanExe.Dialect.build_size, toNat_toUInt64 (by omega)]
  have hspec := spectralJet_spec L xs[i]! xs[i + 1]! (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
    (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih (by rw [hb1]; exact h1)
    (by rw [hb0]; omega) (by omega) h2 h3 h4
  have hacci : Accepted (spectralJet L xs[i]! xs[i + 1]!
      (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
      (LeanExe.build crl.size.toUInt64 fun _ => 0.0) crl crh cil cih).re := by
    rw [← hR i hi]; exact hall i hi
  have hvalid := hspec.2.2.1 _ (by simp only [parts, List.mem_cons, true_or]) hacci.1
  have hodd : crl.size % 2 = 1 := by have := hvalid.2.2.2.2.2.1; rwa [hb1] at this
  have hj := (hspec.2.2.2 ζ (by rw [hb1]; exact hζ)).2.1 hacci
  rw [hb1] at hj
  have e : (fun x => (spectralSum (value L.toBits) (crl.size / 2)
      (mult (LeanExe.build crl.size.toUInt64 fun _ => 1.0)
        (LeanExe.build crl.size.toUInt64 fun _ => 0.0) (crl.size / 2)) ζ 0 x).re) =
      trigSeries (value L.toBits) (crl.size / 2) ζ := by
    funext x
    unfold trigSeries
    rw [spectralSum_congr (fun k hk => ones_mult crl.size (by omega) k hk hodd)]
  rw [e] at hj
  exact hj

/-- **The layer on the input family.**  When `trigJets` accepts the boxes on the mesh and
`fourierLayer` accepts its jets, the output jets enclose the layer on every cell for every series of
the family, and at every real point of `[0, L]` some cell's intervals contain the layer's value and
first two derivatives. -/
theorem trigLayer_sound (xs : Array Float) (L w b : Float) (crl crh cil cih rre rim : Array Float)
    (h0 : xs.size < 2 ^ 29) (h1 : crl.size < 2 ^ 29) (h2 : crh.size < 2 ^ 29)
    (h3 : cil.size < 2 ^ 29) (h4 : cih.size < 2 ^ 29) (h7 : rre.size < 2 ^ 29)
    (h8 : rim.size < 2 ^ 29)
    (hin : (trigJets xs L crl crh cil cih).status = 0)
    (hs : let q := trigJets xs L crl crh cil cih
      (fourierLayer xs q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi L w b rre rim).status = 0) :
    let q := trigJets xs L crl crh cil cih
    let r := fourierLayer xs q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi L w b rre rim
    ∀ ζ : ℤ → ℂ, CoeffIn crl crh cil cih (crl.size / 2) ζ →
      let y := layer (value L.toBits) (value w.toBits) (value b.toBits) (rre.size / 2)
        (mult rre rim (rre.size / 2)) (trigSeries (value L.toBits) (crl.size / 2) ζ)
      (∀ i < xs.size - 1, JetOn (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i) (node xs i)
        (node xs (i + 1)) y) ∧
      ∀ x ∈ Set.Icc 0 (value L.toBits), ∃ i < xs.size - 1,
        x ∈ Set.Icc (node xs i) (node xs (i + 1)) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).val (y x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d1 (deriv y x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d2 (deriv (deriv y) x) := by
  intro q r ζ hζ
  obtain ⟨-, -, -, hq⟩ := trigJets_spec xs L crl crh cil cih (by omega) (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨-, hsz, hjets⟩ := hq hin
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsz
  obtain ⟨-, -, -, -, hz⟩ := fourierLayer_sound xs q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi L w b rre
    rim h0 (by rw [hsz.1]; omega) (by rw [hsz.2.1]; omega) (by rw [hsz.2.2.1]; omega)
    (by rw [hsz.2.2.2.1]; omega) (by rw [hsz.2.2.2.2.1]; omega) (by rw [hsz.2.2.2.2.2]; omega) h7 h8
    hs
  have := hz _ (hjets ζ hζ)
  rw [hsz.1] at this
  exact this

end Library.Numerics.Fourier.Layer
