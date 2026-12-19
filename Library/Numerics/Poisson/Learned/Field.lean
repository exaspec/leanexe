module

public import Library.Numerics.Poisson.Learned.Mesh
public import Library.Numerics.Fourier.Fno.LayerProof
public import Library.Numerics.Fourier.Lift.JetProof
public import Library.Numerics.Fourier.Lift.CoeffProof
public import Library.Numerics.Fourier.Lift.ForcingProof

@[expose] public section

/-!
The fields of the checker enclose the layers of the exact model.  On the `2m + 1` cells of the mesh
`0, 0, 1/m, …, 1, 1`, the field of the lift encloses the first three layers (`lifted_fieldJets`,
from the lift's `liftJet_channel` and `netMap_three`), the Fourier layer with the lift's coefficients
encloses the fourth (`fourier_fieldJets`, from the network's `affineCell_sound` and
`spectralCell_sound` with the lift's `liftCoeffs_spec`), and the last three layers are the network's
`layerJets` at kinds 0, 1, and 0 (`affineLayer_eq`, `tanhLayer_eq`), so the network's
`layerJets_sound` carries the invariant `FieldJets` to the output, which encloses the prediction on
every cell (`output_fieldJets`).  `collect_fieldJets` is the network's argument that an accepted
`collectJets` of cell jets holds those jets, stated for any target family.
-/

namespace Library.Numerics.Poisson.Learned

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval (Contains Encloses)
open Library.Numerics.Interval.Jets
open Library.Numerics.Integration (node ValidNodes)
open Library.Numerics.Integration.Fourier (coeff)
open Library.Numerics.Fourier.Spectral (CoeffIn spectralSum)
open Library.Numerics.LinearAlgebra.Interval (ofNat_toNat)
open Library.Numerics.Fourier.Layer (cellAt cellAt_of_accepted)
open Library.Numerics.Fourier.Fno (netMap layerMap affineMap multAt FieldJets layerJets
  layerJets_sound affineCell spectralCell affineCell_sound spectralCell_sound jetAdd_valid
  accepted_of_valid w_add w_mul toNat_add_mul_add pos_split)

/-! ### Words -/

theorem cells_toNat {m : UInt64} (hm : CellCount m) : (2 * m + 1).toNat = 2 * m.toNat + 1 := by
  obtain ⟨h1, h2⟩ := cellCount_pos hm
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  omega

theorem split_words {n : UInt64} (hn : n.toNat ≤ 2 ^ 20) {c i : ℕ} (hc : c < 256)
    (hi : i < n.toNat) :
    UInt64.ofNat (c * n.toNat + i) / n = UInt64.ofNat c ∧
      UInt64.ofNat (c * n.toNat + i) % n = UInt64.ofNat i := by
  have hp : c * n.toNat + i < 2 ^ 64 := by
    have : c * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul (by omega) hn
    omega
  obtain ⟨sd, sm⟩ := pos_split (c := c) hi
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div, ofNat_toNat hp, sd, ofNat_toNat (by omega)]
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, ofNat_toNat hp, sm, ofNat_toNat (by omega)]

/-! ### Collected cells -/

/-- An accepted `collectJets` of the cell jets `cell k` holds those jets, so it encloses a family
`g` on every cell when every accepted cell jet encloses its channel of `g`. -/
theorem collect_fieldJets {xs : Array Float} {n cout : UInt64} (hn : n.toNat ≤ 2 ^ 20)
    (hcout : cout.toNat ≤ 256) {cell : UInt64 → Jet2} {g : ℕ → ℝ → ℝ}
    (hs : (collectJets (LeanExe.build (cout * n) cell) (cout * n)).status = 0)
    (hon : ∀ c < cout.toNat, ∀ i < n.toNat, Accepted (cell (UInt64.ofNat (c * n.toNat + i))) →
      JetOn (cell (UInt64.ofNat (c * n.toNat + i))) (node xs i) (node xs (i + 1)) (g c)) :
    FieldJets xs n.toNat cout.toNat (collectJets (LeanExe.build (cout * n) cell) (cout * n)).vlo
      (collectJets (LeanExe.build (cout * n) cell) (cout * n)).vhi
      (collectJets (LeanExe.build (cout * n) cell) (cout * n)).d1lo
      (collectJets (LeanExe.build (cout * n) cell) (cout * n)).d1hi
      (collectJets (LeanExe.build (cout * n) cell) (cout * n)).d2lo
      (collectJets (LeanExe.build (cout * n) cell) (cout * n)).d2hi g := by
  have hN : (cout * n).toNat = cout.toNat * n.toNat :=
    w_mul (by have := Nat.mul_le_mul hcout hn; omega)
  obtain ⟨hacc, -, hdata⟩ := collectJets_spec (LeanExe.build (cout * n) cell) (cout * n)
  rw [hN] at hacc hdata
  have hall := hacc.mp hs
  obtain ⟨-, hget⟩ := hdata hs
  have hR : ∀ p < cout.toNat * n.toNat, (LeanExe.build (cout * n) cell)[p]! =
      cell (UInt64.ofNat p) := fun p hp => LeanExe.Dialect.build_get (by rw [hN]; exact hp)
  intro c hc i hi
  have hp : c * n.toNat + i < cout.toNat * n.toNat := by
    have : c * n.toNat + n.toNat ≤ cout.toNat * n.toNat := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    omega
  rw [cellAt_of_accepted (hall _ hp) (hget _ hp), hR _ hp]
  exact hon c hc i hi (by rw [← hR _ hp]; exact hall _ hp)

/-! ### The lift -/

theorem chan_liftCell (Z : JetVec) {c : ℕ} (hc : c < 4) :
    (liftCell Z).chan (UInt64.ofNat c) = coordJet Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi c := by
  interval_cases c <;> rfl

/-- The lifted field encloses the first three layers of the exact model on every cell. -/
theorem lifted_fieldJets {P : Array Float} {m : UInt64} (hm : CellCount m) (hP : P.size < 2 ^ 63)
    (hs : (lifted P m).status = 0) :
    FieldJets (meshPoints m) (2 * m.toNat + 1) 4 (lifted P m).vlo (lifted P m).vhi
      (lifted P m).d1lo (lifted P m).d1hi (lifted P m).d2lo (lifted P m).d2hi
      (netMap P kinds widths modes 1 (fun _ => forcing) 3) := by
  have hn := cells_toNat hm
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  set n := 2 * m + 1 with hndef
  set xs := meshPoints m with hxs
  set cells := LeanExe.build n fun k =>
    liftCell (Library.Numerics.Fourier.Lift.liftJetWith Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi P xs[k.toNat]! xs[(k + 1).toNat]!) with hcells
  have hdef : lifted P m =
      if LeanExe.loop n true (fun k ok => ok && cells[k.toNat]!.status == 0) then
        collectJets (LeanExe.build (4 * n) fun p => cells[(p % n).toNat]!.chan (p / n)) (4 * n)
      else ⟨1, #[], #[], #[], #[], #[], #[]⟩ := rfl
  by_cases hloop : LeanExe.loop n true (fun k ok => ok && cells[k.toNat]!.status == 0) = true
  swap
  · rw [hdef, ite_eq_right hloop] at hs
    exact absurd hs (by decide)
  rw [hdef, ite_eq_left hloop] at hs ⊢
  rw [← hn]
  refine collect_fieldJets (by omega) (by decide) hs fun c hc i hi _ => ?_
  have hc4 : c < 4 := hc
  obtain ⟨sd, sm⟩ := split_words (n := n) (by omega) (c := c) (by omega) hi
  rw [sd, sm]
  have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
  have hi1 : (UInt64.ofNat i + 1).toNat = i + 1 := by
    rw [w_add (by rw [hi']; show i + 1 < 2 ^ 64; omega), hi']; rfl
  have hcell : cells[i]! = liftCell (Library.Numerics.Fourier.Lift.liftJetWith
      Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi P xs[i]!
      xs[i + 1]!) := by
    rw [hcells, LeanExe.Dialect.build_get hi, hi', hi1]
  have hst := LeanExe.Dialect.loop_and_iff.mp hloop i hi
  rw [hi', beq_iff_eq, hcell] at hst
  rw [hi', hcell, chan_liftCell _ hc4]
  have hJ := Library.Numerics.Fourier.Lift.liftJet_channel (a := xs[i]!) (b := xs[i + 1]!) hP hst
    ⟨c, hc4⟩
  rw [netMap_three]
  exact hJ

/-! ### The Fourier layer -/

/-- The coefficient blocks of an accepted result of the lift hold the coefficients of the
corresponding layer of the exact model. -/
theorem coeffIn_lift {P : Array Float} {N : UInt64} (hP : P.size < 2 ^ 63)
    (hcf : (coefficients P N).status = 0) {j : ℕ} (hj : j < 4) :
    CoeffIn
      (LeanExe.build (2 * (16 : UInt64) + 1) fun k =>
        (coefficients P N).relo[(UInt64.ofNat j * (2 * 16 + 1) + k).toNat]!)
      (LeanExe.build (2 * (16 : UInt64) + 1) fun k =>
        (coefficients P N).rehi[(UInt64.ofNat j * (2 * 16 + 1) + k).toNat]!)
      (LeanExe.build (2 * (16 : UInt64) + 1) fun k =>
        (coefficients P N).imlo[(UInt64.ofNat j * (2 * 16 + 1) + k).toNat]!)
      (LeanExe.build (2 * (16 : UInt64) + 1) fun k =>
        (coefficients P N).imhi[(UInt64.ofNat j * (2 * 16 + 1) + k).toNat]!)
      (16 : UInt64).toNat
      (coeff (netMap P kinds widths modes 1 (fun _ => forcing) 3 j) (value (1.0 : Float).toBits)) := by
  have hsound := (Library.Numerics.Fourier.Lift.liftCoeffs_spec P N hP).1
  obtain ⟨-, -, -, h0⟩ := hsound
  obtain ⟨-, -, -, -, hbox⟩ := h0 hcf
  intro k hk
  rw [Finset.mem_Icc] at hk
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h33 : (2 * (16 : UInt64) + 1).toNat = 33 := rfl
  rw [h16] at hk ⊢
  set t := (k + ((16 : ℕ) : ℤ)).toNat with ht
  have htk : (t : ℤ) = k + 16 := Int.toNat_of_nonneg (by push_cast; omega)
  have ht33 : t < 33 := by omega
  have hidx : (UInt64.ofNat j * (2 * 16 + 1) + UInt64.ofNat t).toNat = 33 * j + t := by
    have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have ht' : (UInt64.ofNat t).toNat = t := ofNat_toNat (by omega)
    rw [UInt64.toNat_add, UInt64.toNat_mul, hj', ht', h33]
    omega
  have hb : ∀ f : UInt64 → Float, (LeanExe.build (2 * (16 : UInt64) + 1) f)[t]! =
      f (UInt64.ofNat t) := fun f => LeanExe.Dialect.build_get (by rw [h33]; exact ht33)
  rw [hb, hb, hb, hb, hidx]
  obtain ⟨hre, him⟩ := hbox j hj t ht33
  have hk' : ((t : ℤ) - 16) = k := by omega
  rw [hk'] at hre him
  rw [one_value, netMap_three, coeff_eq_coeffC]
  exact ⟨hre.2.2.2.1, hre.2.2.2.2, him.2.2.2.1, him.2.2.2.2⟩

/-- The Fourier layer with the lift's coefficients encloses the fourth layer of the exact model. -/
theorem fourier_fieldJets {P : Array Float} {N m : UInt64} (hm : CellCount m)
    (hP : P.size < 2 ^ 63) (hcf : (coefficients P N).status = 0) (hF : (lifted P m).status = 0)
    (hs : (fourierStep P N m).status = 0) :
    FieldJets (meshPoints m) (2 * m.toNat + 1) 4 (fourierStep P N m).vlo (fourierStep P N m).vhi
      (fourierStep P N m).d1lo (fourierStep P N m).d1hi (fourierStep P N m).d2lo
      (fourierStep P N m).d2hi (netMap P kinds widths modes 1 (fun _ => forcing) 4) := by
  have hn := cells_toNat hm
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  have hz := lifted_fieldJets hm hP hF
  set z := netMap P kinds widths modes 1 (fun _ => forcing) 3 with hzdef
  set n := 2 * m + 1 with hndef
  set xs := meshPoints m with hxs
  set F := lifted P m with hFdef
  set cf := coefficients P N with hcfdef
  have hdef : fourierStep P N m = collectJets (LeanExe.build (4 * n) fun k =>
      jetAdd (affineCell P 52 4 4 F.vlo F.vhi F.d1lo F.d1hi F.d2lo F.d2hi n (k / n) (k % n))
        (spectralCell Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
          1.0 P 72 4 4 16 cf.relo cf.rehi cf.imlo cf.imhi (k / n) (k % n))) (4 * n) := rfl
  rw [hdef] at hs ⊢
  rw [← hn] at hz ⊢
  rw [netMap_four]
  refine collect_fieldJets (by omega) (by decide) hs fun c hc i hi ha => ?_
  have hc4 : c < 4 := hc
  obtain ⟨sd, sm⟩ := split_words (n := n) (by omega) (c := c) (by omega) hi
  rw [sd, sm] at ha ⊢
  have hc' : (UInt64.ofNat c).toNat = c := ofNat_toNat (by omega)
  have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
  obtain ⟨-, -, hT, -⟩ := jetAdd_sound
    (affineCell P 52 4 4 F.vlo F.vhi F.d1lo F.d1hi F.d2lo F.d2hi n (UInt64.ofNat c) (UInt64.ofNat i))
    (spectralCell Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs 1.0 P
      72 4 4 16 cf.relo cf.rehi cf.imlo cf.imhi (UInt64.ofNat c) (UInt64.ofNat i))
  obtain ⟨hA, hB, hon, -⟩ := hT ha
  have hAff := affineCell_sound (P := P) (off := 52) (cin := 4) (cout := 4) (n := n)
    (c := UInt64.ofNat c) (i := UInt64.ofNat i) (by decide) (by decide) (by omega)
    (by rw [hc']; exact hc4) (by rw [hi']; exact hi) (by decide) (accepted_of_valid hA) (z := z)
    (a := node xs i) (b := node xs (i + 1)) (fun j hj => by rw [hi']; exact hz j hj i hi)
  have hSpec := spectralCell_sound (xs := xs) (P := P) (L := 1.0) (offR := 72) (cin := 4)
    (cout := 4) (K := 16) (c := UInt64.ofNat c) (i := UInt64.ofNat i) (relo := cf.relo)
    (rehi := cf.rehi) (imlo := cf.imlo) (imhi := cf.imhi) (by decide) (by decide) (by decide)
    (by rw [hc']; exact hc4) (by decide) (accepted_of_valid hB)
    (ζ := fun j => coeff (z j) (value (1.0 : Float).toBits))
    (fun j hj => coeffIn_lift hP hcf hj)
  have hcell : (UInt64.ofNat i + 1).toNat = i + 1 := by
    rw [w_add (by rw [hi']; show i + 1 < 2 ^ 64; omega), hi']; rfl
  rw [hi', hcell, hc'] at hSpec
  rw [hc'] at hAff
  have := hon _ _ _ _ hAff hSpec
  have e : layerMap P 2 4 4 16 52 (value (1.0 : Float).toBits) z c =
      affineMap P 52 4 4 z c + fun x => ∑ j ∈ Finset.range 4,
        (spectralSum (value (1.0 : Float).toBits) 16
          (multAt P (72 + (c * 4 + j) * (2 * 16 + 1))
            (72 + 4 * 4 * (2 * 16 + 1) + (c * 4 + j) * (2 * 16 + 1)) 16)
          (coeff (z j) (value (1.0 : Float).toBits)) 0 x).re := by
    unfold layerMap Library.Numerics.Fourier.Fno.spectralMap
    rfl
  rw [e]
  exact this

/-! ### The last three layers -/

theorem affineLayer_eq (xs : Array Float) (L : Float) (P : Array Float) (off cin cout : UInt64)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) :
    affineLayer P off cin cout vlo vhi d1lo d1hi d2lo d2hi n =
      layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P 0
        cin cout 0 off vlo vhi d1lo d1hi d2lo d2hi n := by
  unfold layerJets affineLayer
  rfl

theorem tanhLayer_eq (xs : Array Float) (L : Float) (P : Array Float) (c off : UInt64)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) :
    tanhLayer vlo vhi d1lo d1hi d2lo d2hi c n =
      layerJets Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L P 1
        c c 0 off vlo vhi d1lo d1hi d2lo d2hi n := by
  unfold layerJets tanhLayer
  rfl

/-- The output field encloses the prediction on every cell of the mesh. -/
theorem output_fieldJets {P : Array Float} {N m : UInt64} (hm : CellCount m)
    (hP : P.size < 2 ^ 63) (hcf : (coefficients P N).status = 0) (hF : (lifted P m).status = 0)
    (hG : (fourierStep P N m).status = 0) (hH : (fifthStep P N m).status = 0)
    (hT : (sixthStep P N m).status = 0) (hV : (outputStep P N m).status = 0) :
    ∀ k < 2 * m.toNat + 1, JetOn (cellAt (outputStep P N m).vlo (outputStep P N m).vhi
      (outputStep P N m).d1lo (outputStep P N m).d1hi (outputStep P N m).d2lo
      (outputStep P N m).d2hi k) (node (meshPoints m) k) (node (meshPoints m) (k + 1))
      (prediction P) := by
  have hn := cells_toNat hm
  obtain ⟨h1, h256⟩ := cellCount_pos hm
  have hsz : (meshPoints m).size = (2 * m + 1).toNat + 1 := by rw [meshPoints_size m hm, hn]
  have hval := mesh_valid hm
  have hz4 := fourier_fieldJets hm hP hcf hF hG
  rw [← hn] at hz4
  obtain ⟨-, -, h5⟩ := layerJets_sound (xs := meshPoints m) (P := P) (L := 1.0) (kind := 0)
    (cin := 4) (cout := 8) (K := 0) (off := 1128) (n := 2 * m + 1)
    (vlo := (fourierStep P N m).vlo) (vhi := (fourierStep P N m).vhi)
    (d1lo := (fourierStep P N m).d1lo) (d1hi := (fourierStep P N m).d1hi)
    (d2lo := (fourierStep P N m).d2lo) (d2hi := (fourierStep P N m).d2hi) hsz (by omega)
    (by omega) hval (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [← affineLayer_eq]; exact hH)
  have hz5 : FieldJets (meshPoints m) (2 * m + 1).toNat 8 (fifthStep P N m).vlo
      (fifthStep P N m).vhi (fifthStep P N m).d1lo (fifthStep P N m).d1hi (fifthStep P N m).d2lo
      (fifthStep P N m).d2hi (netMap P kinds widths modes 1 (fun _ => forcing) 5) := by
    rw [netMap_five]
    exact h5 _ hz4
  obtain ⟨-, -, h6⟩ := layerJets_sound (xs := meshPoints m) (P := P) (L := 1.0) (kind := 1)
    (cin := 8) (cout := 8) (K := 0) (off := 1168) (n := 2 * m + 1)
    (vlo := (fifthStep P N m).vlo) (vhi := (fifthStep P N m).vhi)
    (d1lo := (fifthStep P N m).d1lo) (d1hi := (fifthStep P N m).d1hi)
    (d2lo := (fifthStep P N m).d2lo) (d2hi := (fifthStep P N m).d2hi) hsz (by omega)
    (by omega) hval (Or.inr (Or.inl rfl)) (by decide) (by decide) (fun _ => rfl) (by decide)
    (by decide) (by rw [← tanhLayer_eq]; exact hT)
  have hz6 : FieldJets (meshPoints m) (2 * m + 1).toNat 8 (sixthStep P N m).vlo
      (sixthStep P N m).vhi (sixthStep P N m).d1lo (sixthStep P N m).d1hi (sixthStep P N m).d2lo
      (sixthStep P N m).d2hi (netMap P kinds widths modes 1 (fun _ => forcing) 6) := by
    rw [netMap_six]
    exact h6 _ hz5
  obtain ⟨-, -, h7⟩ := layerJets_sound (xs := meshPoints m) (P := P) (L := 1.0) (kind := 0)
    (cin := 8) (cout := 1) (K := 0) (off := 1168) (n := 2 * m + 1)
    (vlo := (sixthStep P N m).vlo) (vhi := (sixthStep P N m).vhi)
    (d1lo := (sixthStep P N m).d1lo) (d1hi := (sixthStep P N m).d1hi)
    (d2lo := (sixthStep P N m).d2lo) (d2hi := (sixthStep P N m).d2hi) hsz (by omega)
    (by omega) hval (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [← affineLayer_eq]; exact hV)
  have hz7 : FieldJets (meshPoints m) (2 * m + 1).toNat 1 (outputStep P N m).vlo
      (outputStep P N m).vhi (outputStep P N m).d1lo (outputStep P N m).d1hi
      (outputStep P N m).d2lo (outputStep P N m).d2hi
      (netMap P kinds widths modes 1 (fun _ => forcing) 7) := by
    rw [netMap_seven]
    exact h7 _ hz6
  intro k hk
  have := hz7 0 (by decide) k (by rw [hn]; exact hk)
  rw [Nat.zero_mul, Nat.zero_add] at this
  exact this

end Library.Numerics.Poisson.Learned
