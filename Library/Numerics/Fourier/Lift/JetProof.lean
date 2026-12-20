module

public import Library.Numerics.Fourier.Lift.ForcingProof
public import Library.Numerics.Interval.Jets.LayerProof
public import Library.Numerics.Interval.Cells.Proof

@[expose] public section

/-!
The lifted jets against `LiftJetSpec`.  The input checks are `ValidParams` and `ValidCell`
(`paramsOk_iff`, `cellOk_iff`).  An accepted forcing jet is a vector of one jet that encloses the
forcing (`forcing_box`), `jetLayer_sound` carries it through the 8 tanh units of the words
`p[0..16)`, and `jetAffine_sound` through the 4×8 map and the biases of `p[16..52)`.  `lift_field`
identifies the composed function with the channels `field p c` of `Real.lean`.
-/

namespace Library.Numerics.Fourier.Lift

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.Cells (size_word idx)
open LeanExe.Dialect
open scoped Matrix

/-! ### The input checks -/

theorem paramsOk_iff {p : Array Float} (h : p.size < 2 ^ 63) :
    paramsOk p = true ↔ ValidParams p := by
  unfold paramsOk ValidParams
  rw [Bool.and_eq_true, loop_and_iff]
  have hs : decide ((52 : UInt64) ≤ p.size.toUInt64) = true ↔ 52 ≤ p.size := by
    rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, size_word h]; rfl
  rw [hs]
  have h52 : (52 : UInt64).toNat = 52 := rfl
  rw [h52]
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [idx (by omega), finite_iff]

theorem cellOk_iff (a b : Float) : cellOk a b = true ↔ ValidCell a b := by
  unfold cellOk ValidCell
  rw [Bool.and_eq_true, Bool.and_eq_true, finite_iff, finite_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨fa, fb⟩, h⟩
    exact ⟨fa, fb, (le_iff_value fa fb).mp h⟩
  · rintro ⟨fa, fb, h⟩
    exact ⟨⟨fa, fb⟩, (le_iff_value fa fb).mpr h⟩

/-! ### The field of the composed maps -/

theorem get_shift (p : Array Float) (n k : UInt64) (j : ℕ) (hj : j < n.toNat)
    (hk : j + k.toNat < 2 ^ 64) :
    (LeanExe.build n fun i => p[(i + k).toNat]!)[j]! = p[j + k.toNat]! := by
  rw [build_get hj, UInt64.toNat_add, idx (by omega)]
  exact congrArg _ (Nat.mod_eq_of_lt hk)

theorem get_plain (p : Array Float) (n : UInt64) (j : ℕ) (hj : j < n.toNat) :
    (LeanExe.build n fun i => p[i.toNat]!)[j]! = p[j]! := by
  rw [build_get hj, idx (by have := UInt64.toNat_lt n; omega)]

/-- The composition of the layer and the affine map, on the words that `liftJetWith` takes from
`p`, is the vector of the channels `field p c`. -/
theorem lift_field (p : Array Float) (t : ℝ) :
    (mat 4 8 (LeanExe.build 32 fun i => p[(i + 16).toNat]!) *ᵥ
        (fun i => Real.tanh ((mat 8 1 (LeanExe.build 8 fun i => p[i.toNat]!) *ᵥ
          (fun _ => forcing t) + vec 8 (LeanExe.build 8 fun i => p[(i + 8).toNat]!)) i)) +
      vec 4 (LeanExe.build 4 fun i => p[(i + 48).toNat]!)) =
      fun c : Fin 4 => field p c t := by
  funext c
  have hW : ∀ j : Fin 8, mat 4 8 (LeanExe.build 32 fun i => p[(i + 16).toNat]!) c j =
      word p (16 + 8 * c + j) := by
    intro j
    unfold mat word
    rw [get_shift p 32 16 _ (by simp; omega) (by simp; omega)]
    congr 3
    simp only [UInt64.reduceToNat]
    omega
  have hw : ∀ j : Fin 8, (mat 8 1 (LeanExe.build 8 fun i => p[i.toNat]!) *ᵥ
      (fun _ => forcing t)) j = word p j * forcing t := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    unfold mat word
    rw [get_plain p 8 _ (by simp)]
    simp
  have hd : ∀ j : Fin 8, vec 8 (LeanExe.build 8 fun i => p[(i + 8).toNat]!) j = word p (8 + j) := by
    intro j
    unfold vec word
    rw [get_shift p 8 8 _ (by simp) (by simp; omega)]
    congr 3
    simp only [UInt64.reduceToNat]
    omega
  have hb : vec 4 (LeanExe.build 4 fun i => p[(i + 48).toNat]!) c = word p (48 + c) := by
    unfold vec word
    rw [get_shift p 4 48 _ (by simp) (by simp; omega)]
    congr 3
    simp only [UInt64.reduceToNat]
    omega
  have hh : ∀ j : Fin 8, (mat 8 1 (LeanExe.build 8 fun i => p[i.toNat]!) *ᵥ
      (fun _ => forcing t) + vec 8 (LeanExe.build 8 fun i => p[(i + 8).toNat]!)) j =
      word p j * forcing t + word p (8 + j) := fun j => by rw [Pi.add_apply, hw j, hd j]
  simp only [hh]
  rw [Pi.add_apply, hb, add_comm]
  unfold field
  refine congrArg (word p (48 + (c : ℕ)) + ·) ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [hW j]

/-! ### The forcing as a vector of one jet -/

theorem jet_eta (J : Jet2) (h : Accepted J) :
    (⟨⟨0, J.val.lo, J.val.hi⟩, ⟨0, J.d1.lo, J.d1.hi⟩, ⟨0, J.d2.lo, J.d2.hi⟩⟩ : Jet2) = J := by
  obtain ⟨⟨s1, l1, h1⟩, ⟨s2, l2, h2⟩, ⟨s3, l3, h3⟩⟩ := J
  obtain ⟨e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

theorem forcing_box {F : Jet2} {a b : ℝ} (hF : Accepted F) (h : JetOn F a b forcing) :
    JetBox 1 #[F.val.lo] #[F.val.hi] #[F.d1.lo] #[F.d1.hi] #[F.d2.lo] #[F.d2.hi] a b
      fun t _ => forcing t := by
  refine jetBox_of_coords (z := fun _ => forcing) fun i => ?_
  rw [Fin.fin_one_eq_zero i]
  show JetOn ⟨⟨0, F.val.lo, F.val.hi⟩, ⟨0, F.d1.lo, F.d1.hi⟩, ⟨0, F.d2.lo, F.d2.hi⟩⟩ a b forcing
  rw [jet_eta F hF]
  exact h

/-! ### The relation -/

theorem liftJet_one {p : Array Float} {a b : Float} (hV : ValidParams p ∧ ValidCell a b) :
    LiftJetSpec p a b ⟨1, #[], #[], #[], #[], #[], #[]⟩ :=
  ⟨Or.inr (Or.inl rfl), ⟨fun h => absurd h (by decide), fun h => absurd hV h⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩

theorem liftJet_eq (p : Array Float) (a b : Float) :
    liftJet p a b = liftJetWith Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi p a b := rfl

/-- **The lifted jets.**  `liftJet` meets `LiftJetSpec` for parameter vectors of fewer than
`2^63` words. -/
theorem liftJet_spec (p : Array Float) (a b : Float) (hp : p.size < 2 ^ 63) :
    LiftJetSpec p a b (liftJet p a b) := by
  rw [liftJet_eq]
  unfold liftJetWith
  by_cases hv : (paramsOk p && cellOk a b) = true
  swap
  · rw [ite_eq_right hv]
    have hnv : ¬(ValidParams p ∧ ValidCell a b) := fun ⟨h1, h2⟩ =>
      hv (by rw [(paramsOk_iff hp).mpr h1, (cellOk_iff a b).mpr h2]; rfl)
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hnv, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun h => absurd h (by decide)⟩
  rw [ite_eq_left hv]
  rw [Bool.and_eq_true] at hv
  have hV : ValidParams p ∧ ValidCell a b := ⟨(paramsOk_iff hp).mp hv.1, (cellOk_iff a b).mp hv.2⟩
  have hF := forcingJet_spec a b
  rw [show forcingJet a b = forcingJetWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi a b from rfl] at hF
  generalize forcingJetWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi a b = F at hF ⊢
  by_cases hFa : jetAccepted F = true
  swap
  · rw [ite_eq_right hFa]; exact liftJet_one hV
  rw [ite_eq_left hFa]
  have hacc : Accepted F := by
    unfold jetAccepted at hFa
    simp only [Bool.and_eq_true, beq_iff_eq] at hFa
    exact ⟨hFa.1.1, hFa.1.2, hFa.2⟩
  have JF := hF.2.2.2.2 hacc
  have FB := forcing_box hacc JF
  have LH := jetLayer_sound (m := 8) (n := 1)
    (W := LeanExe.build 8 fun i => p[i.toNat]!) (b := LeanExe.build 8 fun i => p[(i + 8).toNat]!)
    (vlo := #[F.val.lo]) (vhi := #[F.val.hi]) (d1lo := #[F.d1.lo]) (d1hi := #[F.d1.hi])
    (d2lo := #[F.d2.lo]) (d2hi := #[F.d2.hi])
    (by rw [build_size]; decide) (by rw [build_size]; decide) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)
  generalize jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
    (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[F.val.lo] #[F.val.hi] #[F.d1.lo] #[F.d1.hi]
    #[F.d2.lo] #[F.d2.hi] 8 1 = H at LH ⊢
  by_cases hH : (H.status == 0) = true
  swap
  · rw [ite_eq_right hH]; exact liftJet_one hV
  rw [ite_eq_left hH]
  have hH0 : H.status = 0 := beq_iff_eq.mp hH
  obtain ⟨-, -, LH0, -⟩ := LH
  obtain ⟨-, ⟨Hsz, -⟩, LHbox⟩ := LH0 hH0
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at Hsz
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := Hsz
  have LZ := jetAffine_sound (m := 4) (n := 8)
    (W := LeanExe.build 32 fun i => p[(i + 16).toNat]!)
    (b := LeanExe.build 4 fun i => p[(i + 48).toNat]!)
    (vlo := H.vlo) (vhi := H.vhi) (d1lo := H.d1lo) (d1hi := H.d1hi) (d2lo := H.d2lo)
    (d2hi := H.d2hi) (by rw [build_size]; decide) (by rw [build_size]; decide)
    (by rw [s1.1]; decide) (by rw [s2.1]; decide) (by rw [s3.1]; decide) (by rw [s4.1]; decide)
    (by rw [s5.1]; decide) (by rw [s6.1]; decide)
  generalize jetAffine (LeanExe.build 32 fun i => p[(i + 16).toNat]!)
    (LeanExe.build 4 fun i => p[(i + 48).toNat]!) H.vlo H.vhi H.d1lo H.d1hi H.d2lo H.d2hi 4 8 = Z
    at LZ ⊢
  by_cases hZ : (Z.status == 0) = true
  swap
  · rw [ite_eq_right hZ]; exact liftJet_one hV
  rw [ite_eq_left hZ]
  have hZ0 : Z.status = 0 := beq_iff_eq.mp hZ
  obtain ⟨-, -, LZ0, -⟩ := LZ
  obtain ⟨-, Zfin, LZbox, -⟩ := LZ0 hZ0
  have ZB := LZbox _ _ _ (LHbox _ _ _ FB)
  have ZB1 : JetBox 4 Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi (value a.toBits) (value b.toBits)
      fun t => mat 4 8 (LeanExe.build 32 fun i => p[(i + 16).toNat]!) *ᵥ
        (fun i => Real.tanh ((mat 8 1 (LeanExe.build 8 fun i => p[i.toNat]!) *ᵥ
          (fun _ => forcing t) + vec 8 (LeanExe.build 8 fun i => p[(i + 8).toNat]!)) i)) +
        vec 4 (LeanExe.build 4 fun i => p[(i + 48).toNat]!) := ZB
  have ZB' : JetBox 4 Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi (value a.toBits) (value b.toBits)
      fun x (c : Fin 4) => field p c x := by
    rw [show (fun x (c : Fin 4) => field p c x) = fun t =>
      mat 4 8 (LeanExe.build 32 fun i => p[(i + 16).toNat]!) *ᵥ
        (fun i => Real.tanh ((mat 8 1 (LeanExe.build 8 fun i => p[i.toNat]!) *ᵥ
          (fun _ => forcing t) + vec 8 (LeanExe.build 8 fun i => p[(i + 8).toNat]!)) i)) +
        vec 4 (LeanExe.build 4 fun i => p[(i + 48).toNat]!) from funext fun t => (lift_field p t).symm]
    exact ZB1
  have hab : value a.toBits ∈ Icc (value a.toBits) (value b.toBits) := ⟨le_rfl, hV.2.2.2⟩
  refine ⟨Or.inl hZ0, ⟨fun h => absurd (hZ0.symm.trans h) (by decide), fun h => absurd hV h⟩,
    fun h => absurd hZ0 h, fun _ => ⟨Zfin, fun i hi => ?_, ZB'⟩⟩
  obtain ⟨z₁, z₂, hz⟩ := ZB'
  obtain ⟨-, -, c0, c1, c2⟩ := hz _ hab
  exact ⟨(c0.1 ⟨i, hi⟩).trans (c0.2 ⟨i, hi⟩), (c1.1 ⟨i, hi⟩).trans (c1.2 ⟨i, hi⟩),
    (c2.1 ⟨i, hi⟩).trans (c2.2 ⟨i, hi⟩)⟩

/-- Channel `c < 4` of an accepted `liftJet` encloses `field p c` on the cell in the sense of
`JetOn`. -/
theorem liftJet_channel {p : Array Float} {a b : Float} (hp : p.size < 2 ^ 63)
    (h : (liftJet p a b).status = 0) (c : Fin 4) :
    JetOn (coordJet (liftJet p a b).vlo (liftJet p a b).vhi (liftJet p a b).d1lo
      (liftJet p a b).d1hi (liftJet p a b).d2lo (liftJet p a b).d2hi c)
      (value a.toBits) (value b.toBits) (field p c) := by
  obtain ⟨-, -, -, h0⟩ := liftJet_spec p a b hp
  obtain ⟨hfin, -, hbox⟩ := h0 h
  refine jetOn_coord hbox c fun xs hxs => ?_
  exact (hfin xs hxs).2 c c.isLt

/-! ### The steps and the exact result -/

theorem liftJet_unfold (p : Array Float) (a b : Float) :
    liftJet p a b =
      if (paramsOk p && cellOk a b) = true then
        if jetAccepted (forcingJet a b) = true then
          if ((liftLayer p a b).status == 0) = true then
            if ((liftAffine p a b).status == 0) = true then liftAffine p a b
            else ⟨1, #[], #[], #[], #[], #[], #[]⟩
          else ⟨1, #[], #[], #[], #[], #[], #[]⟩
        else ⟨1, #[], #[], #[], #[], #[], #[]⟩
      else ⟨3, #[], #[], #[], #[], #[], #[]⟩ := rfl

theorem jetAccepted_iff (J : Jet2) : jetAccepted J = true ↔ Accepted J := by
  unfold jetAccepted Accepted
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- **The lifted jets, exactly.**  `liftJet` meets `LiftJetSpec`, has status 1 exactly for valid
input with a failed step, and with status 0 returns the affine map's result. -/
theorem liftJet_exact (p : Array Float) (a b : Float) (hp : p.size < 2 ^ 63) :
    LiftJetCall p a b (liftJet p a b) := by
  refine ⟨liftJet_spec p a b hp, ?_⟩
  rw [liftJet_unfold]
  by_cases hv : (paramsOk p && cellOk a b) = true
  swap
  · rw [ite_eq_right hv]
    have hnv : ¬(ValidParams p ∧ ValidCell a b) := fun ⟨h1, h2⟩ =>
      hv (by rw [(paramsOk_iff hp).mpr h1, (cellOk_iff a b).mpr h2]; rfl)
    exact ⟨⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hnv⟩, fun h => absurd h (by decide)⟩
  rw [ite_eq_left hv]
  rw [Bool.and_eq_true] at hv
  have hV : ValidParams p ∧ ValidCell a b := ⟨(paramsOk_iff hp).mp hv.1, (cellOk_iff a b).mp hv.2⟩
  have one : ((1 : UInt64) = 1 ↔ (ValidParams p ∧ ValidCell a b) ∧ LiftJetFails p a b) →
      ((⟨1, #[], #[], #[], #[], #[], #[]⟩ : JetVec).status = 1 ↔
        (ValidParams p ∧ ValidCell a b) ∧ LiftJetFails p a b) ∧
      ((⟨1, #[], #[], #[], #[], #[], #[]⟩ : JetVec).status = 0 →
        (⟨1, #[], #[], #[], #[], #[], #[]⟩ : JetVec) = liftAffine p a b) :=
    fun h => ⟨h, fun h0 => absurd h0 (by decide)⟩
  by_cases hF : jetAccepted (forcingJet a b) = true
  swap
  · rw [ite_eq_right hF]
    exact one ⟨fun _ => ⟨hV, Or.inl fun h => hF ((jetAccepted_iff _).mpr h)⟩, fun _ => rfl⟩
  rw [ite_eq_left hF]
  have hacc := (jetAccepted_iff _).mp hF
  by_cases hH : ((liftLayer p a b).status == 0) = true
  swap
  · rw [ite_eq_right hH]
    exact one ⟨fun _ => ⟨hV, Or.inr (Or.inl fun h => hH (beq_iff_eq.mpr h))⟩, fun _ => rfl⟩
  rw [ite_eq_left hH]
  by_cases hZ : ((liftAffine p a b).status == 0) = true
  swap
  · rw [ite_eq_right hZ]
    exact one ⟨fun _ => ⟨hV, Or.inr (Or.inr fun h => hZ (beq_iff_eq.mpr h))⟩, fun _ => rfl⟩
  rw [ite_eq_left hZ]
  have hZ0 : (liftAffine p a b).status = 0 := beq_iff_eq.mp hZ
  refine ⟨⟨fun h => absurd (hZ0.symm.trans h) (by decide), fun ⟨_, hf⟩ => ?_⟩, fun _ => rfl⟩
  rcases hf with h | h | h
  · exact absurd hacc h
  · exact absurd (beq_iff_eq.mp hH) h
  · exact absurd hZ0 h

end Library.Numerics.Fourier.Lift
