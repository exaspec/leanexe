module

public import Library.Numerics.Interval.Crown.Layout
public import Library.Numerics.Interval.Jets.TanhProof
public import Library.Numerics.LinearAlgebra.Interval.Affine.Proof

@[expose] public section

/-!
The forward interval propagation of `crownBound`.  `affine_box` places the preactivations of map `k`
in the box that `intervalAffine` computes from a box of layer `k`, `tanhBox_box` places
their `tanh` in the box of the jet family's `tanhVal`, and `actBox_box` and `preBox_box` prove by
induction on the loop that the boxes of every layer and of every map's preactivations hold their
values at every input of the box.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open scoped Matrix

theorem act_succ (W b : Array Float) (ns : Array UInt64) (v : ℕ → ℝ) (k i : ℕ) :
    act W b ns v (k + 1) i =
      if k + 1 < depth ns then Real.tanh (preact W b ns v k i) else preact W b ns v k i := rfl

/-- `B` holds `n` finite intervals in order that contain the first `n` values of `x`. -/
def BoxOf (B : IntervalVec) (n : ℕ) (x : ℕ → ℝ) : Prop :=
  B.lo.size = n ∧ B.hi.size = n ∧
    ∀ i < n, Finite B.lo[i]!.toBits ∧ Finite B.hi[i]!.toBits ∧ val B.lo i ≤ x i ∧ x i ≤ val B.hi i

theorem ek_toNat {k : ℕ} (hk : k < 1024) : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)

theorem ek1_toNat {k : ℕ} (hk : k < 1024) : (UInt64.ofNat k + 1).toNat = k + 1 := by
  rw [UInt64.toNat_add, ek_toNat hk]; simp; omega

/-- The interval affine map of a box of layer `k` contains the preactivations of map `k`. -/
theorem affine_box {W b : Array Float} {ns : Array UInt64} (hD : Dims ns) {k : ℕ} (hk : k < 1024)
    {B : IntervalVec} {v : ℕ → ℝ} (hB : BoxOf B (dim ns k) (act W b ns v k))
    (h : (intervalAffine (weights W ns (UInt64.ofNat k)) (biases b ns (UInt64.ofNat k)) B.lo B.hi
      ns[(UInt64.ofNat k + 1).toNat]! ns[(UInt64.ofNat k).toNat]!).status = 0) :
    BoxOf (intervalAffine (weights W ns (UInt64.ofNat k)) (biases b ns (UInt64.ofNat k)) B.lo B.hi
      ns[(UInt64.ofNat k + 1).toNat]! ns[(UInt64.ofNat k).toNat]!) (dim ns (k + 1))
      (preact W b ns v k) := by
  rw [ek1_toNat hk, ek_toNat hk] at h ⊢
  have d1 := hD.lt (k + 1)
  have d2 := hD.lt k
  obtain ⟨bl, bh, bb⟩ := hB
  obtain ⟨-, sl, sh, fin, mem⟩ := intervalAffine_sound
    (by rw [weights_size hD hk]; nlinarith) (by rw [biases_size hk]; omega)
    (by rw [bl]; omega) (by rw [bh]; omega) h
  refine ⟨sl, sh, fun i hi => ⟨(fin i hi).1, (fin i hi).2, ?_⟩⟩
  have hz : (fun j : Fin (dim ns k) => act W b ns v k j.val) ∈
      Set.Icc (vec (dim ns k) B.lo) (vec (dim ns k) B.hi) :=
    ⟨fun j => (bb j j.isLt).2.2.1, fun j => (bb j j.isLt).2.2.2⟩
  have hm := mem _ hz
  have e : (mat (dim ns (k + 1)) (dim ns k) (weights W ns (UInt64.ofNat k)) *ᵥ
      fun j : Fin (dim ns k) => act W b ns v k j.val) ⟨i, hi⟩ +
      vec (dim ns (k + 1)) (biases b ns (UInt64.ofNat k)) ⟨i, hi⟩ = preact W b ns v k i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl (fun j _ => by rw [mat_weights hD hk ⟨i, hi⟩ j])]
    rw [Fin.sum_univ_eq_sum_range (fun j => wt W ns k i j * act W b ns v k j)]
    unfold preact
    congr 1
    exact biases_val hD hk hi
  exact ⟨(hm.1 ⟨i, hi⟩).trans (le_of_eq e), (le_of_eq e.symm).trans (hm.2 ⟨i, hi⟩)⟩

/-- `tanhBox` of an accepted box of `y` holds `tanh y`. -/
theorem tanhBox_box {Y : IntervalVec} {n : UInt64} {y : ℕ → ℝ} (hY : BoxOf Y n.toNat y)
    (h : (tanhBox Y n).status = 0) : BoxOf (tanhBox Y n) n.toNat fun i => Real.tanh (y i) := by
  unfold tanhBox at h ⊢
  by_cases hs : Y.status = 0
  · rw [ite_eq_left (by simpa using hs)] at h ⊢
    obtain ⟨c0, -, c2, -⟩ := collect_spec (LeanExe.build n fun i =>
      tanhVal ⟨0, Y.lo[i.toNat]!, Y.hi[i.toNat]!⟩) n
    have hall := c0.mp h
    obtain ⟨sl, sh, eq⟩ := c2 h
    refine ⟨sl, sh, fun i hi => ?_⟩
    have hrow : (LeanExe.build n fun i => tanhVal ⟨0, Y.lo[i.toNat]!, Y.hi[i.toNat]!⟩)[i]! =
        tanhVal ⟨0, Y.lo[i]!, Y.hi[i]!⟩ := by
      rw [LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans n.toNat_lt)]
    have hst := hall i hi
    rw [hrow] at hst
    obtain ⟨f1, f2, l1, u1⟩ := hY.2.2 i hi
    have hc : Encloses (⟨0, Y.lo[i]!, Y.hi[i]!⟩ : Interval) (y i) := fun _ => ⟨rfl, f1, f2, l1, u1⟩
    obtain ⟨-, g1, g2, m1, m2⟩ := encloses_tanhVal hc hst
    obtain ⟨el, eh⟩ := eq i hi
    rw [hrow] at el eh
    refine ⟨by rw [el]; exact g1, by rw [eh]; exact g2, ?_, ?_⟩
    · show value (collect _ n).lo[i]!.toBits ≤ _
      rw [el]; exact m1
    · show _ ≤ value (collect _ n).hi[i]!.toBits
      rw [eh]; exact m2
  · rw [ite_eq_right (by simpa using hs)] at h
    exact absurd h (by decide)

/-- The box of layer `k < L` holds the layer's values at every input of the box. -/
theorem actBox_box {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} (hD : Dims ns)
    {k : ℕ} (hk : k < depth ns)
    (hl : lo.size = dim ns 0) (hh : hi.size = dim ns 0)
    (hf : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits) :
    (actBox W b ns lo hi (UInt64.ofNat k)).status = 0 →
      ∀ v, InBox lo hi (dim ns 0) v →
        BoxOf (actBox W b ns lo hi (UInt64.ofNat k)) (dim ns k) (act W b ns v k) := by
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  unfold actBox
  have key := LeanExe.Dialect.loop_induction (n := UInt64.ofNat k)
    (init := (⟨0, lo, hi⟩ : IntervalVec))
    (f := fun j B =>
      if B.status == 0 then
        tanhBox (intervalAffine (weights W ns j) (biases b ns j) B.lo B.hi ns[(j + 1).toNat]!
          ns[j.toNat]!) ns[(j + 1).toNat]!
      else B)
    (fun j B => j ≤ k → B.status = 0 → ∀ v, InBox lo hi (dim ns 0) v →
      BoxOf B (dim ns j) (act W b ns v j))
    (fun _ _ v hv => ⟨hl, hh, fun j hj => ⟨(hf j hj).1, (hf j hj).2, (hv j hj).1, (hv j hj).2⟩⟩)
    (fun j B hj ih hjk hs v hv => by
      rw [ek_toNat hk1] at hj
      have hj1 : j < 1024 := by omega
      by_cases hB : B.status = 0
      · rw [ite_eq_left (by simpa using hB)] at hs ⊢
        have hbox := ih (by omega) hB v hv
        have hY := hs
        unfold tanhBox at hY
        have hA : (intervalAffine (weights W ns (UInt64.ofNat j)) (biases b ns (UInt64.ofNat j))
            B.lo B.hi ns[(UInt64.ofNat j + 1).toNat]! ns[(UInt64.ofNat j).toNat]!).status = 0 := by
          by_contra hc
          rw [ite_eq_right (by simpa using hc)] at hY
          exact absurd hY (by decide)
        have hpre := affine_box hD hj1 hbox hA
        have hm : (ns[(UInt64.ofNat j + 1).toNat]!).toNat = dim ns (j + 1) := by
          rw [ek1_toNat hj1]; rfl
        have ht := tanhBox_box (n := ns[(UInt64.ofNat j + 1).toNat]!) (by rw [hm]; exact hpre) hs
        rw [hm] at ht
        refine ⟨ht.1, ht.2.1, fun i hi => ?_⟩
        obtain ⟨g1, g2, m1, m2⟩ := ht.2.2 i hi
        rw [act_succ, ite_eq_left (by unfold depth at hk ⊢; omega)]
        exact ⟨g1, g2, m1, m2⟩
      · rw [ite_eq_right (by simpa using hB)] at hs
        exact absurd hs hB)
  rw [ek_toNat hk1] at key
  intro hs v hv
  exact key le_rfl hs v hv

/-- The box of the preactivations of map `k < L` holds them at every input of the box. -/
theorem preBox_box {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} (hD : Dims ns)
    {k : ℕ} (hk : k < depth ns) (hl : lo.size = dim ns 0) (hh : hi.size = dim ns 0)
    (hf : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits)
    (h : (preBox W b ns lo hi (UInt64.ofNat k)).status = 0) (v : ℕ → ℝ)
    (hv : InBox lo hi (dim ns 0) v) :
    BoxOf (preBox W b ns lo hi (UInt64.ofNat k)) (dim ns (k + 1)) (preact W b ns v k) := by
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  unfold preBox at h ⊢
  by_cases hB : (actBox W b ns lo hi (UInt64.ofNat k)).status = 0
  · rw [ite_eq_left (by simpa using hB)] at h ⊢
    exact affine_box hD hk1 (actBox_box hD hk hl hh hf hB v hv) h
  · rw [ite_eq_right (by simpa using hB)] at h
    exact absurd h (by decide)

end Library.Numerics.Interval.Crown
