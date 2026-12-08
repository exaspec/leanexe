module

public import Library.Numerics.Interval.Jets.RealProof
public import Library.Numerics.LinearAlgebra.Interval.Affine.Accept

@[expose] public section

/-!
The affine map of a vector of jets against its relation.  The program applies `intervalAffine` to
the value box and `intervalMatVec` to each derivative box, so `jetAffine_sound` takes the
inclusions, distances, statuses, and acceptance from the theorems of the interval affine maps
(`intervalAffine_sound`, `intervalMatVec_sound`, `intervalAffine_near`, `intervalMatVec_near`,
`intervalAffine_status`, `intervalMatVec_status`, `intervalAffine_accepts`,
`intervalMatVec_accepts`) and the derivatives from `jetBox_affine`.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine

theorem jetAffine_sound {W b vlo vhi d1lo d1hi d2lo d2hi : Array Float} {m n : UInt64}
    (hW : W.size < 2 ^ 29) (hb : b.size < 2 ^ 29) (h1 : vlo.size < 2 ^ 29)
    (h2 : vhi.size < 2 ^ 29) (h3 : d1lo.size < 2 ^ 29) (h4 : d1hi.size < 2 ^ 29)
    (h5 : d2lo.size < 2 ^ 29) (h6 : d2hi.size < 2 ^ 29) :
    JetAffineSpec W b vlo vhi d1lo d1hi d2lo d2hi m.toNat n.toNat
      (jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n) := by
  have sv := intervalAffine_status W b vlo vhi m n
  have sd := intervalMatVec_status W d1lo d1hi m n
  have se := intervalMatVec_status W d2lo d2hi m n
  have vv := validAffine_iff (m := m) (n := n) (b := b) (W := W) (lo := vlo) (hi := vhi)
    (by omega) (by omega) (by omega) (by omega)
  have vd := validMatVec_iff (m := m) (n := n) (W := W) (lo := d1lo) (hi := d1hi)
    (by omega) (by omega) (by omega)
  have ve := validMatVec_iff (m := m) (n := n) (W := W) (lo := d2lo) (hi := d2hi)
    (by omega) (by omega) (by omega)
  have v3 : (intervalAffine W b vlo vhi m n).status = 3 ↔
      ¬ValidAffine W b vlo vhi m.toNat n.toNat := by
    rw [sv.2.1, ← vv]; simp
  have d3 : (intervalMatVec W d1lo d1hi m n).status = 3 ↔
      ¬ValidMatVec W d1lo d1hi m.toNat n.toNat := by
    rw [sd.2.1, ← vd]; simp
  have e3 : (intervalMatVec W d2lo d2hi m n).status = 3 ↔
      ¬ValidMatVec W d2lo d2hi m.toNat n.toNat := by
    rw [se.2.1, ← ve]; simp
  -- acceptance of the three parts on valid input of moderate magnitude
  have acc : ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m.toNat n.toNat →
      (∀ i : Fin m.toNat,
        magnitude (mat m.toNat n.toNat W i) (vec n.toNat vlo) (vec n.toNat vhi) +
            |vec m.toNat b i| ≤ 2 ^ 898 ∧
          magnitude (mat m.toNat n.toNat W i) (vec n.toNat d1lo) (vec n.toNat d1hi) ≤ 2 ^ 898 ∧
          magnitude (mat m.toNat n.toNat W i) (vec n.toNat d2lo) (vec n.toNat d2hi) ≤ 2 ^ 898) →
      (intervalAffine W b vlo vhi m n).status = 0 ∧ (intervalMatVec W d1lo d1hi m n).status = 0 ∧
        (intervalMatVec W d2lo d2hi m n).status = 0 := by
    intro ⟨hVa, hVd, hVe⟩ hm
    have hn : n.toNat < 2 ^ 29 := by rw [← hVa.1.2.2.2.1]; exact h1
    exact ⟨intervalAffine_accepts hn hVa fun i => (hm i).1,
      intervalMatVec_accepts hn.le hVd fun i => (hm i).2.1,
      intervalMatVec_accepts hn.le hVe fun i => (hm i).2.2⟩
  unfold jetAffine
  dsimp only
  by_cases h0 : ((intervalAffine W b vlo vhi m n).status == 0 &&
      (intervalMatVec W d1lo d1hi m n).status == 0 &&
      (intervalMatVec W d2lo d2hi m n).status == 0) = true
  · rw [ite_eq_left h0]
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨hv0, hd0⟩, he0⟩ := h0
    obtain ⟨hVa, vs1, vs2, vfin, vbox⟩ :=
      intervalAffine_sound (by omega) (by omega) (by omega) (by omega) hv0
    obtain ⟨hVd, ds1, ds2, dfin, dbox⟩ :=
      intervalMatVec_sound (by omega) (by omega) (by omega) hd0
    obtain ⟨hVe, es1, es2, efin, ebox⟩ :=
      intervalMatVec_sound (by omega) (by omega) (by omega) he0
    have hV : ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m.toNat n.toNat := ⟨hVa, hVd, hVe⟩
    have hn : n.toNat < 2 ^ 29 := by rw [← hVa.1.2.2.2.1]; exact h1
    refine ⟨Or.inl rfl, ⟨fun h => by simp at h, fun h => absurd hV h⟩,
      fun _ => ⟨hV, ?_, fun a c z hz => jetBox_affine vbox dbox ebox hz, fun i => ?_⟩,
      fun _ _ => rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨vs1, fun i hi => (vfin i hi).1⟩, ⟨vs2, fun i hi => (vfin i hi).2⟩,
        ⟨ds1, fun i hi => (dfin i hi).1⟩, ⟨ds2, fun i hi => (dfin i hi).2⟩,
        ⟨es1, fun i hi => (efin i hi).1⟩, ⟨es2, fun i hi => (efin i hi).2⟩⟩
    · obtain ⟨nv1, nv2⟩ := intervalAffine_near (by omega) (by omega) (by omega) (by omega) hn hv0 i
      obtain ⟨nd1, nd2⟩ := intervalMatVec_near (by omega) (by omega) (by omega) hn.le hd0 i
      obtain ⟨ne1, ne2⟩ := intervalMatVec_near (by omega) (by omega) (by omega) hn.le he0 i
      exact ⟨nv1, nv2, nd1, nd2, ne1, ne2⟩
  · rw [ite_eq_right h0]
    have hnot : ¬((intervalAffine W b vlo vhi m n).status = 0 ∧
        (intervalMatVec W d1lo d1hi m n).status = 0 ∧
        (intervalMatVec W d2lo d2hi m n).status = 0) := by
      rintro ⟨a, b', c⟩
      exact h0 (by simp [a, b', c])
    by_cases h3 : ((intervalAffine W b vlo vhi m n).status == 3 ||
        (intervalMatVec W d1lo d1hi m n).status == 3 ||
        (intervalMatVec W d2lo d2hi m n).status == 3) = true
    · rw [ite_eq_left h3]
      have hnv : ¬ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m.toNat n.toNat := by
        rintro ⟨hVa, hVd, hVe⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at h3
        rcases h3 with (h | h) | h
        · exact v3.mp h hVa
        · exact d3.mp h hVd
        · exact e3.mp h hVe
      exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hnv, fun _ => rfl⟩, fun h => by simp at h,
        fun h => absurd h hnv⟩
    · rw [ite_eq_right h3]
      have hV : ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m.toNat n.toNat := by
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3
        obtain ⟨⟨a, b'⟩, c⟩ := h3
        exact ⟨not_not.mp (mt v3.mpr a), not_not.mp (mt d3.mpr b'), not_not.mp (mt e3.mpr c)⟩
      exact ⟨Or.inr (Or.inl rfl), ⟨fun h => by simp at h, fun h => absurd hV h⟩,
        fun h => by simp at h, fun hv hm => absurd (acc hv hm) hnot⟩

end Library.Numerics.Interval.Jets
