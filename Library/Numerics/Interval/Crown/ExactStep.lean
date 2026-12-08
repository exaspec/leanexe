module

public import Library.Numerics.Interval.Crown.Precision

@[expose] public section

/-!
The distance of one backward step of `crownBound` from the same step on the floats it holds, carried
out in real arithmetic.  `advance_close` bounds the rounding of `advance`: the kept midpoints lie
within the enclosures' distances of the exact coefficients, and the new constant within the
constant's distance, five times the rounding term, and a relative `2^-49` of the exact one.
`backAffine_close` and `backTanh_close` supply the enclosures' distances of the rows of the interval
affine maps, the sums of the interval dot product, and the dot terms.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset
open scoped Matrix

set_option exponentiation.threshold 4096

/-- The lines that `crownBound` uses, from its relaxations `relaxAt` on the preactivation boxes
`preBox` of its forward pass, and the larger magnitude of the ends of each box.  `FwdEq.lean`
shows them equal to `specLines` where the program's precision proof uses them. -/
noncomputable def progLines (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float)
    (K : UInt64) : Lines where
  aL k i := value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.aL.toBits
  bL k i := value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.bL.toBits
  aU k i := value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.aU.toBits
  bU k i := value (relaxAt W b ns lo hi P K (UInt64.ofNat k))[i]!.bU.toBits
  M k i := max |val (preBox W b ns lo hi (UInt64.ofNat k)).lo i|
    |val (preBox W b ns lo hi (UInt64.ofNat k)).hi i|

/-- The arithmetic of the constant of `advance`. -/
theorem advance_arith {dv Bh sv Ch tv c β Sg : ℝ} (hB : |Bh - c| ≤ β)
    (hC : |Ch| ≤ 4 * Sg + 1 / 2 ^ 1063) (hSg : 0 ≤ Sg)
    (hs : |sv - (dv + Bh)| ≤ |dv + Bh| / 2 ^ 51 + 1 / 2 ^ 1074)
    (ht : |tv - (sv + Ch)| ≤ |sv + Ch| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |tv - (dv + c)| ≤ β + 5 * Sg + (|dv| + |c| + β) / 2 ^ 49 + 1 / 2 ^ 1060 := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans hB
  have a1 : |dv + Bh| ≤ |dv| + |c| + β := by
    have := abs_add_le dv Bh
    have := abs_sub_abs_le_abs_sub Bh c
    linarith
  have a2 : |sv| ≤ |dv + Bh| + |dv + Bh| / 2 ^ 51 + 1 / 2 ^ 1074 := by
    have := abs_sub_abs_le_abs_sub sv (dv + Bh)
    linarith
  have a3 := abs_add_le sv Ch
  have s1 := abs_le.mp hs
  have t1 := abs_le.mp ht
  have b1 := abs_le.mp hB
  have c1 := abs_le.mp hC
  have hd := abs_nonneg dv
  have hc := abs_nonneg c
  rw [abs_le]
  constructor <;> nlinarith

/-- **The rounding of `advance`.**  For enclosures `Q` of exact coefficients `X` within `ρ`, an
upper end of the constant within `β` of `c`, and magnitudes `M ≤ Mb`, the kept coefficients lie
within `ρ` of `X`, and the new constant within `β + 5 Σⱼ (ρⱼ + 2^-1071) Mbⱼ` and a relative
`2^-49` of `d + c`. -/
theorem advance_close {d : Float} {Q : IntervalVec} {B : Interval} {M : Array Float} {n : UInt64}
    (hn : n.toNat ≤ 256) (hMs : M.size = n.toNat) (h : (advance d Q B M n).status = 0)
    {X ρ Mb : ℕ → ℝ} {c β : ℝ}
    (hQ : ∀ j < n.toNat, |val Q.lo j - X j| ≤ ρ j ∧ |val Q.hi j - X j| ≤ ρ j)
    (hB : |value B.hi.toBits - c| ≤ β)
    (hM : ∀ j < n.toNat, 0 ≤ val M j ∧ val M j ≤ Mb j) :
    (∀ j < n.toNat, |val (advance d Q B M n).p j - X j| ≤ ρ j) ∧
      |value (advance d Q B M n).d.toBits - (value d.toBits + c)| ≤
        β + 5 * ∑ j ∈ range n.toNat, (ρ j + 1 / 2 ^ 1071) * Mb j +
          (|value d.toBits| + |c| + β) / 2 ^ 49 + 1 / 2 ^ 1060 := by
  obtain ⟨-, -, sD, sC, ss, st, eadv⟩ := advance_parts h
  rw [eadv]
  dsimp only
  set p' := mids Q n with hp'
  set D := offsets Q p' n with hDd
  set e := LeanExe.build n fun j => bound D[j.toNat]! with he
  have Dacc := allAccepted_iff.mp sD
  have facts : ∀ j < n.toNat, Finite p'[j]!.toBits ∧ val Q.lo j ≤ val p' j ∧
      val p' j ≤ val Q.hi j ∧ 0 ≤ val e j ∧ val e j ≤ 3 * (ρ j + 1 / 2 ^ 1071) := fun j hj => by
    have hs := Dacc j hj
    have eD : D[j]! = offset Q.lo[j]! Q.hi[j]! p'[j]! := offsets_get hj
    rw [eD] at hs
    obtain ⟨fl, fh, le, fx, -, hb⟩ := offset_sound hs
    have ep : p'[j]! = AffineForms.mid Q.lo[j]! Q.hi[j]! := mids_get hj
    obtain ⟨fm, m1, m2⟩ := mid_mem fl fh le
    rw [← ep] at fm m1 m2
    obtain ⟨dl, dh⟩ := hQ j hj
    have hρ : 0 ≤ ρ j := (abs_nonneg _).trans dl
    have ee : e[j]! = bound D[j]! := by
      rw [he, LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
    have b3 := bound_le_three hs m1 m2 (D := ρ j + 1 / 2 ^ 1071) (dl.trans (by linarith))
      (dh.trans (by linarith)) (by linarith)
    have h0 := hb (value Q.lo[j]!.toBits) le_rfl (m1.trans m2)
    unfold val
    rw [ee, eD]
    exact ⟨fm, m1, m2, (abs_nonneg _).trans h0, b3⟩
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨-, m1, m2, -, -⟩ := facts j hj
    obtain ⟨dl, dh⟩ := hQ j hj
    exact abs_sub_le_of_mem m1 m2 dl dh
  · have esz : e.size = n.toNat := by rw [he, LeanExe.Dialect.build_size]
    have Cd := (intervalDot_near (w := e) (lo := M) (hi := M) (by rw [esz]; omega) sC).2
    rw [upperEnd_self, magnitude_self, esz] at Cd
    have eY : ∑ k : Fin n.toNat, vec n.toNat e k * vec n.toNat M k =
        ∑ j ∈ range n.toNat, val e j * val M j := fin_range_sum (fun j => val e j * val M j)
    have eY' : ∑ k : Fin n.toNat, |vec n.toNat e k| * |vec n.toNat M k| =
        ∑ j ∈ range n.toNat, val e j * val M j := by
      refine (fin_range_sum (fun j => |val e j| * |val M j|)).trans (sum_congr rfl fun j hj => ?_)
      rw [abs_of_nonneg (facts j (mem_range.mp hj)).2.2.2.1,
        abs_of_nonneg (hM j (mem_range.mp hj)).1]
    rw [eY, eY'] at Cd
    have hY0 : 0 ≤ ∑ j ∈ range n.toNat, val e j * val M j :=
      sum_nonneg fun j hj => mul_nonneg (facts j (mem_range.mp hj)).2.2.2.1
        (hM j (mem_range.mp hj)).1
    have hYb : ∑ j ∈ range n.toNat, val e j * val M j ≤
        3 * ∑ j ∈ range n.toNat, (ρ j + 1 / 2 ^ 1071) * Mb j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have f := facts j (mem_range.mp hj)
      have m := hM j (mem_range.mp hj)
      have := mul_le_mul f.2.2.2.2 m.2 m.1 (by linarith [f.2.2.2.1])
      linarith
    have hSg : 0 ≤ ∑ j ∈ range n.toNat, (ρ j + 1 / 2 ^ 1071) * Mb j := by linarith
    have hn' : (n.toNat : ℝ) ≤ 256 := by exact_mod_cast hn
    have hC : |value (intervalDot e M M).hi.toBits| ≤
        4 * ∑ j ∈ range n.toNat, (ρ j + 1 / 2 ^ 1071) * Mb j + 1 / 2 ^ 1063 := by
      have c1 := abs_le.mp Cd
      have k1 : (n.toNat : ℝ) * ((∑ j ∈ range n.toNat, val e j * val M j) / 2 ^ 49 + 1 / 2 ^ 1071) ≤
          256 * ((∑ j ∈ range n.toNat, val e j * val M j) / 2 ^ 49 + 1 / 2 ^ 1071) :=
        mul_le_mul_of_nonneg_right hn' (by positivity)
      rw [abs_le]; constructor <;> nlinarith
    obtain ⟨-, -, -, -, ds⟩ := Cells.add_step ss
    obtain ⟨-, -, -, -, dt⟩ := Cells.add_step st
    exact advance_arith hB hC hSg ds dt

/-- **The affine step's distances.**  The kept coefficients lie within the interval affine maps' row
distances of the exact `Wᵀ p` of the held floats, and the constant within `advance_close`'s distance
of `d + pᵀ b`. -/
theorem backAffine_close {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16) {k : ℕ} (hk : k < depth ns)
    {S : Back} (hp : S.p.size = dim ns (k + 1))
    (h : (backAffine W b ns lo hi (UInt64.ofNat k) S).status = 0) :
    (∀ j < dim ns k, |val (backAffine W b ns lo hi (UInt64.ofNat k) S).p j -
        ∑ i ∈ range (dim ns (k + 1)), val S.p i * wt W ns k i j| ≤
      dim ns (k + 1) * ((∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| * |val S.p i|) / 2 ^ 49 +
        1 / 2 ^ 1071)) ∧
    |value (backAffine W b ns lo hi (UInt64.ofNat k) S).d.toBits -
        (value S.d.toBits + ∑ i ∈ range (dim ns (k + 1)), val S.p i * bs b ns k i)| ≤
      dim ns (k + 1) * ((∑ i ∈ range (dim ns (k + 1)), |val S.p i| * |bs b ns k i|) / 2 ^ 49 +
        1 / 2 ^ 1071) +
      5 * ∑ j ∈ range (dim ns k), (dim ns (k + 1) *
        ((∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| * |val S.p i|) / 2 ^ 49 + 1 / 2 ^ 1071) +
          1 / 2 ^ 1071) * inMag lo hi k j +
      (|value S.d.toBits| + |∑ i ∈ range (dim ns (k + 1)), val S.p i * bs b ns k i| +
        dim ns (k + 1) * ((∑ i ∈ range (dim ns (k + 1)), |val S.p i| * |bs b ns k i|) / 2 ^ 49 +
          1 / 2 ^ 1071)) / 2 ^ 49 + 1 / 2 ^ 1060 := by
  have hD := hN.dims
  have hk1 : k < 1024 := by have := hD.1; unfold depth at hk; omega
  have d0 := hN.small k
  have d1 := hN.small (k + 1)
  have l0 := hD.lt k
  have l1 := hD.lt (k + 1)
  unfold backAffine at h ⊢
  rw [ek1_toNat hk1, ek_toNat hk1] at h ⊢
  dsimp only at h ⊢
  set Wt := weightsT W ns (UInt64.ofNat k) with hWt
  set bk := biases b ns (UInt64.ofNat k) with hbk
  set M := (if UInt64.ofNat k == 0 then mags lo hi ns[k]! else
    LeanExe.build ns[k]! fun _ => (1.0 : Float)) with hM
  have Msize : M.size = ns[k]!.toNat := by
    rw [hM]; split <;> simp [mags, LeanExe.Dialect.build_size]
  obtain ⟨sQ, sB, -, -, -, -, -⟩ := advance_parts h
  have hWts : Wt.size = dim ns k * dim ns (k + 1) := weightsT_size hD hk1
  have rowval : ∀ j (hj : j < dim ns k), ∑ i : Fin (dim ns (k + 1)),
      mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩ i * vec (dim ns (k + 1)) S.p i =
        ∑ i ∈ range (dim ns (k + 1)), val S.p i * wt W ns k i j := fun j hj => by
    rw [Finset.sum_congr rfl (fun i _ => by rw [mat_weightsT hD hk1 ⟨j, hj⟩ i])]
    exact (fin_range_sum (fun i => wt W ns k i j * val S.p i)).trans
      (sum_congr rfl fun i _ => mul_comm _ _)
  have rowmag : ∀ j (hj : j < dim ns k), magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj⟩)
      (vec (dim ns (k + 1)) S.p) (vec (dim ns (k + 1)) S.p) =
        ∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| * |val S.p i| := fun j hj => by
    rw [magnitude_self]
    rw [Finset.sum_congr rfl (fun i _ => by rw [mat_weightsT hD hk1 ⟨j, hj⟩ i])]
    exact fin_range_sum (fun i => |wt W ns k i j| * |val S.p i|)
  have hQ : ∀ j < ns[k]!.toNat,
      |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo j -
          ∑ i ∈ range (dim ns (k + 1)), val S.p i * wt W ns k i j| ≤
        dim ns (k + 1) * ((∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| * |val S.p i|) /
          2 ^ 49 + 1 / 2 ^ 1071) ∧
      |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi j -
          ∑ i ∈ range (dim ns (k + 1)), val S.p i * wt W ns k i j| ≤
        dim ns (k + 1) * ((∑ i ∈ range (dim ns (k + 1)), |wt W ns k i j| * |val S.p i|) /
          2 ^ 49 + 1 / 2 ^ 1071) := fun j hj => by
    have hj' : j < dim ns k := hj
    obtain ⟨dl, dh⟩ := intervalMatVec_near (W := Wt) (lo := S.p) (hi := S.p) (m := ns[k]!)
      (n := ns[k + 1]!) (by rw [hWts]; nlinarith) (by rw [hp]; omega) (by rw [hp]; omega)
      (by show dim ns (k + 1) ≤ 2 ^ 29; omega) sQ ⟨j, hj'⟩
    have dl' : |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).lo j -
        affLower (mat (dim ns k) (dim ns (k + 1)) Wt) 0 (vec (dim ns (k + 1)) S.p)
          (vec (dim ns (k + 1)) S.p) ⟨j, hj'⟩| ≤ dim ns (k + 1) *
        (magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj'⟩) (vec (dim ns (k + 1)) S.p)
          (vec (dim ns (k + 1)) S.p) / 2 ^ 49 + 1 / 2 ^ 1071) := dl
    have dh' : |val (intervalMatVec Wt S.p S.p ns[k]! ns[k + 1]!).hi j -
        affUpper (mat (dim ns k) (dim ns (k + 1)) Wt) 0 (vec (dim ns (k + 1)) S.p)
          (vec (dim ns (k + 1)) S.p) ⟨j, hj'⟩| ≤ dim ns (k + 1) *
        (magnitude (mat (dim ns k) (dim ns (k + 1)) Wt ⟨j, hj'⟩) (vec (dim ns (k + 1)) S.p)
          (vec (dim ns (k + 1)) S.p) / 2 ^ 49 + 1 / 2 ^ 1071) := dh
    rw [affLower_apply, Pi.zero_apply, add_zero, lowerEnd_self, rowval j hj', rowmag j hj'] at dl'
    rw [affUpper_apply, Pi.zero_apply, add_zero, upperEnd_self, rowval j hj', rowmag j hj'] at dh'
    exact ⟨dl', dh'⟩
  have hbks : bk.size = dim ns (k + 1) := biases_size hk1
  have Bd := (intervalDot_near (w := S.p) (lo := bk) (hi := bk) (by rw [hp]; omega) sB).2
  have Bmag : magnitude (vec S.p.size S.p) (vec S.p.size bk) (vec S.p.size bk) =
      ∑ i ∈ range (dim ns (k + 1)), |val S.p i| * |bs b ns k i| := by
    rw [magnitude_self]
    refine (fsum hp (fun i => |val S.p i| * |val bk i|)).trans (sum_congr rfl fun i hi => ?_)
    rw [biases_val hD hk1 (mem_range.mp hi)]
  have Bend : upperEnd (vec S.p.size S.p) (vec S.p.size bk) (vec S.p.size bk) =
      ∑ i ∈ range (dim ns (k + 1)), val S.p i * bs b ns k i := by
    rw [upperEnd_self]
    refine (fsum hp (fun i => val S.p i * val bk i)).trans (sum_congr rfl fun i hi => ?_)
    rw [biases_val hD hk1 (mem_range.mp hi)]
  rw [Bmag, Bend, hp] at Bd
  have hMb : ∀ j < ns[k]!.toNat, 0 ≤ val M j ∧ val M j ≤ inMag lo hi k j := fun j hj => by
    rw [hM]
    by_cases k0 : k = 0
    · subst k0
      rw [ite_eq_left (by decide)]
      obtain ⟨f1, f2, le, -, -⟩ := hbox.2.2 j hj
      obtain ⟨-, g2, g3⟩ := mags_facts hj f1 f2 le (le_max_left _ _) (le_max_right _ _)
      unfold inMag
      rw [ite_eq_left rfl]
      exact ⟨g2, g3⟩
    · have hne : (UInt64.ofNat k == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro he
        have := congrArg UInt64.toNat he
        rw [ek_toNat hk1] at this; exact k0 this
      rw [hne, ite_eq_right (by decide)]
      obtain ⟨-, g2, g3⟩ := ones_facts hj
      unfold inMag
      rw [ite_eq_right k0]
      exact ⟨g2, g3⟩
  exact advance_close (by show dim ns k ≤ 256; exact d0) Msize h hQ Bd hMb

/-- The slope that `backTanh` selects for neuron `i`: the upper line's where the held coefficient
is at least 0, and the lower line's otherwise. -/
noncomputable def selA (R : Array Relax) (p : Array Float) (i : ℕ) : ℝ :=
  if 0 ≤ val p i then value R[i]!.aU.toBits else value R[i]!.aL.toBits

/-- The intercept that `backTanh` selects for neuron `i`. -/
noncomputable def selB (R : Array Relax) (p : Array Float) (i : ℕ) : ℝ :=
  if 0 ≤ val p i then value R[i]!.bU.toBits else value R[i]!.bL.toBits

/-- **The tanh step's distances.**  The kept coefficients lie within the dot terms' distances of
`pᵢ aᵢ` with the selected slopes, and the constant within `advance_close`'s distance of
`d + Σᵢ pᵢ cᵢ` with the selected intercepts. -/
theorem backTanh_close {R : Array Relax} {Y : IntervalVec} {m : UInt64} {S : Back}
    (hm : m.toNat ≤ 256) (hp : S.p.size = m.toNat)
    (hpf : ∀ i < m.toNat, Finite S.p[i]!.toBits ∧ |val S.p i| ≤ 2 ^ 400)
    (hR : ∀ i < m.toNat, Finite R[i]!.aL.toBits ∧ Finite R[i]!.bL.toBits ∧
      Finite R[i]!.aU.toBits ∧ Finite R[i]!.bU.toBits ∧ |value R[i]!.aL.toBits| ≤ 16 ∧
      |value R[i]!.aU.toBits| ≤ 16)
    (hY : ∀ i < m.toNat, Finite Y.lo[i]!.toBits ∧ Finite Y.hi[i]!.toBits ∧ val Y.lo i ≤ val Y.hi i)
    (h : (backTanh R Y m S).status = 0) :
    (∀ i < m.toNat, |val (backTanh R Y m S).p i - val S.p i * selA R S.p i| ≤
        |val S.p i| * |selA R S.p i| / 2 ^ 51 + 1 / 2 ^ 1073) ∧
    |value (backTanh R Y m S).d.toBits -
        (value S.d.toBits + ∑ i ∈ range m.toNat, val S.p i * selB R S.p i)| ≤
      m.toNat * ((∑ i ∈ range m.toNat, |val S.p i| * |selB R S.p i|) / 2 ^ 49 + 1 / 2 ^ 1071) +
      5 * ∑ i ∈ range m.toNat, (|val S.p i| * |selA R S.p i| / 2 ^ 51 + 1 / 2 ^ 1073 +
        1 / 2 ^ 1071) * max |val Y.lo i| |val Y.hi i| +
      (|value S.d.toBits| + |∑ i ∈ range m.toNat, val S.p i * selB R S.p i| +
        m.toNat * ((∑ i ∈ range m.toNat, |val S.p i| * |selB R S.p i|) / 2 ^ 49 +
          1 / 2 ^ 1071)) / 2 ^ 49 + 1 / 2 ^ 1060 := by
  unfold backTanh at h ⊢
  dsimp only at h ⊢
  set a := LeanExe.build m fun i =>
    if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.aU else R[i.toNat]!.aL with ha
  set c := LeanExe.build m fun i =>
    if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.bU else R[i.toNat]!.bL with hc
  have aget : ∀ i < m.toNat, a[i]! = if 0.0 ≤ S.p[i]! then R[i]!.aU else R[i]!.aL := fun i hi => by
    rw [ha, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
  have cget : ∀ i < m.toNat, c[i]! = if 0.0 ≤ S.p[i]! then R[i]!.bU else R[i]!.bL := fun i hi => by
    rw [hc, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
  have aval : ∀ i < m.toNat, val a i = selA R S.p i := fun i hi => by
    unfold val selA; rw [aget i hi]; exact sel_val (hpf i hi).1
  have cval : ∀ i < m.toNat, val c i = selB R S.p i := fun i hi => by
    unfold val selB; rw [cget i hi]; exact sel_val (hpf i hi).1
  have afin : ∀ i < m.toNat, Finite a[i]!.toBits ∧ |val a i| ≤ 16 := fun i hi => by
    unfold val
    rw [aget i hi]
    obtain ⟨f1, -, f3, -, b1, b2⟩ := hR i hi
    exact sel_facts (hpf i hi).1 f3 f1 b2 b1
  have csize : c.size = m.toNat := by rw [hc, LeanExe.Dialect.build_size]
  set rows := LeanExe.build m fun i => dotTerm S.p[i.toNat]! a[i.toNat]! a[i.toNat]! with hrows
  have er : ∀ i < m.toNat, rows[i]! = dotTerm S.p[i]! a[i]! a[i]! := fun i hi => by
    rw [hrows, LeanExe.Dialect.build_get hi, ofNat_toNat (hi.trans m.toNat_lt)]
  have Msize : (mags Y.lo Y.hi m).size = m.toNat := by simp [mags, LeanExe.Dialect.build_size]
  obtain ⟨sQ, sB, -, -, -, -, -⟩ := advance_parts h
  obtain ⟨-, -, c2, -⟩ := collect_spec rows m
  obtain ⟨-, -, ends⟩ := c2 sQ
  have hQ : ∀ j < m.toNat, |val (collect rows m).lo j - val S.p j * selA R S.p j| ≤
        |val S.p j| * |selA R S.p j| / 2 ^ 51 + 1 / 2 ^ 1073 ∧
      |val (collect rows m).hi j - val S.p j * selA R S.p j| ≤
        |val S.p j| * |selA R S.p j| / 2 ^ 51 + 1 / 2 ^ 1073 := fun j hj => by
    obtain ⟨fp, bp⟩ := hpf j hj
    obtain ⟨fa, ba⟩ := afin j hj
    have hpa : |value S.p[j]!.toBits| * max |value a[j]!.toBits| |value a[j]!.toBits| ≤ 2 ^ 899 := by
      rw [max_self]
      unfold val at bp ba
      have := mul_le_mul bp ba (abs_nonneg _) (by norm_num)
      linarith
    obtain ⟨-, -, -, dl, dh⟩ := dotTerm_close fp fa fa hpa
    simp only [ite_self, max_self] at dl dh
    obtain ⟨el, eh⟩ := ends j hj
    rw [er j hj] at el eh
    have ea := aval j hj
    unfold val at ea ⊢
    rw [el, eh, ← ea]
    exact ⟨dl, dh⟩
  have Bd := (intervalDot_near (w := S.p) (lo := c) (hi := c) (by rw [hp]; omega) sB).2
  have Bmag : magnitude (vec S.p.size S.p) (vec S.p.size c) (vec S.p.size c) =
      ∑ i ∈ range m.toNat, |val S.p i| * |selB R S.p i| := by
    rw [magnitude_self]
    refine (fsum hp (fun i => |val S.p i| * |val c i|)).trans (sum_congr rfl fun i hi => ?_)
    rw [cval i (mem_range.mp hi)]
  have Bend : upperEnd (vec S.p.size S.p) (vec S.p.size c) (vec S.p.size c) =
      ∑ i ∈ range m.toNat, val S.p i * selB R S.p i := by
    rw [upperEnd_self]
    refine (fsum hp (fun i => val S.p i * val c i)).trans (sum_congr rfl fun i hi => ?_)
    rw [cval i (mem_range.mp hi)]
  rw [Bmag, Bend, hp] at Bd
  have hMb : ∀ j < m.toNat, 0 ≤ val (mags Y.lo Y.hi m) j ∧
      val (mags Y.lo Y.hi m) j ≤ max |val Y.lo j| |val Y.hi j| := fun j hj => by
    obtain ⟨f1, f2, le⟩ := hY j hj
    obtain ⟨-, g2, g3⟩ := mags_facts hj f1 f2 le (le_max_left _ _) (le_max_right _ _)
    exact ⟨g2, g3⟩
  have key := advance_close hm Msize h hQ Bd hMb
  exact key

end Library.Numerics.Interval.Crown
