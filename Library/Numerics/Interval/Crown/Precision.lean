module

public import Library.Numerics.Interval.Crown.Accept

@[expose] public section

/-!
The precision of `crownBound` on a network of one map, an affine map without tanh.  There the
backward pass is the single step `p' = mid (Wᵀ p)`, `d' = d + pᵀ b + Σⱼ eⱼ Mⱼ`, and the
concretization adds `Σⱼ max (p'ⱼ loⱼ, p'ⱼ hiⱼ)`.  Each interval sum of the interval dot product
and each row of the interval affine maps lies within `n 2^-49` times its magnitude of the exact
value, the affine forms' offset of the midpoint is at most three times the distance of the row's
ends from the exact coefficient, and each upward sum differs from the exact sum by at most `2^-51`
of its value, so that the upper end exceeds the largest value of the functional over the box by at
most `affErr` (`upper_near`).
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset
open scoped Matrix

set_option exponentiation.threshold 4096

/-- `advance` of status 0, in its steps. -/
theorem advance_parts {d : Float} {Q : IntervalVec} {B : Interval} {M : Array Float} {n : UInt64}
    (h : (advance d Q B M n).status = 0) :
    Q.status = 0 ∧ B.status = 0 ∧ allAccepted (offsets Q (mids Q n) n) n = true ∧
      (intervalDot (LeanExe.build n fun j => bound (offsets Q (mids Q n) n)[j.toNat]!) M M).status
        = 0 ∧
      (outAdd true d B.hi).status = 0 ∧
      (outAdd true (outAdd true d B.hi).value (intervalDot (LeanExe.build n fun j =>
        bound (offsets Q (mids Q n) n)[j.toNat]!) M M).hi).status = 0 ∧
      advance d Q B M n = ⟨0, (outAdd true (outAdd true d B.hi).value (intervalDot
        (LeanExe.build n fun j => bound (offsets Q (mids Q n) n)[j.toNat]!) M M).hi).value,
        mids Q n⟩ := by
  unfold advance at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4
  · simp only [Bool.and_eq_true, beq_iff_eq] at c1 c3
    have c4' := beq_iff_eq.mp c4
    exact ⟨c1.1, c1.2, c2, c3.1, c3.2, c4', advance_eq c1.1 c1.2 c2 c3.1 c3.2 c4'⟩
  all_goals simp at h

/-- A product with a selected end exceeds the larger product of a nearby coefficient by at most the
distance of the coefficients times the larger magnitude of the ends. -/
theorem sel_le (w c l u : ℝ) :
    w * (if 0 ≤ w then u else l) ≤ max (c * l) (c * u) + |w - c| * max |l| |u| := by
  have ml : |w - c| * |l| ≤ |w - c| * max |l| |u| :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  have mu : |w - c| * |u| ≤ |w - c| * max |l| |u| :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
  have al : (w - c) * l ≤ |w - c| * |l| := by rw [← abs_mul]; exact le_abs_self _
  have au : (w - c) * u ≤ |w - c| * |u| := by rw [← abs_mul]; exact le_abs_self _
  have x1 := le_max_left (c * l) (c * u)
  have x2 := le_max_right (c * l) (c * u)
  split
  · nlinarith
  · nlinarith

/-- `|q| ≤ Σᵢ |wᵢ| |pᵢ|` for the coefficient `q` of an input. -/
theorem inCoef_abs (W : Array Float) (ns : Array UInt64) (p : ℕ → ℝ) (j : ℕ) :
    |inCoef W ns p j| ≤ ∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |p i| := by
  unfold inCoef
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [abs_mul, mul_comm]

/-- The magnitudes of the functional's terms, by bias and by input. -/
theorem scale_split (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (p : ℕ → ℝ) :
    ∑ i ∈ range (dim ns 1), |p i| *
        (|bs b ns 0 i| + ∑ j ∈ range (dim ns 0), |wt W ns 0 i j| * max |val lo j| |val hi j|) =
      ∑ i ∈ range (dim ns 1), |p i| * |bs b ns 0 i| +
        ∑ j ∈ range (dim ns 0), (∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |p i|) *
          max |val lo j| |val hi j| := by
  simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- `affMax` of the negated functional is the negated `affMin`. -/
theorem affMax_neg (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d : ℝ)
    (p : ℕ → ℝ) :
    affMax W b ns lo hi (-d) (fun i => -p i) = -affMin W b ns lo hi d p := by
  have hq : ∀ j, inCoef W ns (fun i => -p i) j = -inCoef W ns p j := fun j => by
    simp only [inCoef, neg_mul, sum_neg_distrib]
  simp only [affMax, affMin, hq, neg_mul, sum_neg_distrib, max_neg_neg]
  ring

/-- `affErr` of the negated functional is `affErr`. -/
theorem affErr_neg (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d : ℝ)
    (p : ℕ → ℝ) : affErr W b ns lo hi (-d) (fun i => -p i) = affErr W b ns lo hi d p := by
  simp only [affErr, abs_neg]

/-- A sum over the indices of an array of size `n` as a sum over `range n`. -/
theorem fsum {a : Array Float} {n : ℕ} (ha : a.size = n) (f : ℕ → ℝ) :
    ∑ k : Fin a.size, f k = ∑ i ∈ range n, f i := by
  subst ha
  exact Fin.sum_univ_eq_sum_range f _

/-- The arithmetic of `upper_near`: the error terms of the steps, with `X = Σⱼ Dⱼ Mⱼ` the
distances of the coefficients times the magnitudes of the inputs. -/
theorem final_arith {dv Bh sv Ch tv C2h Uv PB SM UE A1 A2 G X Y Z N0 N1 : ℝ}
    (N00 : 0 ≤ N0) (hN0 : N0 ≤ 256) (N10 : 0 ≤ N1) (hN1 : N1 ≤ 256) (hA10 : 0 ≤ A1)
    (hA20 : 0 ≤ A2) (hG0 : 0 ≤ G) (hGb : G ≤ 4096) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z)
    (hX : X = N1 / 2 ^ 49 * A2 + N1 / 2 ^ 1071 * G) (hYb : Y ≤ 3 * X + 3 / 2 ^ 1071 * G)
    (hZb : Z ≤ A2 + X) (hUEb : UE ≤ SM + X) (hUEa : |UE| ≤ Z) (hPBa : |PB| ≤ A1)
    (Bd : |Bh - PB| ≤ N1 * (A1 / 2 ^ 49 + 1 / 2 ^ 1071))
    (Cd : |Ch - Y| ≤ N0 * (Y / 2 ^ 49 + 1 / 2 ^ 1071))
    (C2d : |C2h - UE| ≤ N0 * (Z / 2 ^ 49 + 1 / 2 ^ 1071))
    (ds : |sv - (dv + Bh)| ≤ |dv + Bh| / 2 ^ 51 + 1 / 2 ^ 1074)
    (dt : |tv - (sv + Ch)| ≤ |sv + Ch| / 2 ^ 51 + 1 / 2 ^ 1074)
    (dU : |Uv - (tv + C2h)| ≤ |tv + C2h| / 2 ^ 51 + 1 / 2 ^ 1074) :
    Uv ≤ dv + PB + SM + (N0 + N1 + 1) * (|dv| + (A1 + A2)) / 2 ^ 45 + 1 / 2 ^ 1000 := by
  have B1 := abs_le.mp Bd
  have C1 := abs_le.mp Cd
  have C2 := abs_le.mp C2d
  have s1 := abs_le.mp ds
  have t1 := abs_le.mp dt
  have U1 := abs_le.mp dU
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have a1 : |dv + Bh| ≤ |dv| + A1 + N1 * (A1 / 2 ^ 49 + 1 / 2 ^ 1071) := by
    have := abs_add_le dv Bh
    have := abs_sub_abs_le_abs_sub Bh PB
    linarith
  have a2 : |sv| ≤ |dv + Bh| + |dv + Bh| / 2 ^ 51 + 1 / 2 ^ 1074 := by
    have := abs_sub_abs_le_abs_sub sv (dv + Bh)
    linarith
  have a3 : |Ch| ≤ Y + N0 * (Y / 2 ^ 49 + 1 / 2 ^ 1071) := by
    rw [abs_le]; constructor <;> linarith
  have a4 := abs_add_le sv Ch
  have a5 : |tv| ≤ |sv + Ch| + |sv + Ch| / 2 ^ 51 + 1 / 2 ^ 1074 := by
    have := abs_sub_abs_le_abs_sub tv (sv + Ch)
    linarith
  have a6 : |C2h| ≤ Z + N0 * (Z / 2 ^ 49 + 1 / 2 ^ 1071) := by
    have := abs_sub_abs_le_abs_sub C2h UE
    linarith
  have a7 := abs_add_le tv C2h
  have p1 : N1 * A1 ≤ 256 * A1 := mul_le_mul_of_nonneg_right hN1 hA10
  have p2 : N0 * Y ≤ 256 * Y := mul_le_mul_of_nonneg_right hN0 hY0
  have p3 : N0 * Z ≤ N0 * A2 + N0 * X := by
    have := mul_le_mul_of_nonneg_left hZb N00
    linarith
  have p4 : N0 * X ≤ 256 * X := mul_le_mul_of_nonneg_right hN0 hX0
  have p5 : N1 * G ≤ 256 * 4096 := mul_le_mul hN1 hGb hG0 (by norm_num)
  have p6 : 0 ≤ N1 * G := mul_nonneg N10 hG0
  have p7 : 0 ≤ N1 * A2 := mul_nonneg N10 hA20
  have p8 : 0 ≤ N0 * A2 := mul_nonneg N00 hA20
  have p9 : 0 ≤ N1 * A1 := mul_nonneg N10 hA10
  have p10 : 0 ≤ N0 * |dv| := mul_nonneg N00 (abs_nonneg _)
  have p11 : 0 ≤ N1 * |dv| := mul_nonneg N10 (abs_nonneg _)
  have p12 : 0 ≤ N0 * A1 := mul_nonneg N00 hA10
  have p13 : 0 ≤ N0 * Y := mul_nonneg N00 hY0
  have p14 : 0 ≤ N0 * Z := mul_nonneg N00 hZ0
  have p15 : N1 * A2 ≤ 256 * A2 := mul_le_mul_of_nonneg_right hN1 hA20
  have hd0 := abs_nonneg dv
  rw [hX] at hYb hZb hUEb p4 p3 hX0
  linarith

/-- **The precision on one map.**  On a moderate network of one affine map, the upper bound is
accepted and exceeds the largest value of `d + p (W⁽⁰⁾ v + b⁽⁰⁾)` over the box by at most
`affErr`. -/
theorem upper_near {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float} {K : UInt64}
    {d : Float} {p : Array Float} (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16)
    (h2 : ns.size = 2) (hP : P.size = 0) (hp : p.size = dim ns 1)
    (hpf : ∀ i < dim ns 1, Finite p[i]!.toBits ∧ |val p i| ≤ 16) (fd : Finite d.toBits)
    (hd : |value d.toBits| ≤ 16) :
    (upper W b ns lo hi P K d p).status = 0 ∧
      value (upper W b ns lo hi P K d p).value.toBits ≤
        affMax W b ns lo hi (value d.toBits) (val p) +
          affErr W b ns lo hi (value d.toBits) (val p) := by
  have hD := hN.dims
  have hdep : depth ns = 1 := by unfold depth; omega
  have n0b : dim ns 0 ≤ 256 := hN.small 0
  have n1b : dim ns 1 ≤ 256 := hN.small 1
  obtain ⟨-, uP⟩ := upper_accepts (W := W) (b := b) (lo := lo) (hi := hi) (K := K) (d := d)
    (p := p) hN hbox (by omega) (by omega) (Or.inl hP) (by rw [hp, hdep])
    (fun i hi => hpf i (by rw [hdep] at hi; exact hi)) fd hd
  have hU0 := uP hP
  have hL : ns.size.toUInt64 - 1 = 1 := by rw [h2]; rfl
  have hloop : LeanExe.loop (ns.size.toUInt64 - 1) (⟨0, d, p⟩ : Back)
      (backStep W b ns lo hi P K (ns.size.toUInt64 - 1)) =
      backAffine W b ns lo hi (UInt64.ofNat 0) ⟨0, d, p⟩ := by
    rw [hL]
    have key := LeanExe.Dialect.loop_induction (n := 1) (init := (⟨0, d, p⟩ : Back))
      (f := backStep W b ns lo hi P K 1)
      (fun j S => j ≤ 1 ∧ (j = 0 → S = ⟨0, d, p⟩) ∧
        (j = 1 → S = backStep W b ns lo hi P K 1 (UInt64.ofNat 0) ⟨0, d, p⟩))
      ⟨by omega, fun _ => rfl, fun h => absurd h (by omega)⟩
      (fun j S hj ih => by
        have j0 : j = 0 := by have : j < 1 := hj; omega
        subst j0
        exact ⟨le_rfl, fun h => absurd h (by omega), fun _ => by rw [ih.2.1 rfl]⟩)
    rw [key.2.2 rfl]
    have hb : backStep W b ns lo hi P K 1 (UInt64.ofNat 0) ⟨0, d, p⟩ =
        backAffine W b ns lo hi (1 - 1 - UInt64.ofNat 0) ⟨0, d, p⟩ := by
      unfold backStep
      simp
    rw [hb]
    rfl
  have e0 : (UInt64.ofNat 0).toNat = 0 := rfl
  have e1 : (UInt64.ofNat 0 + 1).toNat = 1 := rfl
  set m0 := ns[0]! with hm0
  set m1 := ns[1]! with hm1
  set Wt := weightsT W ns (UInt64.ofNat 0) with hWt
  set bk := biases b ns (UInt64.ofNat 0) with hbk
  set Q := intervalMatVec Wt p p m0 m1 with hQ
  set B := intervalDot p bk bk with hB
  set M := mags lo hi m0 with hM
  have hba : backAffine W b ns lo hi (UInt64.ofNat 0) ⟨0, d, p⟩ = advance d Q B M m0 := by
    unfold backAffine
    rw [e0, e1]
    rfl
  set S := LeanExe.loop (ns.size.toUInt64 - 1) (⟨0, d, p⟩ : Back)
    (backStep W b ns lo hi P K (ns.size.toUInt64 - 1)) with hS
  have hSa : S = advance d Q B M m0 := by rw [hloop, hba]
  have hU : upper W b ns lo hi P K d p = if S.status == 0 then
      (if (intervalDot S.p lo hi).status == 0 && (outAdd true S.d (intervalDot S.p lo hi).hi).status == 0
        then ⟨0, (outAdd true S.d (intervalDot S.p lo hi).hi).value⟩ else ⟨1, 0.0⟩)
      else ⟨S.status, 0.0⟩ := rfl
  have hS0 : S.status = 0 := by
    by_contra hne
    rw [hU, ite_eq_right (by simpa using hne)] at hU0
    exact hne hU0
  rw [hU, ite_eq_left (by simpa using hS0)] at hU0 ⊢
  have hc : ((intervalDot S.p lo hi).status == 0 &&
      (outAdd true S.d (intervalDot S.p lo hi).hi).status == 0) = true := by
    by_contra hne
    rw [ite_eq_right hne] at hU0
    exact absurd hU0 (by decide)
  rw [ite_eq_left hc]
  refine ⟨rfl, ?_⟩
  show value (outAdd true S.d (intervalDot S.p lo hi).hi).value.toBits ≤ _
  rw [hSa] at hS0
  obtain ⟨sQ, sB, sD, sC, ss, st, eadv⟩ := advance_parts hS0
  rw [hSa, eadv] at hc
  rw [hSa, eadv]
  dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨sC2, sU⟩ := hc
  set p' := mids Q m0 with hp'
  set D := offsets Q p' m0 with hDd
  set e := LeanExe.build m0 fun j => bound D[j.toNat]! with he
  set C := intervalDot e M M with hC
  set s := outAdd true d B.hi with hs
  set t := outAdd true s.value C.hi with ht
  set C2 := intervalDot p' lo hi with hC2
  have hm0n : m0.toNat = dim ns 0 := rfl
  have hm1n : m1.toNat = dim ns 1 := rfl
  have d0 := hD.lt 0
  have d1 := hD.lt 1
  have hk0 : (0 : ℕ) < 1024 := by norm_num
  obtain ⟨hls, hhs, hbx⟩ := hbox
  -- the rows of `Wᵀ p`
  have hWts : Wt.size = dim ns 0 * dim ns 1 := weightsT_size hD hk0
  obtain ⟨-, -, -, finQ, memQ⟩ := intervalMatVec_sound (W := Wt) (lo := p) (hi := p) (m := m0)
    (n := m1) (by rw [hWts]; nlinarith) (by rw [hp]; omega) (by rw [hp]; omega) sQ
  have hq := memQ (vec m1.toNat p) ⟨le_refl _, le_refl _⟩
  have rowval : ∀ j (hj : j < dim ns 0), ∑ i : Fin (dim ns 1),
      mat (dim ns 0) (dim ns 1) Wt ⟨j, hj⟩ i * vec (dim ns 1) p i = inCoef W ns (val p) j :=
    fun j hj => by
      rw [Finset.sum_congr rfl (fun i _ => by rw [mat_weightsT hD hk0 ⟨j, hj⟩ i])]
      exact (fin_range_sum (fun i => wt W ns 0 i j * val p i)).trans
        (sum_congr rfl fun i _ => mul_comm _ _)
  have rowmag : ∀ j (hj : j < dim ns 0), magnitude (mat (dim ns 0) (dim ns 1) Wt ⟨j, hj⟩)
      (vec (dim ns 1) p) (vec (dim ns 1) p) =
        ∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i| := fun j hj => by
    rw [magnitude_self]
    rw [Finset.sum_congr rfl (fun i _ => by rw [mat_weightsT hD hk0 ⟨j, hj⟩ i])]
    exact fin_range_sum (fun i => |wt W ns 0 i j| * |val p i|)
  have qnear : ∀ j < dim ns 0, Finite Q.lo[j]!.toBits ∧ Finite Q.hi[j]!.toBits ∧
      val Q.lo j ≤ inCoef W ns (val p) j ∧ inCoef W ns (val p) j ≤ val Q.hi j ∧
      |val Q.lo j - inCoef W ns (val p) j| ≤ dim ns 1 *
        ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |val Q.hi j - inCoef W ns (val p) j| ≤ dim ns 1 *
        ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) :=
    fun j hj => by
      obtain ⟨dl, dh⟩ := intervalMatVec_near (W := Wt) (lo := p) (hi := p) (m := m0) (n := m1)
        (by rw [hWts]; nlinarith) (by rw [hp]; omega) (by rw [hp]; omega) (by rw [hm1n]; omega) sQ
        ⟨j, hj⟩
      have eL : affLower (mat (dim ns 0) (dim ns 1) Wt) 0 (vec (dim ns 1) p) (vec (dim ns 1) p)
          ⟨j, hj⟩ = inCoef W ns (val p) j := by
        rw [affLower_apply, Pi.zero_apply, add_zero, lowerEnd_self]
        exact rowval j hj
      have eU : affUpper (mat (dim ns 0) (dim ns 1) Wt) 0 (vec (dim ns 1) p) (vec (dim ns 1) p)
          ⟨j, hj⟩ = inCoef W ns (val p) j := by
        rw [affUpper_apply, Pi.zero_apply, add_zero, upperEnd_self]
        exact rowval j hj
      have ev : (mat (dim ns 0) (dim ns 1) Wt *ᵥ vec (dim ns 1) p) ⟨j, hj⟩ =
          inCoef W ns (val p) j := rowval j hj
      have dl' : |val Q.lo j - affLower (mat (dim ns 0) (dim ns 1) Wt) 0 (vec (dim ns 1) p)
          (vec (dim ns 1) p) ⟨j, hj⟩| ≤ dim ns 1 * (magnitude (mat (dim ns 0) (dim ns 1) Wt
            ⟨j, hj⟩) (vec (dim ns 1) p) (vec (dim ns 1) p) / 2 ^ 49 + 1 / 2 ^ 1071) := dl
      have dh' : |val Q.hi j - affUpper (mat (dim ns 0) (dim ns 1) Wt) 0 (vec (dim ns 1) p)
          (vec (dim ns 1) p) ⟨j, hj⟩| ≤ dim ns 1 * (magnitude (mat (dim ns 0) (dim ns 1) Wt
            ⟨j, hj⟩) (vec (dim ns 1) p) (vec (dim ns 1) p) / 2 ^ 49 + 1 / 2 ^ 1071) := dh
      rw [eL, rowmag j hj] at dl'
      rw [eU, rowmag j hj] at dh'
      have m1' := hq.1 ⟨j, hj⟩
      have m2' := hq.2 ⟨j, hj⟩
      have m1'' : val Q.lo j ≤ (mat (dim ns 0) (dim ns 1) Wt *ᵥ vec (dim ns 1) p) ⟨j, hj⟩ := m1'
      have m2'' : (mat (dim ns 0) (dim ns 1) Wt *ᵥ vec (dim ns 1) p) ⟨j, hj⟩ ≤ val Q.hi j := m2'
      rw [ev] at m1'' m2''
      exact ⟨(finQ j hj).1, (finQ j hj).2, m1'', m2'', dl', dh'⟩
  -- the constant `pᵀ b`
  have hbks : bk.size = dim ns 1 := biases_size hk0
  have hBv : Valid p bk bk := ⟨by rw [hbks, hp], by rw [hbks, hp], fun i hi => by
    rw [hp] at hi
    have fb := (hN.bs (k := 0) (by omega) hi).2.1
    have eb : bk[i]! = b[bOff ns 0 + i]! := biases_get hD hk0 hi
    exact ⟨(hpf i hi).1, by rw [eb]; exact fb, by rw [eb]; exact fb, le_rfl⟩⟩
  have Bmag : magnitude (vec p.size p) (vec p.size bk) (vec p.size bk) =
      ∑ i ∈ range (dim ns 1), |val p i| * |bs b ns 0 i| := by
    rw [magnitude_self]
    refine (fsum hp (fun i => |val p i| * |val bk i|)).trans (sum_congr rfl fun i hi => ?_)
    rw [biases_val hD hk0 (mem_range.mp hi)]
  have Bend : upperEnd (vec p.size p) (vec p.size bk) (vec p.size bk) =
      ∑ i ∈ range (dim ns 1), val p i * bs b ns 0 i := by
    rw [upperEnd_self]
    refine (fsum hp (fun i => val p i * val bk i)).trans (sum_congr rfl fun i hi => ?_)
    rw [biases_val hD hk0 (mem_range.mp hi)]
  have A1b : ∑ i ∈ range (dim ns 1), |val p i| * |bs b ns 0 i| ≤ 2 ^ 16 := by
    calc ∑ i ∈ range (dim ns 1), |val p i| * |bs b ns 0 i| ≤ ∑ _i ∈ range (dim ns 1), 16 * 16 :=
          sum_le_sum fun i hi => mul_le_mul (hpf i (mem_range.mp hi)).2
            (hN.bs (k := 0) (by omega) (mem_range.mp hi)).2.2 (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 16 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          have : (dim ns 1 : ℝ) ≤ 256 := by exact_mod_cast n1b
          nlinarith
  obtain ⟨-, -, Bdist⟩ := intervalDot_accepts (by rw [hp]; omega) hBv
    (by rw [Bmag]; linarith)
  rw [Bmag, Bend, hp] at Bdist
  have fBh : Finite B.hi.toBits := (Cells.add_step ss).2.1
  -- the midpoints and the offsets
  have midf : ∀ j < dim ns 0, Finite p'[j]!.toBits ∧ val Q.lo j ≤ val p' j ∧
      val p' j ≤ val Q.hi j := fun j hj => by
    obtain ⟨f1, f2, l1, l2, -, -⟩ := qnear j hj
    unfold val
    rw [hp', mids_get (by rw [hm0n]; exact hj)]
    exact mid_mem f1 f2 (by unfold val at l1 l2; linarith)
  have Dacc := allAccepted_iff.mp sD
  have efacts : ∀ j < dim ns 0, 0 ≤ val e j ∧ val e j ≤ 3 * (dim ns 1 *
      ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) +
        1 / 2 ^ 1071) ∧ Finite e[j]!.toBits := fun j hj => by
    have hs := Dacc j (by rw [hm0n]; exact hj)
    have eD : D[j]! = offset Q.lo[j]! Q.hi[j]! p'[j]! := offsets_get (by rw [hm0n]; exact hj)
    rw [eD] at hs
    obtain ⟨-, -, -, -, fb, hb⟩ := offset_sound hs
    obtain ⟨-, m1', m2'⟩ := midf j hj
    obtain ⟨-, -, -, -, dl, dh⟩ := qnear j hj
    have ee : e[j]! = bound D[j]! := by
      rw [he, LeanExe.Dialect.build_get (by rw [hm0n]; exact hj),
        ofNat_toNat ((show j < dim ns 0 from hj).trans (by omega))]
    have hD1 : (1 : ℝ) / 2 ^ 1071 ≤ dim ns 1 *
        ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) +
          1 / 2 ^ 1071 := by
      have : (0 : ℝ) ≤ dim ns 1 * ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) /
          2 ^ 49 + 1 / 2 ^ 1071) := by positivity
      linarith
    have b3 := bound_le_three hs m1' m2' (dl.trans (by linarith)) (dh.trans (by linarith)) hD1
    have h0 := hb (val Q.lo j) le_rfl (m1'.trans m2')
    unfold val at *
    rw [ee, eD]
    exact ⟨(abs_nonneg _).trans h0, b3, fb⟩
  -- the magnitudes of the inputs
  have Mfacts : ∀ j < dim ns 0, Finite M[j]!.toBits ∧ 0 ≤ val M j ∧
      val M j ≤ max |val lo j| |val hi j| := fun j hj => by
    obtain ⟨f1, f2, le, -, -⟩ := hbx j hj
    exact mags_facts (by rw [hm0n]; exact hj) f1 f2 le (le_max_left _ _) (le_max_right _ _)
  have mmb : ∀ j < dim ns 0, max |val lo j| |val hi j| ≤ 16 := fun j hj =>
    max_le (hbx j hj).2.2.2.1 (hbx j hj).2.2.2.2
  have magb : ∀ j < dim ns 0, ∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i| ≤ 2 ^ 16 :=
    fun j hj => by
      calc ∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|
          ≤ ∑ _i ∈ range (dim ns 1), 16 * 16 :=
            sum_le_sum fun i hi => mul_le_mul (hN.wt (k := 0) (by omega) (mem_range.mp hi) hj).2.2
              (hpf i (mem_range.mp hi)).2 (abs_nonneg _) (by norm_num)
        _ ≤ 2 ^ 16 := by
            rw [sum_const, card_range, nsmul_eq_mul]
            have : (dim ns 1 : ℝ) ≤ 256 := by exact_mod_cast n1b
            nlinarith
  have hN1 : (dim ns 1 : ℝ) ≤ 256 := by exact_mod_cast n1b
  have hN0 : (dim ns 0 : ℝ) ≤ 256 := by exact_mod_cast n0b
  have Dqb : ∀ j < dim ns 0, dim ns 1 *
      ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) ≤ 1 :=
    fun j hj => by
      have := magb j hj
      have h0 : (0 : ℝ) ≤ dim ns 1 := by positivity
      have : (∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071 ≤
          1 / 256 := by
        have : (∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 ≤ 2 ^ 16 / 2 ^ 49 :=
          div_le_div_of_nonneg_right this (by norm_num)
        have : (2 : ℝ) ^ 16 / 2 ^ 49 + 1 / 2 ^ 1071 ≤ 1 / 256 := by norm_num
        linarith
      nlinarith
  -- the rounding term `Σⱼ eⱼ Mⱼ`
  have esz : e.size = dim ns 0 := by rw [he, LeanExe.Dialect.build_size, hm0n]
  have Msz : M.size = dim ns 0 := by rw [hM, mags, LeanExe.Dialect.build_size, hm0n]
  have hCv : Valid e M M := ⟨by rw [Msz, esz], by rw [Msz, esz], fun j hj => by
    rw [esz] at hj
    exact ⟨(efacts j hj).2.2, (Mfacts j hj).1, (Mfacts j hj).1, le_rfl⟩⟩
  have Cmag : magnitude (vec e.size e) (vec e.size M) (vec e.size M) =
      ∑ j ∈ range (dim ns 0), val e j * val M j := by
    rw [magnitude_self]
    refine (fsum esz (fun j => |val e j| * |val M j|)).trans (sum_congr rfl fun j hj => ?_)
    rw [abs_of_nonneg (efacts j (mem_range.mp hj)).1, abs_of_nonneg (Mfacts j (mem_range.mp hj)).2.1]
  have Cend : upperEnd (vec e.size e) (vec e.size M) (vec e.size M) =
      ∑ j ∈ range (dim ns 0), val e j * val M j := by
    rw [upperEnd_self]
    exact fsum esz (fun j => val e j * val M j)
  have Yb : ∑ j ∈ range (dim ns 0), val e j * val M j ≤ 2 ^ 20 := by
    calc ∑ j ∈ range (dim ns 0), val e j * val M j ≤ ∑ _j ∈ range (dim ns 0), 6 * 16 :=
          sum_le_sum fun j hj => by
            have := Dqb j (mem_range.mp hj)
            have e2 := (efacts j (mem_range.mp hj)).2.1
            have : val e j ≤ 6 := by
              have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
              linarith
            exact mul_le_mul this ((Mfacts j (mem_range.mp hj)).2.2.trans (mmb j (mem_range.mp hj)))
              (Mfacts j (mem_range.mp hj)).2.1 (by norm_num)
      _ ≤ 2 ^ 20 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          nlinarith
  obtain ⟨-, -, Cdist⟩ := intervalDot_accepts (by rw [esz]; omega) hCv (by rw [Cmag]; linarith)
  rw [Cmag, Cend, esz] at Cdist
  -- the concretization
  have psz : p'.size = dim ns 0 := by rw [hp', mids_size, hm0n]
  have hC2v : Valid p' lo hi := ⟨by rw [hls, psz], by rw [hhs, psz], fun j hj => by
    rw [psz] at hj
    exact ⟨(midf j hj).1, (hbx j hj).1, (hbx j hj).2.1, (hbx j hj).2.2.1⟩⟩
  have C2mag : magnitude (vec p'.size p') (vec p'.size lo) (vec p'.size hi) =
      ∑ j ∈ range (dim ns 0), |val p' j| * max |val lo j| |val hi j| :=
    fsum psz (fun j => |val p' j| * max |val lo j| |val hi j|)
  have C2end : upperEnd (vec p'.size p') (vec p'.size lo) (vec p'.size hi) =
      ∑ j ∈ range (dim ns 0), val p' j * (if 0 ≤ val p' j then val hi j else val lo j) :=
    fsum psz (fun j => val p' j * (if 0 ≤ val p' j then val hi j else val lo j))
  have pq : ∀ j < dim ns 0, |val p' j - inCoef W ns (val p) j| ≤ dim ns 1 *
      ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) :=
    fun j hj => by
      obtain ⟨-, m1', m2'⟩ := midf j hj
      obtain ⟨-, -, -, -, dl, dh⟩ := qnear j hj
      exact abs_sub_le_of_mem m1' m2' dl dh
  have Zterm : ∀ j < dim ns 0, |val p' j| * max |val lo j| |val hi j| ≤
      ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) + dim ns 1 *
        ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071)) *
          max |val lo j| |val hi j| := fun j hj => by
    have h1 := pq j hj
    have h2 := inCoef_abs W ns (val p) j
    have : |val p' j| ≤ |inCoef W ns (val p) j| + |val p' j - inCoef W ns (val p) j| := by
      have := abs_add_le (inCoef W ns (val p) j) (val p' j - inCoef W ns (val p) j)
      simpa using this
    exact mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left (abs_nonneg _))
  have Zb : ∑ j ∈ range (dim ns 0), |val p' j| * max |val lo j| |val hi j| ≤ 2 ^ 30 := by
    calc ∑ j ∈ range (dim ns 0), |val p' j| * max |val lo j| |val hi j|
        ≤ ∑ _j ∈ range (dim ns 0), (2 ^ 16 + 1) * 16 := sum_le_sum fun j hj => by
          have hj' := mem_range.mp hj
          refine (Zterm j hj').trans (mul_le_mul ?_ (mmb j hj') (le_max_of_le_left (abs_nonneg _))
            (by norm_num))
          linarith [magb j hj', Dqb j hj']
      _ ≤ 2 ^ 30 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          nlinarith
  obtain ⟨-, -, C2dist⟩ := intervalDot_accepts (by rw [psz]; omega) hC2v (by rw [C2mag]; linarith)
  rw [C2mag, C2end, psz] at C2dist
  have C2abs := upperEnd_abs (vec p'.size p') (vec p'.size lo) (vec p'.size hi)
  rw [C2mag, C2end] at C2abs
  -- the sums as atoms
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ∑ i ∈ range (dim ns 1), |val p i| * |bs b ns 0 i| := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = ∑ j ∈ range (dim ns 0),
      (∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) * max |val lo j| |val hi j| :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ j ∈ range (dim ns 0), max |val lo j| |val hi j| := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ j ∈ range (dim ns 0), dim ns 1 *
      ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) *
        max |val lo j| |val hi j| := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ j ∈ range (dim ns 0), val e j * val M j := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ j ∈ range (dim ns 0), |val p' j| * max |val lo j| |val hi j| :=
    ⟨_, rfl⟩
  obtain ⟨UE, hUE⟩ : ∃ UE, UE = ∑ j ∈ range (dim ns 0),
      val p' j * (if 0 ≤ val p' j then val hi j else val lo j) := ⟨_, rfl⟩
  obtain ⟨SM, hSM⟩ : ∃ SM, SM = ∑ j ∈ range (dim ns 0),
      max (inCoef W ns (val p) j * val lo j) (inCoef W ns (val p) j * val hi j) := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ PB, PB = ∑ i ∈ range (dim ns 1), val p i * bs b ns 0 i := ⟨_, rfl⟩
  rw [← hA1, ← hPB] at Bdist
  rw [← hY] at Cdist
  rw [← hZ, ← hUE] at C2dist C2abs
  have hXe : X = dim ns 1 / 2 ^ 49 * A2 + dim ns 1 / 2 ^ 1071 * G := by
    rw [hX, hA2, hG, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have mm0 : ∀ j, 0 ≤ max |val lo j| |val hi j| := fun j => le_max_of_le_left (abs_nonneg _)
  have hYb : Y ≤ 3 * X + 3 / 2 ^ 1071 * G := by
    rw [hY, hX, hG, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have e1 := efacts j hj'
    have m1 := Mfacts j hj'
    calc val e j * val M j ≤ (3 * (dim ns 1 *
          ((∑ i ∈ range (dim ns 1), |wt W ns 0 i j| * |val p i|) / 2 ^ 49 + 1 / 2 ^ 1071) +
            1 / 2 ^ 1071)) * max |val lo j| |val hi j| :=
          mul_le_mul e1.2.1 m1.2.2 m1.2.1 (by positivity)
      _ = _ := by ring
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact sum_nonneg fun j hj => mul_nonneg (efacts j (mem_range.mp hj)).1
      (Mfacts j (mem_range.mp hj)).2.1
  have hZb : Z ≤ A2 + X := by
    rw [hZ, hA2, hX, ← sum_add_distrib]
    exact sum_le_sum fun j hj => (Zterm j (mem_range.mp hj)).trans (le_of_eq (by ring))
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (mm0 j)
  have hUEb : UE ≤ SM + X := by
    rw [hUE, hSM, hX, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have h1 := sel_le (val p' j) (inCoef W ns (val p) j) (val lo j) (val hi j)
    have h2 := mul_le_mul_of_nonneg_right (pq j (mem_range.mp hj)) (mm0 j)
    linarith
  have hA10 : 0 ≤ A1 := by rw [hA1]; exact sum_nonneg fun i _ => by positivity
  have hA20 : 0 ≤ A2 := by
    rw [hA2]; exact sum_nonneg fun j _ => mul_nonneg (sum_nonneg fun i _ => by positivity) (mm0 j)
  have hG0 : 0 ≤ G := by rw [hG]; exact sum_nonneg fun j _ => mm0 j
  have hGb : G ≤ 4096 := by
    rw [hG]
    calc ∑ j ∈ range (dim ns 0), max |val lo j| |val hi j| ≤ ∑ _j ∈ range (dim ns 0), (16 : ℝ) :=
          sum_le_sum fun j hj => mmb j (mem_range.mp hj)
      _ ≤ 4096 := by rw [sum_const, card_range, nsmul_eq_mul]; linarith
  have hPBa : |PB| ≤ A1 := by
    rw [hPB, hA1]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))
  -- the three upward sums
  obtain ⟨-, -, -, -, ds⟩ := Cells.add_step ss
  obtain ⟨-, -, -, -, dt⟩ := Cells.add_step st
  obtain ⟨-, -, -, -, dU⟩ := Cells.add_step sU
  -- the goal in the atoms
  unfold affMax affErr
  rw [scale_split, ← hA1, ← hA2, ← hSM, ← hPB]
  rw [← add_assoc]
  exact final_arith (by positivity) hN0 (by positivity) hN1 hA10 hA20 hG0 hGb hY0 hZ0 hXe hYb hZb
    hUEb C2abs hPBa Bdist Cdist C2dist ds dt dU

theorem affMax_congr {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} {d : ℝ}
    {p p' : ℕ → ℝ} (h : ∀ i < dim ns 1, p i = p' i) :
    affMax W b ns lo hi d p = affMax W b ns lo hi d p' := by
  have hq : ∀ j, inCoef W ns p j = inCoef W ns p' j := fun j =>
    sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
  unfold affMax
  rw [sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]]
  simp only [hq]

theorem affErr_congr {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} {d : ℝ}
    {p p' : ℕ → ℝ} (h : ∀ i < dim ns 1, p i = p' i) :
    affErr W b ns lo hi d p = affErr W b ns lo hi d p' := by
  unfold affErr
  rw [sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]]

/-- **The precision of `crownBound` on one map.**  Valid moderate input of a network of one map
gives status 0 with ends within `affErr` of the least and largest values of the functional over the
box. -/
theorem crownBound_near {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {d0 : Float} {p0 P : Array Float} {K : UInt64} (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hn : ns.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hp : p0.size < 2 ^ 64) (hPs : P.size < 2 ^ 64) (hV : ValidCrown W b ns lo hi d0 p0 P K)
    (hM : Moderate W b ns lo hi d0 p0) (h1 : depth ns = 1) :
    (crownBound W b ns lo hi d0 p0 P K).status = 0 ∧
      affMin W b ns lo hi (value d0.toBits) (val p0) -
          affErr W b ns lo hi (value d0.toBits) (val p0) ≤
        value (crownBound W b ns lo hi d0 p0 P K).lo.toBits ∧
      value (crownBound W b ns lo hi d0 p0 P K).hi.toBits ≤
        affMax W b ns lo hi (value d0.toBits) (val p0) +
          affErr W b ns lo hi (value d0.toBits) (val p0) := by
  obtain ⟨hN, hbox⟩ := moderate_facts hV hM
  have hv := (validCrown_iff hW hb hn hl hh hp hPs).mpr hV
  obtain ⟨c1, -, -, -, -, hps, hls, hhs, -, -, hpf, fd, hbx, hPc⟩ := hV
  obtain ⟨-, -, mp, md, -, -, -⟩ := hM
  have h2 : ns.size = 2 := by unfold depth at h1; omega
  have hP0 : P.size = 0 := by
    rcases hPc with h | ⟨h, -⟩
    · exact h
    · rw [h, h1]; rfl
  rw [h1] at hps
  obtain ⟨nsz, nf⟩ := negs_facts hp
  obtain ⟨fnd, vnd⟩ := neg_value fd
  have hD : Dims ns := hN.dims
  obtain ⟨u0, ub⟩ := upper_near (W := W) (b := b) (lo := lo) (hi := hi) (P := P) (K := K) (d := d0)
    (p := p0) hN hbox h2 hP0 hps (fun i hi => ⟨hpf i (by omega), mp i (by omega)⟩) fd md
  have nval : ∀ i < dim ns 1, val (negs p0) i = -val p0 i := fun i hi =>
    (nf i (by omega) (hpf i (by omega))).2
  obtain ⟨v0, vb⟩ := upper_near (W := W) (b := b) (lo := lo) (hi := hi) (P := P) (K := K)
    (d := -d0) (p := negs p0) hN hbox h2 hP0 (by rw [nsz, hps])
    (fun i hi => ⟨(nf i (by omega) (hpf i (by omega))).1,
      by rw [nval i hi, abs_neg]; exact mp i (by omega)⟩) fnd (by rw [vnd, abs_neg]; exact md)
  rw [vnd, affMax_congr nval, affErr_congr nval, affMax_neg, affErr_neg] at vb
  have hf2 : ∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ val lo j ≤ val hi j :=
    hbx
  obtain ⟨-, -, vfin⟩ := upper_sound (W := W) (b := b) (P := P) (K := K) (d := -d0) (p := negs p0)
    hD c1 hls hhs hf2 hPs (by rw [nsz, hps, h1])
    (fun i hi => by rw [h1] at hi; exact (nf i (by omega) (hpf i (by omega))).1) fnd
  obtain ⟨fv, -, -⟩ := vfin v0
  unfold crownBound
  rw [ite_eq_left hv]
  dsimp only
  rw [ite_eq_left (by simp [u0, v0])]
  refine ⟨rfl, ?_, ub⟩
  show _ ≤ value (-(upper W b ns lo hi P K (-d0) (negs p0)).value).toBits
  rw [(neg_value fv).2]
  linarith

end Library.Numerics.Interval.Crown
