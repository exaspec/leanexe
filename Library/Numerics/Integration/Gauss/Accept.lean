module

public import Library.Numerics.Integration.Gauss.Poly
public import Library.Numerics.Integration.Fourier.Accept

@[expose] public section

/-!
Acceptance of the two-point rule.  For valid input of fewer than `2^29` cells with `|a|`, `|b|`, and
every bound `m4[i]` at most `2^100` and every node interval at most `2^400` in magnitude, the
widths, the averages, the remainder, and the weighted sum are accepted.  The averages follow from
the polynomial library's `add_bounded` and `mul_bounded`, each step of a cell's remainder from
`outMul_up_bounded` and the Fourier coefficient family's `outSub_bounded`, the remainder's sum from
an induction with `outAdd_bounded`, and the sum from the quadrature contractions'
`weightedSum_accepts` with the panel integrator's `widths_mag_le`.
-/

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.Polynomial.Rounding
open Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open Library.Numerics.Integration.Fourier (outSub_bounded outAdd_bounded stepBound)
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-- An upward product of finite values at most `W` and `B` in magnitude is accepted and bounded
when the rounded product stays below `2^900`. -/
theorem outMul_up_bounded {p q : Float} {W B : ℝ} (fp : Finite p.toBits) (fq : Finite q.toBits)
    (bp : |value p.toBits| ≤ W) (bq : |value q.toBits| ≤ B) (h : (1 + u) * (W * B) + η < 2 ^ 900) :
    (outMul true p q).status = 0 ∧ Finite (outMul true p q).value.toBits ∧
      |value (outMul true p q).value.toBits| ≤ ((1 + u) * (W * B) + η) * (1 + 1 / 2 ^ 52) +
        1 / 2 ^ 1074 := by
  have hu := u_nonneg
  have hη := η_nonneg
  have hW : 0 ≤ W := (abs_nonneg _).trans bp
  have hB : 0 ≤ B := (abs_nonneg _).trans bq
  have hpq : |value p.toBits * value q.toBits| ≤ W * B := by
    rw [abs_mul]; exact mul_le_mul bp bq (abs_nonneg _) hW
  have hT : |value p.toBits * value q.toBits| < 2 ^ 1024 - 2 ^ 970 := by
    have : (1 + u) * (W * B) ≥ W * B := by nlinarith [mul_nonneg hW hB]
    linarith [show (2 : ℝ) ^ 900 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopMul.mul_real_top _ _ fp fq hT
  have hm : |value (Wasm.IEEE64.mul p.toBits q.toBits)| ≤ (1 + u) * (W * B) + η := by
    have := abs_sub_abs_le_abs_sub (value (Wasm.IEEE64.mul p.toBits q.toBits))
      (value p.toBits * value q.toBits)
    have := mul_le_mul_of_nonneg_left hpq hu
    simp only [u, η] at *
    linarith
  obtain ⟨fn, bn⟩ := neighbor_bound true fm hm h
  have o := outMul_outward true p q
  have hs : (outMul true p q).status = 0 := o.1.mpr ⟨⟨fp, fq⟩, fm, fn⟩
  have ev := (o.2 hs).1
  exact ⟨hs, by rw [ev]; exact fn, by rw [ev]; exact bn⟩

/-- An accepted average of intervals at most `2^400` in magnitude is accepted and at most `2^402`
in magnitude. -/
theorem average_bounded {l1 h1 l2 h2 : Float} (f1 : Finite l1.toBits) (g1 : Finite h1.toBits)
    (f2 : Finite l2.toBits) (g2 : Finite h2.toBits) (b1 : |value l1.toBits| ≤ 2 ^ 400)
    (c1 : |value h1.toBits| ≤ 2 ^ 400) (b2 : |value l2.toBits| ≤ 2 ^ 400)
    (c2 : |value h2.toBits| ≤ 2 ^ 400) : Bounded (average l1 h1 l2 h2) (2 ^ 402) := by
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have s := add_bounded (P := ⟨0, l1, h1⟩) (Q := ⟨0, l2, h2⟩) ⟨rfl, f1, g1, b1, c1⟩
    ⟨rfl, f2, g2, b2, c2⟩ (by rw [hu]; norm_num)
  have s' := s.mono (B' := 2 ^ 402) (by rw [hu]; norm_num)
  have hh : Bounded (point 0.5) (1 / 2) := by
    have := point_bounded half_value.1
    rwa [half_value.2, abs_of_pos (by norm_num)] at this
  exact (mul_bounded s' hh (by rw [hu, hη]; norm_num)).mono (by rw [hu, hη]; norm_num)

theorem c4320_le_one : |value c4320.toBits| ≤ 1 := by
  have hb : c4320.toBits = 0x3F2E573AC901E574 := toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x3F2E573AC901E574 = 8540159293384052 * 2 ^ 1009 := by
    decide +kernel
  rw [hb]; simp only [value, hs]; push_cast; rw [abs_le]; constructor <;> norm_num

/-- A cell's remainder bound for ends at most `2^100` and `0 ≤ m ≤ 2^100` is accepted and at most
`2^616` in magnitude. -/
theorem cellGauss_accepts {x y m : Float} (fx : Finite x.toBits) (fy : Finite y.toBits)
    (fm : Finite m.toBits) (bx : |value x.toBits| ≤ 2 ^ 100) (by' : |value y.toBits| ≤ 2 ^ 100)
    (bm : |value m.toBits| ≤ 2 ^ 100) :
    (cellGauss x y m).status = 0 ∧ Finite (cellGauss x y m).value.toBits ∧
      |value (cellGauss x y m).value.toBits| ≤ 2 ^ 616 := by
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  obtain ⟨s1, f1, b1⟩ := outSub_bounded true fy fx by' bx (by rw [hu]; norm_num)
  have b1' : |value (outSub true y x).value.toBits| ≤ 2 ^ 102 :=
    b1.trans (by simp only [stepBound]; rw [hu]; norm_num)
  obtain ⟨s2, f2, b2⟩ := outMul_up_bounded f1 f1 b1' b1' (by rw [hu, hη]; norm_num)
  have b2' := b2.trans (show _ ≤ (2 : ℝ) ^ 205 by rw [hu, hη]; norm_num)
  obtain ⟨s3, f3, b3⟩ := outMul_up_bounded f2 f2 b2' b2' (by rw [hu, hη]; norm_num)
  have b3' := b3.trans (show _ ≤ (2 : ℝ) ^ 411 by rw [hu, hη]; norm_num)
  obtain ⟨s4, f4, b4⟩ := outMul_up_bounded f3 f1 b3' b1' (by rw [hu, hη]; norm_num)
  have b4' := b4.trans (show _ ≤ (2 : ℝ) ^ 514 by rw [hu, hη]; norm_num)
  obtain ⟨s5, f5, b5⟩ := outMul_up_bounded fm f4 bm b4' (by rw [hu, hη]; norm_num)
  have b5' := b5.trans (show _ ≤ (2 : ℝ) ^ 615 by rw [hu, hη]; norm_num)
  obtain ⟨s6, f6, b6⟩ := outMul_up_bounded f5 c4320_value.1 b5' c4320_le_one
    (by rw [hu, hη]; norm_num)
  have b6' := b6.trans (show _ ≤ (2 : ℝ) ^ 616 by rw [hu, hη]; norm_num)
  obtain ⟨d, d2, d4, d5, p, q, e1, e2, e3, e4, e5, e6, ec⟩ := cellGauss_steps x y m
  subst e1 e2 e3 e4 e5 e6
  rw [ec, ite_eq_left (by simp only [s1, s2, s3, s4, s5, s6, beq_self_eq_true, Bool.and_self])]
  exact ⟨s6, f6, b6'⟩

/-- The remainder's bound over `n ≤ 2^29` cells whose ends are at most `2^100` and whose bounds are
at most `2^100` is accepted and at most `n 2^617`. -/
theorem gaussRemainder_accepts {xs m4 : Array Float} {n : UInt64} (hn : n.toNat ≤ 2 ^ 29)
    (hc : ∀ i < n.toNat, Finite xs[i]!.toBits ∧ Finite xs[i + 1]!.toBits ∧ Finite m4[i]!.toBits ∧
      |value xs[i]!.toBits| ≤ 2 ^ 100 ∧ |value xs[i + 1]!.toBits| ≤ 2 ^ 100 ∧
      |value m4[i]!.toBits| ≤ 2 ^ 100) :
    (gaussRemainder xs m4 n).status = 0 ∧
      |value (gaussRemainder xs m4 n).value.toBits| ≤ n.toNat * 2 ^ 617 := by
  have hn64 : n.toNat < 2 ^ 64 := n.toNat_lt
  have hu : u = 1 / 2 ^ 53 := u_eq
  rw [gaussRemainder_eq]
  have key := LeanExe.Dialect.loop_induction (n := n) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      if s.status == 0 && (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).status == 0
      then outAdd true s.value (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).value
      else ⟨1, 0.0⟩)
    (fun k s => s.status = 0 ∧ Finite s.value.toBits ∧ |value s.value.toBits| ≤ k * 2 ^ 617)
    ⟨rfl, zero_lit_value.1, by simp [zero_lit_value.2]⟩
    (fun k s hk ih => by
      rw [ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]
      obtain ⟨s0, f0, b0⟩ := ih
      obtain ⟨fx, fy, fm, bx, by', bm⟩ := hc k hk
      obtain ⟨q0, fq, qb⟩ := cellGauss_accepts fx fy fm bx by' bm
      have hk' : (k : ℝ) + 1 ≤ 2 ^ 29 := by exact_mod_cast (show k + 1 ≤ 2 ^ 29 by omega)
      have hA : (k : ℝ) * 2 ^ 617 ≤ 2 ^ 646 := by nlinarith
      obtain ⟨a0, af, ab⟩ := outAdd_bounded true f0 fq b0 qb
        (by rw [hu]; nlinarith)
      simp only [s0, q0, beq_self_eq_true, Bool.and_self, ite_true]
      refine ⟨a0, af, ab.trans ?_⟩
      simp only [stepBound]
      push_cast
      rw [hu]
      nlinarith)
  obtain ⟨s0, -, b0⟩ := key
  exact ⟨s0, b0⟩

/-- **Acceptance of the rule.**  Valid input of fewer than `2^29` cells with `a`, `b`, and every
bound `m4[i]` at most `2^100` in magnitude and every node interval at most `2^400` in magnitude is
accepted. -/
theorem gaussLegendre2_accepts {xs flo fhi m4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (hn : m4.size < 2 ^ 29) (hV : ValidGauss xs flo fhi m4 a b)
    (ha : |value a.toBits| ≤ 2 ^ 100) (hb : |value b.toBits| ≤ 2 ^ 100)
    (hm : ∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100)
    (hf : ∀ j < 2 * m4.size, |value flo[j]!.toBits| ≤ 2 ^ 400 ∧ |value fhi[j]!.toBits| ≤ 2 ^ 400) :
    (gaussLegendre2 xs flo fhi m4 a b).status = 0 := by
  have h4 : m4.size < 2 ^ 64 := hn.trans (by norm_num)
  have hnn : m4.size.toUInt64.toNat = m4.size := toNat_toUInt64 h4
  have hv := (validGauss_iff h1 h2 h3 h4).mpr hV
  obtain ⟨hn32, hxs, hfl, hfh, hN, hF, hM⟩ := hV
  -- the widths
  have hM' : ValidMesh xs m4 m4 a b := ⟨hxs, rfl, hN, fun i hi =>
    ⟨(hM i hi).1, (hM i hi).1, le_rfl⟩⟩
  have hab := abs_le.mp ha
  have hbb := abs_le.mp hb
  have hw' := widths_accept hM' (by linarith)
  have hw : widthsOk xs m4.size.toUInt64 = true :=
    widthsOk_iff.mpr (by rw [hnn]; exact hw')
  -- the averages
  have hget : ∀ i < m4.size, (avgCells flo fhi m4.size.toUInt64)[i]! =
      average flo[2 * i]! fhi[2 * i]! flo[2 * i + 1]! fhi[2 * i + 1]! := fun i hi => by
    have hi' : i < m4.size.toUInt64.toNat := by rw [hnn]; exact hi
    rw [avgCells, LeanExe.Dialect.build_get hi', cellAverage, (cell_index (by omega)).1,
      (cell_index (by omega)).2]
  have hbd : ∀ i < m4.size, Bounded (avgCells flo fhi m4.size.toUInt64)[i]! (2 ^ 402) :=
    fun i hi => by
      rw [hget i hi]
      obtain ⟨f1, g1, -⟩ := hF (2 * i) (by omega)
      obtain ⟨f2, g2, -⟩ := hF (2 * i + 1) (by omega)
      exact average_bounded f1 g1 f2 g2 (hf _ (by omega)).1 (hf _ (by omega)).2
        (hf _ (by omega)).1 (hf _ (by omega)).2
  have hG : allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 = true :=
    allAccepted_iff.mpr fun i hi => by rw [hnn] at hi; exact (hbd i hi).1
  -- the remainder
  have hnodes := nodes_bounded hM' ha hb
  obtain ⟨r0, rb⟩ := gaussRemainder_accepts (xs := xs) (m4 := m4) (n := m4.size.toUInt64)
    (by rw [hnn]; omega) fun i hi => by
      rw [hnn] at hi
      exact ⟨hN.2.2.2.1 i (by omega), hN.2.2.2.1 (i + 1) (by omega), (hM i hi).1,
        hnodes i hi.le, hnodes (i + 1) hi, abs_le.mpr ⟨by linarith [(hM i hi).2], hm i hi⟩⟩
  rw [hnn] at rb
  -- the sum
  obtain ⟨e, hVS, -, -⟩ := gaussLegendre2_of_valid h1 h2 h3 h4 hv hw hG r0
  obtain ⟨hMa, hs1, -⟩ := avg_facts h4 ((validGauss_iff h1 h2 h3 h4).mp hv) hG
  rw [e]
  have hs : (widthLo xs m4.size.toUInt64).size = m4.size := by
    rw [widthLo, LeanExe.Dialect.build_size, hnn]
  refine weightedSum_accepts (by rw [hs]; exact hn) hVS ?_
  have hu : (avgLo flo fhi m4.size.toUInt64).size.toUInt64 = m4.size.toUInt64 := by rw [hs1]
  have hwa : ∀ k < (avgLo flo fhi m4.size.toUInt64).size,
      (cellWidth xs[k]! xs[k + 1]!).status = 0 := fun k hk => hw' k (by rw [hs1] at hk; exact hk)
  have hMag := widths_mag_le (by rw [hs1]; exact h4) hMa hwa
  rw [hu] at hMag

  have hS0 := panelMag_nonneg hMa
  have hZ0 := valueMag_nonneg (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64)
  have hmax : ∀ i ∈ Finset.range (avgLo flo fhi m4.size.toUInt64).size,
      max |value (avgLo flo fhi m4.size.toUInt64)[i]!.toBits|
        |value (avgHi flo fhi m4.size.toUInt64)[i]!.toBits| ≤ 2 ^ 402 := fun i hi => by
    rw [Finset.mem_range, hs1] at hi
    have hi' : i < m4.size.toUInt64.toNat := by rw [hnn]; exact hi
    have e1 : (avgLo flo fhi m4.size.toUInt64)[i]! =
        (avgCells flo fhi m4.size.toUInt64)[(UInt64.ofNat i).toNat]!.lo :=
      LeanExe.Dialect.build_get hi'
    have e2 : (avgHi flo fhi m4.size.toUInt64)[i]! =
        (avgCells flo fhi m4.size.toUInt64)[(UInt64.ofNat i).toNat]!.hi :=
      LeanExe.Dialect.build_get hi'
    rw [e1, e2, ofNat_toNat (by omega)]
    exact max_le (hbd i hi).2.2.2.1 (hbd i hi).2.2.2.2
  have hS : panelMag xs (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64) ≤
      2 ^ 101 * 2 ^ 402 := by
    unfold panelMag
    have hw0 : ∀ i ∈ Finset.range (avgLo flo fhi m4.size.toUInt64).size, 0 ≤ width xs i :=
      fun i hi => width_nonneg hMa (Finset.mem_range.mp hi)
    calc _ ≤ ∑ i ∈ Finset.range (avgLo flo fhi m4.size.toUInt64).size, width xs i * 2 ^ 402 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hw0 i hi)
      _ = (∑ i ∈ Finset.range (avgLo flo fhi m4.size.toUInt64).size, width xs i) * 2 ^ 402 := by
          rw [Finset.sum_mul]
      _ ≤ 2 ^ 101 * 2 ^ 402 := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          rw [hs1]
          simp only [width]
          rw [Finset.sum_range_sub (fun i => node xs i)]
          have := hnodes m4.size le_rfl
          have := hnodes 0 (Nat.zero_le _)
          have := abs_le.mp (hnodes m4.size le_rfl)
          have := abs_le.mp (hnodes 0 (Nat.zero_le _))
          linarith
  have hZ : valueMag (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64) ≤
      2 ^ 29 * 2 ^ 402 := by
    unfold valueMag
    calc _ ≤ ∑ _i ∈ Finset.range (avgLo flo fhi m4.size.toUInt64).size, (2 : ℝ) ^ 402 :=
          Finset.sum_le_sum hmax
      _ = (avgLo flo fhi m4.size.toUInt64).size * 2 ^ 402 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 ^ 29 * 2 ^ 402 := by
          rw [hs1]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (by norm_num)
  have hR : value (gaussRemainder xs m4 m4.size.toUInt64).value.toBits ≤ 2 ^ 29 * 2 ^ 617 := by
    have := (abs_le.mp rb).2
    have : (m4.size : ℝ) * 2 ^ 617 ≤ 2 ^ 29 * 2 ^ 617 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (by norm_num)
    linarith
  have : (2 : ℝ) ^ 101 * 2 ^ 402 + (2 ^ 101 * 2 ^ 402 / 2 ^ 51 + 2 ^ 29 * 2 ^ 402 / 2 ^ 1074) +
      2 ^ 29 * 2 ^ 617 ≤ 2 ^ 898 := by norm_num
  have : panelMag xs (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64) / 2 ^ 51 ≤
      2 ^ 101 * 2 ^ 402 / 2 ^ 51 := div_le_div_of_nonneg_right hS (by norm_num)
  have : valueMag (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64) / 2 ^ 1074 ≤
      2 ^ 29 * 2 ^ 402 / 2 ^ 1074 := div_le_div_of_nonneg_right hZ (by norm_num)
  linarith

/-! ### The polynomial form -/

theorem gqI_bounded : Bounded gqI 1 := by
  have hlo : (Float.ofBits 0x3FE279A74590331C).toBits = 0x3FE279A74590331C :=
    toBits_ofBits_of_finite (by decide)
  have hhi : (Float.ofBits 0x3FE279A74590331D).toBits = 0x3FE279A74590331D :=
    toBits_ofBits_of_finite (by decide)
  have slo : Wasm.IEEE64.scaledValue 0x3FE279A74590331C = 5200308914369308 * 2 ^ 1021 := by
    decide +kernel
  have shi : Wasm.IEEE64.scaledValue 0x3FE279A74590331D = 5200308914369309 * 2 ^ 1021 := by
    decide +kernel
  obtain ⟨-, f1, f2, -, -⟩ := gqI_contains
  refine ⟨rfl, f1, f2, ?_, ?_⟩
  · show |value (Float.ofBits 0x3FE279A74590331C).toBits| ≤ 1
    rw [hlo]; simp only [value, slo]; push_cast; rw [abs_le]; constructor <;> norm_num
  · show |value (Float.ofBits 0x3FE279A74590331D).toBits| ≤ 1
    rw [hhi]; simp only [value, shi]; push_cast; rw [abs_le]; constructor <;> norm_num

/-- A node enclosure of a cell whose ends are at most `B` in magnitude, for `1 ≤ B ≤ 2^100`, is
accepted and at most `16 B` in magnitude. -/
theorem gaussNode_bounded {x y : Float} {B : ℝ} (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ 100)
    (fx : Finite x.toBits) (fy : Finite y.toBits) (bx : |value x.toBits| ≤ B)
    (by' : |value y.toBits| ≤ B) (s : Bool) : Bounded (gaussNode x y s) (16 * B) := by
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have X : Bounded ⟨0, x, x⟩ B := ⟨rfl, fx, fx, bx, bx⟩
  have Y : Bounded ⟨0, y, y⟩ B := ⟨rfl, fy, fy, by', by'⟩
  have hh : Bounded (point 0.5) (1 / 2) := by
    have := point_bounded half_value.1
    rwa [half_value.2, abs_of_pos (by norm_num)] at this
  have c1 := (add_bounded X Y (by rw [hu]; nlinarith)).mono (B' := 4 * B)
    (by rw [hu]; nlinarith)
  have c := (mul_bounded c1 hh (by rw [hu, hη]; nlinarith)).mono (B' := 4 * B)
    (by rw [hu, hη]; nlinarith)
  have e1 := (sub_bounded Y X (by rw [hu]; nlinarith)).mono (B' := 4 * B)
    (by rw [hu]; nlinarith)
  have e2 := (mul_bounded e1 hh (by rw [hu, hη]; nlinarith)).mono (B' := 4 * B)
    (by rw [hu, hη]; nlinarith)
  have e := (mul_bounded e2 gqI_bounded (by rw [hu, hη]; nlinarith)).mono (B' := 8 * B)
    (by rw [hu, hη]; nlinarith)
  cases s
  · exact (sub_bounded c e (by rw [hu]; nlinarith)).mono (by rw [hu]; nlinarith)
  · exact (add_bounded c e (by rw [hu]; nlinarith)).mono (by rw [hu]; nlinarith)

/-- The points of a mesh of `[a, b]` with `|a|, |b| ≤ B` are at most `B` in magnitude. -/
theorem nodes_within {xs flo fhi : Array Float} {a b : Float} {B : ℝ}
    (hM : ValidMesh xs flo fhi a b) (ha : |value a.toBits| ≤ B) (hb : |value b.toBits| ≤ B) :
    ∀ i ≤ flo.size, |node xs i| ≤ B := by
  obtain ⟨hxs, -, hN, -⟩ := hM
  have hmono : ∀ i < flo.size, node xs i ≤ node xs (i + 1) := fun i hi =>
    hN.2.2.2.2.2.2 i (by omega)
  have h0 : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hNb : node xs flo.size = value b.toBits := by
    rw [← hN.2.2.2.2.2.1, hxs]; rfl
  intro i hi
  have l1 := seq_mono hmono (Nat.zero_le i) hi
  have l2 := seq_mono hmono hi le_rfl
  rw [h0] at l1
  rw [hNb] at l2
  have := abs_le.mp ha
  have := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem polyNodes_get {c xs : Array Float} {n : UInt64} {i : ℕ} (hn : n.toNat < 2 ^ 32)
    (hi : i < n.toNat) (s : Bool) :
    (polyNodes c xs n)[2 * i + if s then 1 else 0]! = hornerI c (gaussNode xs[i]! xs[i + 1]! s) ∧
      (polyNodesLo c xs n)[2 * i + if s then 1 else 0]! =
        (polyNodes c xs n)[2 * i + if s then 1 else 0]!.lo ∧
      (polyNodesHi c xs n)[2 * i + if s then 1 else 0]! =
        (polyNodes c xs n)[2 * i + if s then 1 else 0]!.hi := by
  have hm : (2 * n).toNat = 2 * n.toNat := by
    rw [UInt64.toNat_mul]; simp; omega
  have hj : 2 * i + (if s then 1 else 0) < (2 * n).toNat := by rw [hm]; split_ifs <;> omega
  obtain ⟨d1, d2, d3⟩ := node_index (i := i) (by omega) s
  have hjn : (UInt64.ofNat (2 * i + if s then 1 else 0)).toNat = 2 * i + if s then 1 else 0 :=
    ofNat_toNat (by rw [hm] at hj; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [polyNodes, LeanExe.Dialect.build_get hj, d1, d2, d3]
  · rw [polyNodesLo, LeanExe.Dialect.build_get hj, hjn]
  · rw [polyNodesHi, LeanExe.Dialect.build_get hj, hjn]

/-- **Acceptance of the polynomial form.**  Valid input of fewer than `2^29` cells with `|a|` and
`|b|` at most `B` for some `1 ≤ B ≤ 2^100`, every `m4[i]` at most `2^100`, and coefficients with
`(1 + 2^-51)^(2d) Σᵢ (|cᵢ| + 2^-1072) (16 B)^i ≤ 2^399`, for the degree `d = c.size - 1`, is
accepted. -/
theorem gaussPolynomial_accepts {c xs m4 : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hc : c.size < 2 ^ 64) (hn : m4.size < 2 ^ 29) (hV : ValidGaussPoly c xs m4 a b) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ 100) (ha : |value a.toBits| ≤ B) (hb : |value b.toBits| ≤ B)
    (hm : ∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100)
    (hT : (1 + 1 / 2 ^ 51) ^ (2 * degree c) * raisedSum c (16 * B) ≤ 2 ^ 399) :
    (gaussPolynomial c xs m4 a b).status = 0 := by
  have h4 : m4.size < 2 ^ 64 := hn.trans (by norm_num)
  have hv := (validGaussPoly_iff h1 hc h4).mpr hV
  obtain ⟨hn32, hxs, hN, hC, hM⟩ := hV
  have hnn : m4.size.toUInt64.toNat = m4.size := toNat_toUInt64 h4
  have hM' : ValidMesh xs m4 m4 a b := ⟨hxs, rfl, hN, fun i hi =>
    ⟨(hM i hi).1, (hM i hi).1, le_rfl⟩⟩
  have hnodes := nodes_within hM' ha hb
  have ha' : ∀ w ∈ c, Finite w.toBits := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hw
    have := hC k hk
    rwa [getElem!_pos c k hk] at this
  have hpos : (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ (2 * degree c) := by positivity
  -- each value interval is accepted and at most 2^400
  have hval : ∀ i < m4.size, ∀ s : Bool,
      Bounded (hornerI c (gaussNode xs[i]! xs[i + 1]! s)) (2 ^ 400) := fun i hi s => by
    have hX := gaussNode_bounded hB1 hB (hN.2.2.2.1 i (by omega)) (hN.2.2.2.1 (i + 1) (by omega))
      (hnodes i hi.le) (hnodes (i + 1) hi) s
    obtain ⟨sX, fl, fh, bl, bh⟩ := hX
    have hw : max 1 (max |value (gaussNode xs[i]! xs[i + 1]! s).lo.toBits|
        |value (gaussNode xs[i]! xs[i + 1]! s).hi.toBits|) ≤ 16 * B :=
      max_le (by linarith) (max_le bl bh)
    have hr := raisedSum_mono c (by positivity) hw
    have hT' := mul_le_mul_of_nonneg_left hr hpos
    exact (hornerI_bounded c _ hc sX fl fh ha' (by linarith)).mono (by linarith)
  have hacc : allAccepted (polyNodes c xs m4.size.toUInt64) (2 * m4.size.toUInt64) = true := by
    refine allAccepted_iff.mpr fun j hj => ?_
    rw [uint_toNat_two_mul hn32] at hj
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have := (polyNodes_get (c := c) (xs := xs) (i := i) (by rw [hnn]; exact hn32)
        (by rw [hnn]; omega) false).1
      simp only [Bool.false_eq_true, ite_false, add_zero] at this
      rw [this]; exact (hval i (by omega) false).1
    · have := (polyNodes_get (c := c) (xs := xs) (i := i) (by rw [hnn]; exact hn32)
        (by rw [hnn]; omega) true).1
      simp only [ite_true] at this
      rw [this]; exact (hval i (by omega) true).1
  have hVG := polyNodes_ends hc ⟨hn32, hxs, hN, hC, hM⟩ hacc
  obtain ⟨s1, s2, -⟩ := polyNodes_facts hc ⟨hn32, hxs, hN, hC, hM⟩ hacc
  rw [gaussPolynomial_eq, ite_eq_left hv, ite_eq_left hacc]
  refine gaussLegendre2_accepts h1 (by rw [s1]; omega) (by rw [s2]; omega) hn hVG
    (ha.trans hB) (hb.trans hB) hm fun j hj => ?_
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · obtain ⟨e0, e1, e2⟩ := polyNodes_get (c := c) (xs := xs) (n := m4.size.toUInt64) (i := i)
      (by rw [hnn]; exact hn32) (by rw [hnn]; omega) false
    simp only [Bool.false_eq_true, ite_false, add_zero] at e0 e1 e2
    rw [e1, e2, e0]
    exact ⟨(hval i (by omega) false).2.2.2.1, (hval i (by omega) false).2.2.2.2⟩
  · obtain ⟨e0, e1, e2⟩ := polyNodes_get (c := c) (xs := xs) (n := m4.size.toUInt64) (i := i)
      (by rw [hnn]; exact hn32) (by rw [hnn]; omega) true
    simp only [ite_true] at e0 e1 e2
    rw [e1, e2, e0]
    exact ⟨(hval i (by omega) true).2.2.2.1, (hval i (by omega) true).2.2.2.2⟩

end Library.Numerics.Integration.Gauss
