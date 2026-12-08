module

public import Library.Numerics.Integration.Gauss.Program
public import Library.Numerics.Integration.Gauss.Spec
public import Library.Numerics.Integration.Midpoint
public import Library.Numerics.Integration.Poly

@[expose] public section

/-!
Soundness of the two-point Gauss–Legendre rule.  `gqI_contains` isolates `1/√3` between two
adjacent doubles by the sign of `P₂(t) = (3t² - 1)/2` at them, and `gaussNode_contains` encloses
the exact nodes.  `validGauss_iff` equates the program's check with `ValidGauss`,
`cellGauss_lower` and `gaussRemainder_lower` bound the rule's remainder from above, and
`average_contains` encloses the mean of the two nodes' values.  `gaussLegendre2_sound` follows the
proof of the panel integrator's `integrateMidpoint_sound`, with `gauss_mesh` in place of
`sample_mesh`.
-/

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open CodeLib.IEEE64 (value Finite)
open MeasureTheory Set

set_option exponentiation.threshold 4096

/-! ### The nodes -/

/-- **The isolation of the node.**  The doubles `0x3FE279A74590331C` and `0x3FE279A74590331D` lie on
each side of `1/√3`: `3 lo² < 1 < 3 hi²`, so `P₂(lo) < 0 < P₂(hi)`. -/
theorem gqI_contains : Contains gqI gq := by
  have hlo : (Float.ofBits 0x3FE279A74590331C).toBits = 0x3FE279A74590331C :=
    toBits_ofBits_of_finite (by decide)
  have hhi : (Float.ofBits 0x3FE279A74590331D).toBits = 0x3FE279A74590331D :=
    toBits_ofBits_of_finite (by decide)
  have slo : Wasm.IEEE64.scaledValue 0x3FE279A74590331C = 5200308914369308 * 2 ^ 1021 := by
    decide +kernel
  have shi : Wasm.IEEE64.scaledValue 0x3FE279A74590331D = 5200308914369309 * 2 ^ 1021 := by
    decide +kernel
  have vlo : value (0x3FE279A74590331C : UInt64) = 5200308914369308 / 2 ^ 53 := by
    simp only [value, slo]; push_cast; norm_num
  have vhi : value (0x3FE279A74590331D : UInt64) = 5200308914369309 / 2 ^ 53 := by
    simp only [value, shi]; push_cast; norm_num
  have flo : Finite (0x3FE279A74590331C : UInt64) := by
    unfold CodeLib.IEEE64.Finite; decide +kernel
  have fhi : Finite (0x3FE279A74590331D : UInt64) := by
    unfold CodeLib.IEEE64.Finite; decide +kernel
  have hq := gq_sq
  have h0 := gq_pos
  have p1 : ((5200308914369308 : ℝ) / 2 ^ 53) ^ 2 < 1 / 3 := by norm_num
  have p2 : 1 / 3 < ((5200308914369309 : ℝ) / 2 ^ 53) ^ 2 := by norm_num
  refine ⟨rfl, by rw [hlo]; exact flo, by rw [hhi]; exact fhi, ?_, ?_⟩
  · show value (Float.ofBits 0x3FE279A74590331C).toBits ≤ gq
    rw [hlo, vlo]
    nlinarith
  · show gq ≤ value (Float.ofBits 0x3FE279A74590331D).toBits
    rw [hhi, vhi]
    nlinarith

theorem encloses_half : Encloses (point 0.5) (1 / 2) := fun h => by
  have := (point_sound h).2
  rwa [half_value.2] at this

theorem encloses_word {x : Float} (fx : Finite x.toBits) : Encloses ⟨0, x, x⟩ (value x.toBits) :=
  fun _ => ⟨rfl, fx, fx, le_rfl, le_rfl⟩

/-- An accepted node enclosure contains the exact node: `n₁` for `s = false`, `n₂` for `s = true`. -/
theorem gaussNode_contains {x y : Float} (fx : Finite x.toBits) (fy : Finite y.toBits) (s : Bool)
    (h : (gaussNode x y s).status = 0) :
    Contains (gaussNode x y s)
      (if s then node2 (value x.toBits) (value y.toBits) else node1 (value x.toBits) (value y.toBits)) := by
  have ec := encloses_mul (encloses_add (encloses_word fx) (encloses_word fy)) encloses_half
  have ee := encloses_mul (encloses_mul (encloses_sub (encloses_word fy) (encloses_word fx))
    encloses_half) (fun _ => gqI_contains)
  cases s
  · have e : gaussNode x y false = sub (mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5))
        (mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI) := rfl
    rw [e] at h ⊢
    have := encloses_sub ec ee h
    simp only [Bool.false_eq_true, ite_false]
    unfold node1
    convert this using 1
    ring
  · have e : gaussNode x y true = add (mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5))
        (mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI) := rfl
    rw [e] at h ⊢
    have := encloses_add ec ee h
    simp only [ite_true]
    unfold node2
    convert this using 1
    ring

/-! ### The input check -/

theorem uint_toNat_succ {m : ℕ} (hm : m < 2 ^ 32) : (m.toUInt64 + 1).toNat = m + 1 := by
  rw [UInt64.toNat_add, toNat_toUInt64 (by omega)]
  simp
  omega

theorem uint_toNat_two_mul {m : ℕ} (hm : m < 2 ^ 32) : (2 * m.toUInt64).toNat = 2 * m := by
  rw [UInt64.toNat_mul, toNat_toUInt64 (by omega)]
  simp
  omega

theorem validGauss_iff {xs flo fhi m4 : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64) (h4 : m4.size < 2 ^ 64) :
    validGauss xs flo fhi m4 a b = true ↔ ValidGauss xs flo fhi m4 a b := by
  unfold validGauss ValidGauss
  simp only
  by_cases hs : (decide (m4.size.toUInt64 < 4294967296) && xs.size.toUInt64 == m4.size.toUInt64 + 1 &&
      flo.size.toUInt64 == 2 * m4.size.toUInt64 && fhi.size.toUInt64 == 2 * m4.size.toUInt64) = true
  · rw [ite_eq_left hs]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := hs
    have hn : m4.size < 2 ^ 32 := by
      have := UInt64.lt_iff_toNat_lt.mp c0
      rw [toNat_toUInt64 h4] at this
      exact this
    have e1 : xs.size = m4.size + 1 := by
      have := congrArg UInt64.toNat c1
      rwa [toNat_toUInt64 h1, uint_toNat_succ hn] at this
    have e2 : flo.size = 2 * m4.size := by
      have := congrArg UInt64.toNat c2
      rwa [toNat_toUInt64 h2, uint_toNat_two_mul hn] at this
    have e3 : fhi.size = 2 * m4.size := by
      have := congrArg UInt64.toNat c3
      rwa [toNat_toUInt64 h3, uint_toNat_two_mul hn] at this
    rw [Bool.and_eq_true, Bool.and_eq_true, validNodes_iff h1, LeanExe.Dialect.loop_and_iff,
      LeanExe.Dialect.loop_and_iff, uint_toNat_two_mul hn, toNat_toUInt64 h4]
    constructor
    · rintro ⟨⟨hN, hF⟩, hM⟩
      refine ⟨hn, e1, e2, e3, hN, fun j hj => ?_, fun i hi => ?_⟩
      · have := hF j hj
        rw [ofNat_toNat (by omega)] at this
        simp only [Bool.and_eq_true] at this
        obtain ⟨⟨f1, f2⟩, l⟩ := this
        rw [finite_iff] at f1 f2
        exact ⟨f1, f2, (float_le_of f1 f2).mp l⟩
      · have := hM i hi
        rw [ofNat_toNat (by omega)] at this
        simp only [Bool.and_eq_true] at this
        obtain ⟨f1, l⟩ := this
        rw [finite_iff] at f1
        have := (float_le_of zero_lit_value.1 f1).mp l
        rw [zero_lit_value.2] at this
        exact ⟨f1, this⟩
    · rintro ⟨-, -, -, -, hN, hF, hM⟩
      refine ⟨⟨hN, fun j hj => ?_⟩, fun i hi => ?_⟩
      · rw [ofNat_toNat (by omega)]
        obtain ⟨f1, f2, l⟩ := hF j hj
        simp only [Bool.and_eq_true]
        exact ⟨⟨(finite_iff _).mpr f1, (finite_iff _).mpr f2⟩, (float_le_of f1 f2).mpr l⟩
      · rw [ofNat_toNat (by omega)]
        obtain ⟨f1, l⟩ := hM i hi
        simp only [Bool.and_eq_true]
        refine ⟨(finite_iff _).mpr f1, (float_le_of zero_lit_value.1 f1).mpr ?_⟩
        rw [zero_lit_value.2]
        exact l
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hn, e1, e2, e3, -⟩
    apply hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [UInt64.lt_iff_toNat_lt, toNat_toUInt64 h4]; exact hn
    · apply UInt64.toNat_inj.mp; rw [toNat_toUInt64 h1, uint_toNat_succ hn, e1]
    · apply UInt64.toNat_inj.mp; rw [toNat_toUInt64 h2, uint_toNat_two_mul hn, e2]
    · apply UInt64.toNat_inj.mp; rw [toNat_toUInt64 h3, uint_toNat_two_mul hn, e3]

/-! ### The remainder -/

theorem c4320_value : Finite c4320.toBits ∧ 1 / 4320 ≤ value c4320.toBits := by
  have hb : c4320.toBits = 0x3F2E573AC901E574 := toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x3F2E573AC901E574 = 8540159293384052 * 2 ^ 1009 := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · rw [hb]; simp only [value, hs]; push_cast; norm_num

/-- The steps of `cellGauss` as opaque values. -/
theorem cellGauss_steps (x y m : Float) :
    ∃ d d2 d4 d5 p q : Checked, d = outSub true y x ∧ d2 = outMul true d.value d.value ∧
      d4 = outMul true d2.value d2.value ∧ d5 = outMul true d4.value d.value ∧
      p = outMul true m d5.value ∧ q = outMul true p.value c4320 ∧
      cellGauss x y m = if d.status == 0 && d2.status == 0 && d4.status == 0 && d5.status == 0 &&
          p.status == 0 && q.status == 0 then q
        else ⟨1, 0.0⟩ :=
  ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An accepted bound of a cell's remainder is finite and at least `m (y - x)⁵ / 4320` for
`x ≤ y` and `m ≥ 0`. -/
theorem cellGauss_lower {x y m : Float} (h : (cellGauss x y m).status = 0)
    (hxy : value x.toBits ≤ value y.toBits) (hm : 0 ≤ value m.toBits) :
    Finite (cellGauss x y m).value.toBits ∧
      value m.toBits * (value y.toBits - value x.toBits) ^ 5 / 4320 ≤
        value (cellGauss x y m).value.toBits := by
  obtain ⟨d, d2, d4, d5, p, q, e1, e2, e3, e4, e5, e6, ec⟩ := cellGauss_steps x y m
  rw [ec] at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    subst e1 e2 e3 e4 e5 e6
    have l1 := (outSub_up c1).2
    have l2 := (outMul_up c2).2
    have l3 := (outMul_up c3).2
    have l4 := (outMul_up c4).2
    have l5 := (outMul_up c5).2
    obtain ⟨f6, l6⟩ := outMul_up c6
    have hc := c4320_value.2
    refine ⟨f6, ?_⟩
    set s := value y.toBits - value x.toBits
    set D := value (outSub true y x).value.toBits
    set D2 := value (outMul true (outSub true y x).value (outSub true y x).value).value.toBits
    set D4 := value (outMul true (outMul true (outSub true y x).value (outSub true y x).value).value
      (outMul true (outSub true y x).value (outSub true y x).value).value).value.toBits
    set D5 := value (outMul true (outMul true (outMul true (outSub true y x).value
      (outSub true y x).value).value (outMul true (outSub true y x).value
      (outSub true y x).value).value).value (outSub true y x).value).value.toBits
    have s0 : 0 ≤ s := by simp only [s]; linarith
    have D0 : 0 ≤ D := s0.trans l1
    have a1 : s ^ 2 ≤ D2 := by nlinarith [mul_le_mul l1 l1 s0 D0]
    have a2 : s ^ 4 ≤ D4 := by nlinarith [mul_le_mul a1 a1 (by positivity) ((by positivity : (0:ℝ) ≤ s ^ 2).trans a1)]
    have a3 : s ^ 5 ≤ D5 := by
      nlinarith [mul_le_mul a2 l1 s0 ((by positivity : (0:ℝ) ≤ s ^ 4).trans a2)]
    have a4 : value m.toBits * s ^ 5 ≤ value (outMul true m (outMul true (outMul true (outMul true
        (outSub true y x).value (outSub true y x).value).value (outMul true (outSub true y x).value
        (outSub true y x).value).value).value (outSub true y x).value).value).value.toBits := by
      nlinarith [mul_le_mul_of_nonneg_left a3 hm]
    have p0 : 0 ≤ value m.toBits * s ^ 5 := mul_nonneg hm (by positivity)
    nlinarith
  · simp at h

/-- The finiteness, the order, and the bounds of the cells that valid input gives. -/
def GaussFacts (xs m4 : Array Float) (n : ℕ) : Prop :=
  ∀ i < n, Finite xs[i]!.toBits ∧ Finite xs[i + 1]!.toBits ∧ Finite m4[i]!.toBits ∧
    node xs i ≤ node xs (i + 1) ∧ 0 ≤ value m4[i]!.toBits

theorem gaussRemainder_eq (xs m4 : Array Float) (n : UInt64) :
    gaussRemainder xs m4 n = LeanExe.loop n (⟨0, 0.0⟩ : Checked) fun i s =>
      if s.status == 0 && (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).status == 0
      then outAdd true s.value (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).value
      else ⟨1, 0.0⟩ := rfl

/-- An accepted bound of the remainders is finite and at least `gaussRemainderReal`. -/
theorem gaussRemainder_lower {xs m4 : Array Float} {n : UInt64}
    (hc : GaussFacts xs m4 n.toNat) (h : (gaussRemainder xs m4 n).status = 0) :
    Finite (gaussRemainder xs m4 n).value.toBits ∧
      gaussRemainderReal xs m4 n.toNat ≤ value (gaussRemainder xs m4 n).value.toBits := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [gaussRemainder_eq] at h ⊢
  have key := LeanExe.Dialect.loop_induction (n := n) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      if s.status == 0 && (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).status == 0
      then outAdd true s.value (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).value
      else ⟨1, 0.0⟩)
    (fun k s => s.status = 0 → Finite s.value.toBits ∧
      gaussRemainderReal xs m4 k ≤ value s.value.toBits)
    (fun _ => ⟨zero_lit_value.1, by simp [gaussRemainderReal, zero_lit_value.2]⟩)
    (fun k s hk ih hs => by
      rw [ofNat_toNat (by omega), ofNat_succ_toNat (by omega)] at hs ⊢
      split_ifs at hs ⊢ with hcd
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcd
        obtain ⟨f0, l0⟩ := ih hcd.1
        obtain ⟨-, -, -, l1, l2⟩ := hc k hk
        obtain ⟨-, lq⟩ := cellGauss_lower hcd.2 l1 l2
        obtain ⟨fn, ln⟩ := outAdd_up hs
        refine ⟨fn, ?_⟩
        rw [gaussRemainderReal, Finset.sum_range_succ]
        exact le_trans (add_le_add l0 lq) ln
      · simp at hs)
  exact key h

/-! ### The averages -/

/-- An accepted average of `[l1, h1]` and `[l2, h2]` contains `(v1 + v2)/2` for `v1` and `v2` in
them. -/
theorem average_contains {l1 h1 l2 h2 : Float} (h : (average l1 h1 l2 h2).status = 0)
    (f1 : Finite l1.toBits) (g1 : Finite h1.toBits) (f2 : Finite l2.toBits) (g2 : Finite h2.toBits)
    {v1 v2 : ℝ} (hv1 : value l1.toBits ≤ v1 ∧ v1 ≤ value h1.toBits)
    (hv2 : value l2.toBits ≤ v2 ∧ v2 ≤ value h2.toBits) :
    Contains (average l1 h1 l2 h2) ((v1 + v2) / 2) := by
  have e : average l1 h1 l2 h2 = mul (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩) (point 0.5) := rfl
  rw [e] at h ⊢
  have a1 : Encloses (⟨0, l1, h1⟩ : Interval) v1 := fun _ => ⟨rfl, f1, g1, hv1.1, hv1.2⟩
  have a2 : Encloses (⟨0, l2, h2⟩ : Interval) v2 := fun _ => ⟨rfl, f2, g2, hv2.1, hv2.2⟩
  have := encloses_mul (encloses_add a1 a2) encloses_half h
  convert this using 1
  ring

/-- The averages' intervals of the cells. -/
abbrev avgCells (flo fhi : Array Float) (n : UInt64) : Array Interval :=
  LeanExe.build n fun i => cellAverage flo fhi i

abbrev avgLo (flo fhi : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (avgCells flo fhi n)[i.toNat]!.lo

abbrev avgHi (flo fhi : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (avgCells flo fhi n)[i.toNat]!.hi

theorem allAccepted_iff {cells : Array Interval} {n : UInt64} :
    allAccepted cells n = true ↔ ∀ i < n.toNat, cells[i]!.status = 0 := by
  unfold allAccepted
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [ofNat_toNat (by have := n.toNat_lt; simp at this; omega), beq_iff_eq]

theorem cell_index {i : ℕ} (hi : i < 2 ^ 32) :
    (2 * UInt64.ofNat i).toNat = 2 * i ∧ (2 * UInt64.ofNat i + 1).toNat = 2 * i + 1 := by
  constructor
  · rw [UInt64.toNat_mul, ofNat_toNat (by omega)]; simp; omega
  · rw [UInt64.toNat_add, UInt64.toNat_mul, ofNat_toNat (by omega)]; simp; omega

/-- On valid input with accepted averages, the averages' arrays are valid cells' intervals of the
mesh, and each contains the mean of any two values in the cell's two node intervals. -/
theorem avg_facts {xs flo fhi m4 : Array Float} {a b : Float} (h4 : m4.size < 2 ^ 64)
    (hV : ValidGauss xs flo fhi m4 a b)
    (hG : allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 = true) :
    ValidMesh xs (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64) a b ∧
      (avgLo flo fhi m4.size.toUInt64).size = m4.size ∧
      ∀ i < m4.size, ∀ v1 v2 : ℝ,
        (value flo[2 * i]!.toBits ≤ v1 ∧ v1 ≤ value fhi[2 * i]!.toBits) →
        (value flo[2 * i + 1]!.toBits ≤ v2 ∧ v2 ≤ value fhi[2 * i + 1]!.toBits) →
        value (avgLo flo fhi m4.size.toUInt64)[i]!.toBits ≤ (v1 + v2) / 2 ∧
          (v1 + v2) / 2 ≤ value (avgHi flo fhi m4.size.toUInt64)[i]!.toBits := by
  obtain ⟨hn, hxs, hfl, hfh, hN, hF, -⟩ := hV
  have hnn : m4.size.toUInt64.toNat = m4.size := toNat_toUInt64 h4
  have hs1 : (avgLo flo fhi m4.size.toUInt64).size = m4.size := by
    rw [avgLo, LeanExe.Dialect.build_size, hnn]
  have hs2 : (avgHi flo fhi m4.size.toUInt64).size = m4.size := by
    rw [avgHi, LeanExe.Dialect.build_size, hnn]
  have hacc := allAccepted_iff.mp hG
  rw [hnn] at hacc
  have hget : ∀ i < m4.size, (avgCells flo fhi m4.size.toUInt64)[i]! =
      average flo[2 * i]! fhi[2 * i]! flo[2 * i + 1]! fhi[2 * i + 1]! := fun i hi => by
    have hi' : i < m4.size.toUInt64.toNat := by rw [hnn]; exact hi
    rw [avgCells, LeanExe.Dialect.build_get hi', cellAverage, (cell_index (by omega)).1,
      (cell_index (by omega)).2]
  have hlh : ∀ i < m4.size, (avgLo flo fhi m4.size.toUInt64)[i]! =
      (avgCells flo fhi m4.size.toUInt64)[i]!.lo ∧
      (avgHi flo fhi m4.size.toUInt64)[i]! = (avgCells flo fhi m4.size.toUInt64)[i]!.hi :=
    fun i hi => by
      have hi' : i < m4.size.toUInt64.toNat := by rw [hnn]; exact hi
      have e1 : (avgLo flo fhi m4.size.toUInt64)[i]! =
          (avgCells flo fhi m4.size.toUInt64)[(UInt64.ofNat i).toNat]!.lo :=
        LeanExe.Dialect.build_get hi'
      have e2 : (avgHi flo fhi m4.size.toUInt64)[i]! =
          (avgCells flo fhi m4.size.toUInt64)[(UInt64.ofNat i).toNat]!.hi :=
        LeanExe.Dialect.build_get hi'
      rw [e1, e2, ofNat_toNat (by omega)]
      exact ⟨rfl, rfl⟩
  have hc : ∀ i < m4.size, ∀ v1 v2 : ℝ,
      (value flo[2 * i]!.toBits ≤ v1 ∧ v1 ≤ value fhi[2 * i]!.toBits) →
      (value flo[2 * i + 1]!.toBits ≤ v2 ∧ v2 ≤ value fhi[2 * i + 1]!.toBits) →
      Contains (avgCells flo fhi m4.size.toUInt64)[i]! ((v1 + v2) / 2) := fun i hi v1 v2 h1 h2 => by
    have s := hacc i hi
    rw [hget i hi] at s ⊢
    obtain ⟨f1, g1, -⟩ := hF (2 * i) (by omega)
    obtain ⟨f2, g2, -⟩ := hF (2 * i + 1) (by omega)
    exact average_contains s f1 g1 f2 g2 h1 h2
  refine ⟨⟨by rw [hs1]; exact hxs, by rw [hs1, hs2], hN, fun i hi => ?_⟩, hs1,
    fun i hi v1 v2 h1 h2 => ?_⟩
  · rw [hs1] at hi
    obtain ⟨f1, g1, l1⟩ := hF (2 * i) (by omega)
    obtain ⟨f2, g2, l2⟩ := hF (2 * i + 1) (by omega)
    obtain ⟨-, a1, a2, a3, a4⟩ := hc i hi _ _ ⟨le_rfl, l1⟩ ⟨le_rfl, l2⟩
    obtain ⟨e1, e2⟩ := hlh i hi
    rw [e1, e2]
    exact ⟨a1, a2, a3.trans a4⟩
  · obtain ⟨-, -, -, a3, a4⟩ := hc i hi v1 v2 h1 h2
    obtain ⟨e1, e2⟩ := hlh i hi
    rw [e1, e2]
    exact ⟨a3, a4⟩

/-! ### The rule -/

theorem gaussLegendre2_eq (xs flo fhi m4 : Array Float) (a b : Float) :
    gaussLegendre2 xs flo fhi m4 a b =
      if validGauss xs flo fhi m4 a b then
        if widthsOk xs m4.size.toUInt64 &&
            allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 &&
            (gaussRemainder xs m4 m4.size.toUInt64).status == 0 then
          weightedSum (widthLo xs m4.size.toUInt64) (widthHi xs m4.size.toUInt64)
            (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64)
            (gaussRemainder xs m4 m4.size.toUInt64).value
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

theorem gaussFacts_of_valid {xs flo fhi m4 : Array Float} {a b : Float}
    (hV : ValidGauss xs flo fhi m4 a b) : GaussFacts xs m4 m4.size := fun i hi => by
  obtain ⟨-, hxs, -, -, hN, -, hM⟩ := hV
  exact ⟨hN.2.2.2.1 i (by omega), hN.2.2.2.1 (i + 1) (by omega), (hM i hi).1,
    hN.2.2.2.2.2.2 i (by omega), (hM i hi).2⟩

theorem gaussRemainderReal_nonneg {xs flo fhi m4 : Array Float} {a b : Float}
    (hV : ValidGauss xs flo fhi m4 a b) : 0 ≤ gaussRemainderReal xs m4 m4.size := by
  have hf := gaussFacts_of_valid hV
  refine Finset.sum_nonneg fun i hi => ?_
  obtain ⟨-, -, -, l, m⟩ := hf i (Finset.mem_range.mp hi)
  have : 0 ≤ width xs i := by unfold width; linarith
  positivity

/-- On valid input with accepted widths, averages, and remainder, `gaussLegendre2` is the weighted
sum of the widths and the averages with the remainder's upper end, that sum's input is valid, and
the remainder's upper end is at least `gaussRemainderReal`. -/
theorem gaussLegendre2_of_valid {xs flo fhi m4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : m4.size < 2 ^ 64) (hv : validGauss xs flo fhi m4 a b = true)
    (hw : widthsOk xs m4.size.toUInt64 = true)
    (hG : allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 = true)
    (hr : (gaussRemainder xs m4 m4.size.toUInt64).status = 0) :
    let R := gaussRemainder xs m4 m4.size.toUInt64
    gaussLegendre2 xs flo fhi m4 a b =
        weightedSum (widthLo xs m4.size.toUInt64) (widthHi xs m4.size.toUInt64)
          (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64) R.value ∧
      ValidSum (widthLo xs m4.size.toUInt64) (widthHi xs m4.size.toUInt64)
          (avgLo flo fhi m4.size.toUInt64) (avgHi flo fhi m4.size.toUInt64) R.value ∧
      gaussRemainderReal xs m4 m4.size ≤ value R.value.toBits ∧
      (∀ j < m4.size, value (widthLo xs m4.size.toUInt64)[j]!.toBits ≤ width xs j ∧
        width xs j ≤ value (widthHi xs m4.size.toUInt64)[j]!.toBits) := by
  intro R
  have hV := (validGauss_iff h1 h2 h3 h4).mp hv
  obtain ⟨hM, hs1, -⟩ := avg_facts h4 hV hG
  have hs : (avgLo flo fhi m4.size.toUInt64).size < 2 ^ 64 := by rw [hs1]; exact h4
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h4] at hw'
  rw [← hs1] at hw'
  obtain ⟨⟨e1, e2, e3, -, -, hall⟩, hwb⟩ := widths_valid hs hM hw'
  have hu : (avgLo flo fhi m4.size.toUInt64).size.toUInt64 = m4.size.toUInt64 := by rw [hs1]
  rw [hu] at e1 e2 e3 hall hwb
  rw [hs1] at hwb
  have hc := gaussRemainder_lower (n := m4.size.toUInt64)
    (by rw [toNat_toUInt64 h4]; exact gaussFacts_of_valid hV) hr
  rw [toNat_toUInt64 h4] at hc
  have hR := gaussRemainderReal_nonneg hV
  refine ⟨?_, ⟨e1, e2, e3, hc.1, hR.trans hc.2, hall⟩, hc.2, hwb⟩
  rw [gaussLegendre2_eq, ite_eq_left hv, ite_eq_left (by rw [hw, hG, hr]; rfl)]

/-- An accepted result comes from valid input with accepted widths, averages, and remainder. -/
theorem gaussLegendre2_accepted {xs flo fhi m4 : Array Float} {a b : Float}
    (h : (gaussLegendre2 xs flo fhi m4 a b).status = 0) :
    validGauss xs flo fhi m4 a b = true ∧ widthsOk xs m4.size.toUInt64 = true ∧
      allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 = true ∧
      (gaussRemainder xs m4 m4.size.toUInt64).status = 0 := by
  cases hv : validGauss xs flo fhi m4 a b
  · rw [gaussLegendre2_eq, hv] at h; simp at h
  · by_cases hc : (widthsOk xs m4.size.toUInt64 &&
        allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 &&
        (gaussRemainder xs m4 m4.size.toUInt64).status == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩
    · rw [gaussLegendre2_eq, hv, ite_eq_right hc] at h; simp at h

/-- The status of `gaussLegendre2` is 0, 1, or 3, and it is 3 exactly for input that is not
`ValidGauss`. -/
theorem gaussLegendre2_status {xs flo fhi m4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : m4.size < 2 ^ 64) :
    let res := gaussLegendre2 xs flo fhi m4 a b
    (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
      (res.status = 3 ↔ ¬ValidGauss xs flo fhi m4 a b) := by
  dsimp only
  rw [← validGauss_iff h1 h2 h3 h4]
  cases hv : validGauss xs flo fhi m4 a b
  · rw [gaussLegendre2_eq, hv]; simp
  · by_cases hc : (widthsOk xs m4.size.toUInt64 &&
        allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 &&
        (gaussRemainder xs m4 m4.size.toUInt64).status == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨e, hVS, -⟩ := gaussLegendre2_of_valid h1 h2 h3 h4 hv hc.1.1 hc.1.2 hc.2
      rw [e]
      have hV := (validGauss_iff h1 h2 h3 h4).mp hv
      have hs1 := (avg_facts h4 hV hc.1.2).2.1
      have q1 : (widthLo xs m4.size.toUInt64).size < 2 ^ 64 := by
        rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4
      have q2 : (widthHi xs m4.size.toUInt64).size < 2 ^ 64 := by
        rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4
      have q3 : (avgLo flo fhi m4.size.toUInt64).size < 2 ^ 64 := by rw [hs1]; exact h4
      have q4 : (avgHi flo fhi m4.size.toUInt64).size < 2 ^ 64 := by
        rw [avgHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4
      obtain ⟨hs, h3s⟩ := weightedSum_status (widthLo xs m4.size.toUInt64)
        (widthHi xs m4.size.toUInt64) (avgLo flo fhi m4.size.toUInt64)
        (avgHi flo fhi m4.size.toUInt64) (gaussRemainder xs m4 m4.size.toUInt64).value
      have hvs := (validSum_iff q1 q2 q3 q4).mpr hVS
      simp only [not_true_eq_false, iff_false]
      rcases hs with h | h | h
      · exact ⟨.inl h, by rw [h]; decide⟩
      · exact ⟨.inr (.inl h), by rw [h]; decide⟩
      · exact absurd (h3s.mp h) (by rw [hvs]; decide)
    · rw [gaussLegendre2_eq, hv, ite_eq_right hc]; simp

/-- **Soundness of the rule.**  An accepted result comes from valid input and contains the
integral over `[a, b]` of every `f` that meets `GaussBounds`. -/
theorem gaussLegendre2_sound {xs flo fhi m4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : m4.size < 2 ^ 64) (h : (gaussLegendre2 xs flo fhi m4 a b).status = 0) :
    ValidGauss xs flo fhi m4 a b ∧
      ∀ f : ℝ → ℝ, GaussBounds f xs flo fhi m4 →
        Contains (gaussLegendre2 xs flo fhi m4 a b)
          (∫ t in (value a.toBits)..(value b.toBits), f t) := by
  obtain ⟨hv, hw, hG, hr⟩ := gaussLegendre2_accepted h
  have hV := (validGauss_iff h1 h2 h3 h4).mp hv
  obtain ⟨e, -, hRm, hwb⟩ := gaussLegendre2_of_valid h1 h2 h3 h4 hv hw hG hr
  obtain ⟨-, hs1, havg⟩ := avg_facts h4 hV hG
  refine ⟨hV, fun f hb => ?_⟩
  have hs : (widthLo xs m4.size.toUInt64).size = m4.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h4]
  have q2 : (widthHi xs m4.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4
  have q4 : (avgHi flo fhi m4.size.toUInt64).size < 2 ^ 64 := by
    rw [avgHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4
  rw [e] at h ⊢
  obtain ⟨-, hc⟩ := weightedSum_sound (by rw [hs]; exact h4) q2 (by rw [hs1]; exact h4) q4 h
  obtain ⟨-, hxs, -, -, hN, hF, hM⟩ := hV
  have hmono : ∀ i < m4.size, node xs i ≤ node xs (i + 1) := fun i hi =>
    hN.2.2.2.2.2.2 i (by omega)
  have h0 : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hNb : node xs m4.size = value b.toBits := by
    rw [← hN.2.2.2.2.2.1, hxs]; rfl
  obtain ⟨-, y1, y2, hy, hI⟩ := gauss_mesh (f := f) (x := node xs) (n := m4.size)
    (lo1 := fun i => value flo[2 * i]!.toBits) (hi1 := fun i => value fhi[2 * i]!.toBits)
    (lo2 := fun i => value flo[2 * i + 1]!.toBits) (hi2 := fun i => value fhi[2 * i + 1]!.toBits)
    (M := fun i => value m4[i]!.toBits) hmono (fun i hi => (hM i hi).2)
    (fun i hi => ⟨(hF (2 * i) (by omega)).2.2, (hF (2 * i + 1) (by omega)).2.2⟩) hb
  rw [h0, hNb] at hI
  have hj : ∀ j : Fin (widthLo xs m4.size.toUInt64).size, j.val < m4.size := fun j =>
    lt_of_lt_of_eq j.isLt hs
  refine hc (fun j => width xs j.val) ⟨fun j => (hwb j.val (hj j)).1,
    fun j => (hwb j.val (hj j)).2⟩ (fun j => (y1 j.val + y2 j.val) / 2)
    ⟨fun j => (havg j.val (hj j) _ _ (hy j.val (hj j)).1 (hy j.val (hj j)).2).1,
      fun j => (havg j.val (hj j) _ _ (hy j.val (hj j)).1 (hy j.val (hj j)).2).2⟩ _ ?_
  have hdot : (fun j : Fin (widthLo xs m4.size.toUInt64).size => width xs j.val) ⬝ᵥ
      (fun j => (y1 j.val + y2 j.val) / 2) =
        ∑ i ∈ Finset.range m4.size, width xs i * ((y1 i + y2 i) / 2) := by
    simp only [dotProduct]
    rw [Fin.sum_univ_eq_sum_range (fun i => width xs i * ((y1 i + y2 i) / 2)), hs]
  rw [hdot]
  exact hI.trans hRm

/-- The ends of an accepted result are finite and ordered. -/
theorem gaussLegendre2_ends {xs flo fhi m4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : m4.size < 2 ^ 64) (h : (gaussLegendre2 xs flo fhi m4 a b).status = 0) :
    Finite (gaussLegendre2 xs flo fhi m4 a b).lo.toBits ∧
      Finite (gaussLegendre2 xs flo fhi m4 a b).hi.toBits ∧
      value (gaussLegendre2 xs flo fhi m4 a b).lo.toBits ≤
        value (gaussLegendre2 xs flo fhi m4 a b).hi.toBits := by
  obtain ⟨hv, hw, hG, hr⟩ := gaussLegendre2_accepted h
  obtain ⟨e, -, -, -⟩ := gaussLegendre2_of_valid h1 h2 h3 h4 hv hw hG hr
  have hs1 := (avg_facts h4 ((validGauss_iff h1 h2 h3 h4).mp hv) hG).2.1
  rw [e] at h ⊢
  obtain ⟨f1, f2, l, -, -⟩ := weightedSum_ends
    (by rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4)
    (by rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4)
    (by rw [hs1]; exact h4)
    (by rw [avgHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4) h
  exact ⟨f1, f2, l⟩

end Library.Numerics.Integration.Gauss
