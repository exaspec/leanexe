module

public import Library.Numerics.LinearAlgebra.Interval.Proof
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
Acceptance of the interval dot product and the distance of its ends from the exact ends.  A
product rounded and moved one step outward lies within `|p| 2^-51 + 2^-1073` of the exact product
`p` (`outMul_close`), and a sum within `|s| 2^-51 + 2^-1074` of the exact sum (`outAdd_close`),
when `|p|` or `|s|` is at most `2^899`: the rounding errors of `F64TopMul.mul_real_top` and
`F64TopPack.add_real_relative_top` and the outward step of `Polynomial.nextUp_dist` and
`Polynomial.nextDown_dist` add up to these bounds, and `Polynomial.neighbors_finite` states that
the step is finite.  After `k` terms the loop's ends lie within `k (S_k 2^-49 + 2^-1071)` of the
exact partial ends, where `S_k = Σ_{i<k} |wᵢ| max(|lᵢ|, |uᵢ|)`, as long as `k ≤ 2^29` and the
whole sum `S_n` is at most `2^898` (`step_arith`, `dotLoop_close`).
-/

namespace Library.Numerics.LinearAlgebra.Interval

open Library.Numerics.Bounds Library.Numerics.Interval
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

theorem unitRoundoff_eq : CodeLib.IEEE64.unitRoundoff64 = 1 / 2 ^ 53 :=
  Library.Numerics.Polynomial.Rounding.u_eq

theorem underflow_eq : CodeLib.IEEE64.multiplicationUnderflowEpsilon = 1 / 2 ^ 1075 :=
  Library.Numerics.Polynomial.Rounding.η_eq

/-! ### One outward-rounded operation -/

/-- An outward step from a finite word below `2^900` in magnitude is finite and moves the value by
at most `|w| 2^-52 + 2^-1074`. -/
theorem neighbor_close (up : Bool) {w : UInt64} (hw : Finite w) (h : |value w| < 2 ^ 900) :
    Finite (F64Outward.neighbor up w) ∧
      |value (F64Outward.neighbor up w) - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := by
  obtain ⟨fu, fd⟩ := Library.Numerics.Polynomial.neighbors_finite hw h
  cases up
  · exact ⟨fd, Library.Numerics.Polynomial.nextDown_dist hw⟩
  · exact ⟨fu, Library.Numerics.Polynomial.nextUp_dist hw⟩

/-- A product of finite floats at most `2^899` in magnitude, rounded and moved one step outward,
is accepted, finite, and within `|p| 2^-51 + 2^-1073` of the exact product `p`. -/
theorem outMul_close (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits * value b.toBits| ≤ 2 ^ 899) :
    (outMul up a b).status = 0 ∧ Finite (outMul up a b).value.toBits ∧
      |value (outMul up a b).value.toBits - value a.toBits * value b.toBits| ≤
        |value a.toBits * value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  set p := value a.toBits * value b.toBits
  have hT : |p| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 899 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopMul.mul_real_top _ _ fa fb hT
  rw [unitRoundoff_eq, underflow_eq] at em
  set q := value (Wasm.IEEE64.mul a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |p| + 1 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub q p
    linarith
  have hp0 := abs_nonneg p
  obtain ⟨fn, dn⟩ := neighbor_close up fm (by linarith)
  have o := outMul_outward up a b
  have hs : (outMul up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.mul a.toBits b.toBits))) q p
  linarith

/-- A sum of finite floats at most `2^899` in magnitude, rounded and moved one step outward, is
accepted, finite, and within `|s| 2^-51 + 2^-1074` of the exact sum `s`. -/
theorem outAdd_close (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits + value b.toBits| ≤ 2 ^ 899) :
    (outAdd up a b).status = 0 ∧ Finite (outAdd up a b).value.toBits ∧
      |value (outAdd up a b).value.toBits - (value a.toBits + value b.toBits)| ≤
        |value a.toBits + value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  set s := value a.toBits + value b.toBits
  have hT : |s| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 899 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopPack.add_real_relative_top _ _ fa fb hT
  rw [unitRoundoff_eq] at em
  set q := value (Wasm.IEEE64.add a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |s| := by
    have := abs_sub_abs_le_abs_sub q s
    linarith
  have hs0 := abs_nonneg s
  obtain ⟨fn, dn⟩ := neighbor_close up fm (by linarith)
  have o := outAdd_outward up a b
  have hs : (outAdd up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.add a.toBits b.toBits))) q s
  linarith

/-! ### One term -/

/-- A term with finite operands and `|w| max(|l|, |u|) ≤ 2^899` is accepted, and its ends lie
within `|w| max(|l|, |u|) 2^-51 + 2^-1073` of the exact products with the selected ends. -/
theorem dotTerm_close {w l u : Float} (fw : Finite w.toBits) (fl : Finite l.toBits)
    (fu : Finite u.toBits)
    (hm : |value w.toBits| * max |value l.toBits| |value u.toBits| ≤ 2 ^ 899) :
    (dotTerm w l u).status = 0 ∧ Finite (dotTerm w l u).lo.toBits ∧
      Finite (dotTerm w l u).hi.toBits ∧
      |value (dotTerm w l u).lo.toBits -
          value w.toBits * (if 0 ≤ value w.toBits then value l.toBits else value u.toBits)| ≤
        |value w.toBits| * max |value l.toBits| |value u.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 ∧
      |value (dotTerm w l u).hi.toBits -
          value w.toBits * (if 0 ≤ value w.toBits then value u.toBits else value l.toBits)| ≤
        |value w.toBits| * max |value l.toBits| |value u.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  set m := |value w.toBits| * max |value l.toBits| |value u.toBits|
  have hwl : |value w.toBits * value l.toBits| ≤ m := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  have hwu : |value w.toBits * value u.toBits| ≤ m := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
  have hjoin : ∀ c1 c2 : Checked, c1.status = 0 → c2.status = 0 →
      join true c1 c2 = ⟨0, c1.value, c2.value⟩ := by
    intro c1 c2 h1 h2
    simp [join, h1, h2]
  unfold dotTerm
  by_cases hw : (0.0 : Float) ≤ w
  · have hw0 := (value_nonneg_iff fw).mp hw
    obtain ⟨s1, f1, d1⟩ := outMul_close false fw fl (hwl.trans hm)
    obtain ⟨s2, f2, d2⟩ := outMul_close true fw fu (hwu.trans hm)
    rw [ite_eq_left hw, hjoin _ _ s1 s2]
    refine ⟨rfl, f1, f2, ?_, ?_⟩ <;> simp only [hw0, ite_true] <;> linarith
  · have hw0 : ¬0 ≤ value w.toBits := fun h' => hw ((value_nonneg_iff fw).mpr h')
    obtain ⟨s1, f1, d1⟩ := outMul_close false fw fu (hwu.trans hm)
    obtain ⟨s2, f2, d2⟩ := outMul_close true fw fl (hwl.trans hm)
    rw [ite_eq_right hw, hjoin _ _ s1 s2]
    refine ⟨rfl, f1, f2, ?_, ?_⟩ <;> simp only [hw0, ite_false] <;> linarith

/-! ### The loop -/

/-- The value of element `i` of `xs`. -/
noncomputable abbrev val (xs : Array Float) (i : ℕ) : ℝ := value xs[i]!.toBits

/-- The exact lower end of the first `k` terms. -/
noncomputable def lowSum (w lo hi : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, val w i * (if 0 ≤ val w i then val lo i else val hi i)

/-- The exact upper end of the first `k` terms. -/
noncomputable def highSum (w lo hi : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, val w i * (if 0 ≤ val w i then val hi i else val lo i)

/-- `S_k = Σ_{i<k} |wᵢ| max(|lᵢ|, |uᵢ|)`. -/
noncomputable def magSum (w lo hi : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, |val w i| * max |val lo i| |val hi i|

theorem term_abs_le (w l u c : ℝ) :
    |w * (if 0 ≤ c then l else u)| ≤ |w| * max |l| |u| := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem term_abs_le' (w l u c : ℝ) :
    |w * (if 0 ≤ c then u else l)| ≤ |w| * max |l| |u| :=
  (term_abs_le w u l c).trans_eq (by rw [max_comm])

theorem abs_lowSum_le (w lo hi : Array Float) (k : ℕ) :
    |lowSum w lo hi k| ≤ magSum w lo hi k :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => term_abs_le _ _ _ _)

theorem abs_highSum_le (w lo hi : Array Float) (k : ℕ) :
    |highSum w lo hi k| ≤ magSum w lo hi k :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => term_abs_le' _ _ _ _)

theorem magSum_nonneg (w lo hi : Array Float) (k : ℕ) : 0 ≤ magSum w lo hi k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))

theorem magSum_mono (w lo hi : Array Float) {k k' : ℕ} (h : k ≤ k') :
    magSum w lo hi k ≤ magSum w lo hi k' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))

/-- A state end `x` within `k (S 2^-49 + 2^-1071)` of the exact partial end `L`, for `k < 2^29`,
plus a term end `y` within `m 2^-51 + 2^-1073` of the exact term `A`, is at most
`(S + m)(1 + 2^-20) + 2^-1041` in magnitude. -/
theorem step_sum_bound {k : ℕ} (hk : k < 2 ^ 29) {S m L A x y : ℝ} (hS : 0 ≤ S) (hL : |L| ≤ S)
    (hA : |A| ≤ m) (hx : |x - L| ≤ k * (S / 2 ^ 49 + 1 / 2 ^ 1071))
    (hy : |y - A| ≤ m / 2 ^ 51 + 1 / 2 ^ 1073) :
    |x + y| ≤ (S + m) * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 1041 := by
  have hk' : (k : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk.le
  have hE : (k : ℝ) * (S / 2 ^ 49 + 1 / 2 ^ 1071) ≤ S / 2 ^ 20 + 1 / 2 ^ 1042 := by
    have := mul_le_mul_of_nonneg_right hk' (by positivity : (0 : ℝ) ≤ S / 2 ^ 49 + 1 / 2 ^ 1071)
    linarith
  have hx' := abs_sub_abs_le_abs_sub x L
  have hy' := abs_sub_abs_le_abs_sub y A
  have hm0 : 0 ≤ m := (abs_nonneg A).trans hA
  have := abs_add_le x y
  nlinarith

/-- **The step of the error bound.**  A state end `x` within `k (S 2^-49 + 2^-1071)` of the exact
partial end `L`, plus a term end `y` within `m 2^-51 + 2^-1073` of the exact term `A`, rounded and
moved outward to a value `v` within `|x + y| 2^-51 + 2^-1074` of the sum, lies within
`(k + 1) ((S + m) 2^-49 + 2^-1071)` of `L + A`, for `k < 2^29`. -/
theorem step_dist {k : ℕ} (hk : k < 2 ^ 29) {S m L A x y v : ℝ} (hS : 0 ≤ S) (hL : |L| ≤ S)
    (hA : |A| ≤ m) (hx : |x - L| ≤ k * (S / 2 ^ 49 + 1 / 2 ^ 1071))
    (hy : |y - A| ≤ m / 2 ^ 51 + 1 / 2 ^ 1073)
    (hv : |v - (x + y)| ≤ |x + y| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |v - (L + A)| ≤ (k + 1) * ((S + m) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  have hxy := step_sum_bound hk hS hL hA hx hy
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : 0 ≤ m := (abs_nonneg A).trans hA
  have hkm : 0 ≤ (k : ℝ) * m / 2 ^ 49 := by positivity
  have e : ((k : ℝ) + 1) * ((S + m) / 2 ^ 49 + 1 / 2 ^ 1071) =
      (k : ℝ) * (S / 2 ^ 49 + 1 / 2 ^ 1071) + S / 2 ^ 49 + m / 2 ^ 49 + (k : ℝ) * m / 2 ^ 49 +
        1 / 2 ^ 1071 := by ring
  have t1 : |v - (L + A)| ≤ |v - (x + y)| + |x - L| + |y - A| := by
    have h1 := abs_sub_le v (x + y) (L + A)
    have h2 : |x + y - (L + A)| ≤ |x - L| + |y - A| := by
      rw [show x + y - (L + A) = (x - L) + (y - A) by ring]
      exact abs_add_le _ _
    linarith
  rw [e]
  linarith

/-- The step of the error bound with the acceptance of the sum: for `S + m ≤ 2^898` the sum
`x + y` is at most `2^899` in magnitude. -/
theorem step_arith {k : ℕ} (hk : k < 2 ^ 29) {S m L A x y : ℝ} (hS : 0 ≤ S)
    (hSm : S + m ≤ 2 ^ 898) (hL : |L| ≤ S) (hA : |A| ≤ m)
    (hx : |x - L| ≤ k * (S / 2 ^ 49 + 1 / 2 ^ 1071)) (hy : |y - A| ≤ m / 2 ^ 51 + 1 / 2 ^ 1073) :
    |x + y| ≤ 2 ^ 899 ∧ ∀ v : ℝ, |v - (x + y)| ≤ |x + y| / 2 ^ 51 + 1 / 2 ^ 1074 →
      |v - (L + A)| ≤ (k + 1) * ((S + m) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  have hxy := step_sum_bound hk hS hL hA hx hy
  exact ⟨by nlinarith, fun v hv => step_dist hk hS hL hA hx hy hv⟩

/-- The state `s` after `k` terms is accepted, with finite ends within
`k (S_k 2^-49 + 2^-1071)` of the exact partial ends. -/
def Close (w lo hi : Array Float) (k : ℕ) (s : Interval) : Prop :=
  s.status = 0 ∧ Finite s.lo.toBits ∧ Finite s.hi.toBits ∧
    |value s.lo.toBits - lowSum w lo hi k| ≤ k * (magSum w lo hi k / 2 ^ 49 + 1 / 2 ^ 1071) ∧
    |value s.hi.toBits - highSum w lo hi k| ≤ k * (magSum w lo hi k / 2 ^ 49 + 1 / 2 ^ 1071)

theorem close_zero (w lo hi : Array Float) : Close w lo hi 0 ⟨0, 0.0, 0.0⟩ := by
  refine ⟨rfl, zero_lit_value.1, zero_lit_value.1, ?_, ?_⟩ <;>
    simp [lowSum, highSum, zero_lit_value.2]

theorem add_accepted {s t : Interval} (hs : s.status = 0) (ht : t.status = 0)
    (h1 : (outAdd false s.lo t.lo).status = 0) (h2 : (outAdd true s.hi t.hi).status = 0) :
    add s t = ⟨0, (outAdd false s.lo t.lo).value, (outAdd true s.hi t.hi).value⟩ := by
  simp [add, join, hs, ht, h1, h2]

theorem close_step {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29)
    (hf : ∀ i < w.size, Finite w[i]!.toBits ∧ Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits)
    (hm : magSum w lo hi w.size ≤ 2 ^ 898) {k : ℕ} (hk : k < w.size) {s : Interval}
    (h : Close w lo hi k s) : Close w lo hi (k + 1) (add s (dotTerm w[k]! lo[k]! hi[k]!)) := by
  obtain ⟨ss, fsl, fsh, el, eh⟩ := h
  obtain ⟨fw, fl, fu⟩ := hf k hk
  have hS0 := magSum_nonneg w lo hi k
  have hSm : magSum w lo hi (k + 1) = magSum w lo hi k +
      |val w k| * max |val lo k| |val hi k| := Finset.sum_range_succ _ _
  have hSn : magSum w lo hi (k + 1) ≤ 2 ^ 898 := (magSum_mono w lo hi hk).trans hm
  have hm0 : 0 ≤ |val w k| * max |val lo k| |val hi k| :=
    mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  have hm899 : |val w k| * max |val lo k| |val hi k| ≤ 2 ^ 899 := by linarith
  obtain ⟨ts, ftl, fth, dl, dh⟩ := dotTerm_close fw fl fu hm899
  have hk29 : k < 2 ^ 29 := lt_of_lt_of_le hk hn
  obtain ⟨bl, cl⟩ := step_arith hk29 hS0 (by linarith) (abs_lowSum_le w lo hi k)
    (term_abs_le _ _ _ _) el dl
  obtain ⟨bh, ch⟩ := step_arith hk29 hS0 (by linarith) (abs_highSum_le w lo hi k)
    (term_abs_le' _ _ _ _) eh dh
  obtain ⟨s1, f1, d1⟩ := outAdd_close false fsl ftl bl
  obtain ⟨s2, f2, d2⟩ := outAdd_close true fsh fth bh
  rw [Close, add_accepted ss ts s1 s2, hSm, Nat.cast_succ]
  refine ⟨rfl, f1, f2, ?_, ?_⟩
  · rw [show lowSum w lo hi (k + 1) = lowSum w lo hi k +
        val w k * (if 0 ≤ val w k then val lo k else val hi k) from Finset.sum_range_succ _ _]
    exact cl _ d1
  · rw [show highSum w lo hi (k + 1) = highSum w lo hi k +
        val w k * (if 0 ≤ val w k then val hi k else val lo k) from Finset.sum_range_succ _ _]
    exact ch _ d2

/-- **Acceptance and distance of the loop.**  For finite elements, at most `2^29` terms, and
`S_n ≤ 2^898`, the loop is accepted with finite ends within `n (S_n 2^-49 + 2^-1071)` of the exact
ends. -/
theorem dotLoop_close {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29)
    (hf : ∀ i < w.size, Finite w[i]!.toBits ∧ Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits)
    (hm : magSum w lo hi w.size ≤ 2 ^ 898) : Close w lo hi w.size (dotLoop w lo hi) := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64)
    (init := (⟨0, 0.0, 0.0⟩ : Interval))
    (f := fun i s => add s (dotTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!))
    (Close w lo hi) (close_zero w lo hi)
    (fun k s hk h => by
      rw [toNat_toUInt64 hw64] at hk
      rw [ofNat_toNat (hk.trans hw64)]
      exact close_step hn hf hm hk h)
  rw [toNat_toUInt64 hw64] at this
  exact this

/-! ### The distance of every accepted result -/

/-- An accepted product, moved one step outward, lies within `|p| 2^-51 + 2^-1073` of the exact
product `p`. -/
theorem outMul_near {up : Bool} {a b : Float} (h : (outMul up a b).status = 0) :
    |value (outMul up a b).value.toBits - value a.toBits * value b.toBits| ≤
      |value a.toBits * value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  have o := outMul_outward up a b
  obtain ⟨⟨fa, fb⟩, fm, -⟩ := o.1.mp h
  obtain ⟨ev, -⟩ := o.2 h
  have em := Library.Numerics.Polynomial.Rounding.mul_rel fa fb fm
  rw [unitRoundoff_eq, underflow_eq] at em
  set p := value a.toBits * value b.toBits
  set q := value (Wasm.IEEE64.mul a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |p| + 1 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub q p
    linarith
  have dn : |value (F64Outward.neighbor up (Wasm.IEEE64.mul a.toBits b.toBits)) - q| ≤
      |q| / 2 ^ 52 + 1 / 2 ^ 1074 := by
    cases up
    · exact Library.Numerics.Polynomial.nextDown_dist fm
    · exact Library.Numerics.Polynomial.nextUp_dist fm
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.mul a.toBits b.toBits))) q p
  have hp0 := abs_nonneg p
  linarith

/-- An accepted sum, moved one step outward, lies within `|s| 2^-51 + 2^-1074` of the exact sum
`s`. -/
theorem outAdd_near {up : Bool} {a b : Float} (h : (outAdd up a b).status = 0) :
    |value (outAdd up a b).value.toBits - (value a.toBits + value b.toBits)| ≤
      |value a.toBits + value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have o := outAdd_outward up a b
  obtain ⟨⟨fa, fb⟩, fm, -⟩ := o.1.mp h
  obtain ⟨ev, -⟩ := o.2 h
  have em := Library.Numerics.Polynomial.Rounding.add_rel fa fb fm
  rw [unitRoundoff_eq] at em
  set p := value a.toBits + value b.toBits
  set q := value (Wasm.IEEE64.add a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |p| := by
    have := abs_sub_abs_le_abs_sub q p
    linarith
  have dn : |value (F64Outward.neighbor up (Wasm.IEEE64.add a.toBits b.toBits)) - q| ≤
      |q| / 2 ^ 52 + 1 / 2 ^ 1074 := by
    cases up
    · exact Library.Numerics.Polynomial.nextDown_dist fm
    · exact Library.Numerics.Polynomial.nextUp_dist fm
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.add a.toBits b.toBits))) q p
  have hp0 := abs_nonneg p
  linarith

/-- The ends of an accepted term lie within `|w| max(|l|, |u|) 2^-51 + 2^-1073` of the exact
products with the selected ends. -/
theorem dotTerm_near {w l u : Float} (h : (dotTerm w l u).status = 0) :
    |value (dotTerm w l u).lo.toBits -
        value w.toBits * (if 0 ≤ value w.toBits then value l.toBits else value u.toBits)| ≤
      |value w.toBits| * max |value l.toBits| |value u.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 ∧
    |value (dotTerm w l u).hi.toBits -
        value w.toBits * (if 0 ≤ value w.toBits then value u.toBits else value l.toBits)| ≤
      |value w.toBits| * max |value l.toBits| |value u.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  obtain ⟨fw, -⟩ := dotTerm_sound h
  set m := |value w.toBits| * max |value l.toBits| |value u.toBits|
  have hwl : |value w.toBits * value l.toBits| ≤ m := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  have hwu : |value w.toBits * value u.toBits| ≤ m := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
  unfold dotTerm at h ⊢
  by_cases hw : (0.0 : Float) ≤ w
  · have hw0 := (value_nonneg_iff fw).mp hw
    rw [ite_eq_left hw] at h ⊢
    obtain ⟨-, h1, h2, he⟩ := join_accepted h
    have d1 := outMul_near h1
    have d2 := outMul_near h2
    rw [he]
    refine ⟨?_, ?_⟩ <;> simp only [hw0, ite_true] <;> linarith
  · have hw0 : ¬0 ≤ value w.toBits := fun h' => hw ((value_nonneg_iff fw).mpr h')
    rw [ite_eq_right hw] at h ⊢
    obtain ⟨-, h1, h2, he⟩ := join_accepted h
    have d1 := outMul_near h1
    have d2 := outMul_near h2
    rw [he]
    refine ⟨?_, ?_⟩ <;> simp only [hw0, ite_false] <;> linarith

/-- An accepted state after `k` terms has ends within `k (S_k 2^-49 + 2^-1071)` of the exact
partial ends. -/
def Near (w lo hi : Array Float) (k : ℕ) (s : Interval) : Prop :=
  s.status = 0 →
    |value s.lo.toBits - lowSum w lo hi k| ≤ k * (magSum w lo hi k / 2 ^ 49 + 1 / 2 ^ 1071) ∧
    |value s.hi.toBits - highSum w lo hi k| ≤ k * (magSum w lo hi k / 2 ^ 49 + 1 / 2 ^ 1071)

theorem near_zero (w lo hi : Array Float) : Near w lo hi 0 ⟨0, 0.0, 0.0⟩ := fun _ => by
  constructor <;> simp [lowSum, highSum, zero_lit_value.2]

theorem near_step {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) {k : ℕ} (hk : k < w.size)
    {s : Interval} (h : Near w lo hi k s) :
    Near w lo hi (k + 1) (add s (dotTerm w[k]! lo[k]! hi[k]!)) := by
  intro hs'
  obtain ⟨ss, ts, -⟩ := add_sound hs'
  obtain ⟨el, eh⟩ := h ss
  obtain ⟨dl, dh⟩ := dotTerm_near ts
  have hk29 : k < 2 ^ 29 := lt_of_lt_of_le hk hn
  have hS0 := magSum_nonneg w lo hi k
  unfold add at hs' ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted hs'
  rw [he, show magSum w lo hi (k + 1) = magSum w lo hi k +
      |val w k| * max |val lo k| |val hi k| from Finset.sum_range_succ _ _, Nat.cast_succ]
  refine ⟨?_, ?_⟩
  · rw [show lowSum w lo hi (k + 1) = lowSum w lo hi k +
        val w k * (if 0 ≤ val w k then val lo k else val hi k) from Finset.sum_range_succ _ _]
    exact step_dist hk29 hS0 (abs_lowSum_le w lo hi k) (term_abs_le _ _ _ _) el dl
      (outAdd_near h1)
  · rw [show highSum w lo hi (k + 1) = highSum w lo hi k +
        val w k * (if 0 ≤ val w k then val hi k else val lo k) from Finset.sum_range_succ _ _]
    exact step_dist hk29 hS0 (abs_highSum_le w lo hi k) (term_abs_le' _ _ _ _) eh dh
      (outAdd_near h2)

/-- **The distance of the loop.**  For at most `2^29` terms, an accepted loop has ends within
`n (S_n 2^-49 + 2^-1071)` of the exact ends. -/
theorem dotLoop_near {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) :
    Near w lo hi w.size (dotLoop w lo hi) := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64)
    (init := (⟨0, 0.0, 0.0⟩ : Interval))
    (f := fun i s => add s (dotTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!))
    (Near w lo hi) (near_zero w lo hi)
    (fun k s hk h => by
      rw [toNat_toUInt64 hw64] at hk
      rw [ofNat_toNat (hk.trans hw64)]
      exact near_step hn hk h)
  rw [toNat_toUInt64 hw64] at this
  exact this

/-! ### The result -/

theorem lowerEnd_eq (w lo hi : Array Float) :
    lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi) = lowSum w lo hi w.size :=
  Fin.sum_univ_eq_sum_range (fun i => val w i * (if 0 ≤ val w i then val lo i else val hi i)) _

theorem upperEnd_eq (w lo hi : Array Float) :
    upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi) = highSum w lo hi w.size :=
  Fin.sum_univ_eq_sum_range (fun i => val w i * (if 0 ≤ val w i then val hi i else val lo i)) _

theorem magnitude_eq (w lo hi : Array Float) :
    magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) = magSum w lo hi w.size :=
  Fin.sum_univ_eq_sum_range (fun i => |val w i| * max |val lo i| |val hi i|) _

/-- **Acceptance and accuracy.**  For valid input of at most `2^29` terms with
`S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|) ≤ 2^898`, the result is accepted, and each of its ends lies within
`n (S 2^-49 + 2^-1071)` of the corresponding end of the exact range. -/
theorem intervalDot_accepts {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) (hv : Valid w lo hi)
    (hm : magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) ≤ 2 ^ 898) :
    (intervalDot w lo hi).status = 0 ∧
      |value (intervalDot w lo hi).lo.toBits -
          lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi)| ≤
        w.size * (magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 49 +
          1 / 2 ^ 1071) ∧
      |value (intervalDot w lo hi).hi.toBits -
          upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi)| ≤
        w.size * (magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 49 +
          1 / 2 ^ 1071) := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have hvd : validDot w lo hi = true :=
    (validDot_iff hw64 (by rw [hv.1]; exact hw64) (by rw [hv.2.1]; exact hw64)).mpr hv
  rw [intervalDot_eq, ite_eq_left hvd, lowerEnd_eq, upperEnd_eq, magnitude_eq]
  rw [magnitude_eq] at hm
  obtain ⟨hs, -, -, dl, dh⟩ := dotLoop_close hn (fun i hi => ⟨(hv.2.2 i hi).1,
    (hv.2.2 i hi).2.1, (hv.2.2 i hi).2.2.1⟩) hm
  exact ⟨hs, dl, dh⟩

/-- **Accuracy of every accepted result.**  For at most `2^29` terms, each end of an accepted
result lies within `n (S 2^-49 + 2^-1071)` of the corresponding end of the exact range, with
`S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|)`. -/
theorem intervalDot_near {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29)
    (h : (intervalDot w lo hi).status = 0) :
    |value (intervalDot w lo hi).lo.toBits -
        lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi)| ≤
      w.size * (magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 49 +
        1 / 2 ^ 1071) ∧
    |value (intervalDot w lo hi).hi.toBits -
        upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi)| ≤
      w.size * (magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 49 +
        1 / 2 ^ 1071) := by
  rw [lowerEnd_eq, upperEnd_eq, magnitude_eq]
  rw [intervalDot_eq] at h ⊢
  by_cases hv : validDot w lo hi = true
  · rw [ite_eq_left hv] at h ⊢
    exact dotLoop_near hn h
  · rw [ite_eq_right hv] at h
    exact absurd h (by decide)

end Library.Numerics.LinearAlgebra.Interval
