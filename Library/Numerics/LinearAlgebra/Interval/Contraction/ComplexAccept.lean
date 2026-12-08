module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.ComplexProof
public import Library.Numerics.LinearAlgebra.Interval.Contraction.Accept

@[expose] public section

/-!
Acceptance of the complex weighted sum and the distance of its ends from the exact ends.  An end
of a part of a complex term is a difference or a sum of two product ends, each within
`m 2^-51 + 2^-1073` of its exact value (`mul_near`), rounded and moved one step outward; it lies
within `5 (m₁ + m₂) 2^-52 + 3 2^-1073` of the exact difference or sum (`pair_dist`,
`pair_dist_sub`).  After `k` terms the ends of the loop of each part lie within
`k (S_k 2^-49 + 2^-1071)` of the exact partial ends (`cstep_dist`, `nearG_step`), where `S_k` sums
the terms' magnitudes; the invariant `NearG` takes the exact ends and magnitudes of the terms as
sequences, so that one proof applies to both parts.  A part is accepted when its magnitude plus
its remainder is at most `2^898`, independently of the other part.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### The outward difference -/

/-- An accepted difference, moved one step outward, lies within `|d| 2^-51 + 2^-1074` of the exact
difference `d`. -/
theorem outSub_near {up : Bool} {a b : Float} (h : (outSub up a b).status = 0) :
    |value (outSub up a b).value.toBits - (value a.toBits - value b.toBits)| ≤
      |value a.toBits - value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have o := outSub_outward up a b
  obtain ⟨⟨fa, fb⟩, fm, -⟩ := o.1.mp h
  obtain ⟨ev, -⟩ := o.2 h
  have em := Library.Numerics.Polynomial.Rounding.sub_rel fa fb fm
  rw [unitRoundoff_eq] at em
  set p := value a.toBits - value b.toBits
  set q := value (Wasm.IEEE64.sub a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |p| := by
    have := abs_sub_abs_le_abs_sub q p
    linarith
  have dn : |value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits)) - q| ≤
      |q| / 2 ^ 52 + 1 / 2 ^ 1074 := by
    cases up
    · exact Library.Numerics.Polynomial.nextDown_dist fm
    · exact Library.Numerics.Polynomial.nextUp_dist fm
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits))) q p
  have hp0 := abs_nonneg p
  linarith

/-- A difference of finite floats at most `2^899` in magnitude, rounded and moved one step
outward, is accepted and finite. -/
theorem outSub_close (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits - value b.toBits| ≤ 2 ^ 899) :
    (outSub up a b).status = 0 ∧ Finite (outSub up a b).value.toBits := by
  set s := value a.toBits - value b.toBits
  have hT : |s| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 899 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopPack.sub_real_relative_top _ _ fa fb hT
  rw [unitRoundoff_eq] at em
  set q := value (Wasm.IEEE64.sub a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |s| := by
    have := abs_sub_abs_le_abs_sub q s
    linarith
  have hs0 := abs_nonneg s
  obtain ⟨fn, -⟩ := neighbor_close up fm (by linarith)
  have o := outSub_outward up a b
  have hs : (outSub up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  exact ⟨hs, by rw [ev]; exact fn⟩

theorem sub_accepted {s t : Interval} (hs : s.status = 0) (ht : t.status = 0)
    (h1 : (outSub false s.lo t.hi).status = 0) (h2 : (outSub true s.hi t.lo).status = 0) :
    sub s t = ⟨0, (outSub false s.lo t.hi).value, (outSub true s.hi t.lo).value⟩ := by
  simp [sub, join, hs, ht, h1, h2]

/-! ### A sum or difference of two products -/

theorem pair_sum_abs {m1 m2 L1 L2 x1 x2 : ℝ} (hL1 : |L1| ≤ m1) (hL2 : |L2| ≤ m2)
    (h1 : |x1 - L1| ≤ m1 / 2 ^ 51 + 1 / 2 ^ 1073) (h2 : |x2 - L2| ≤ m2 / 2 ^ 51 + 1 / 2 ^ 1073) :
    |x1 + x2| ≤ (m1 + m2) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1072 := by
  have e : x1 + x2 = (x1 - L1) + (x2 - L2) + L1 + L2 := by ring
  have := abs_add_le ((x1 - L1) + (x2 - L2) + L1) L2
  have := abs_add_le ((x1 - L1) + (x2 - L2)) L1
  have := abs_add_le (x1 - L1) (x2 - L2)
  rw [e]
  linarith

/-- **One part of a complex term.**  Two product ends `x₁`, `x₂` within `mᵢ 2^-51 + 2^-1073` of
exact values `L₁`, `L₂` with `|Lᵢ| ≤ mᵢ`, added, rounded, and moved outward to `t`, leave `t`
within `5 (m₁ + m₂) 2^-52 + 3 2^-1073` of `L₁ + L₂`. -/
theorem pair_dist {m1 m2 L1 L2 x1 x2 t : ℝ} (hL1 : |L1| ≤ m1) (hL2 : |L2| ≤ m2)
    (h1 : |x1 - L1| ≤ m1 / 2 ^ 51 + 1 / 2 ^ 1073) (h2 : |x2 - L2| ≤ m2 / 2 ^ 51 + 1 / 2 ^ 1073)
    (ht : |t - (x1 + x2)| ≤ |x1 + x2| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |t - (L1 + L2)| ≤ 5 * (m1 + m2) / 2 ^ 52 + 3 / 2 ^ 1073 := by
  have hm1 : 0 ≤ m1 := (abs_nonneg _).trans hL1
  have hm2 : 0 ≤ m2 := (abs_nonneg _).trans hL2
  have a1 := pair_sum_abs hL1 hL2 h1 h2
  have a2 : |t - (L1 + L2)| ≤ |t - (x1 + x2)| + |x1 - L1| + |x2 - L2| := by
    have := abs_sub_le t (x1 + x2) (L1 + L2)
    have h3 : |x1 + x2 - (L1 + L2)| ≤ |x1 - L1| + |x2 - L2| := by
      rw [show x1 + x2 - (L1 + L2) = (x1 - L1) + (x2 - L2) by ring]
      exact abs_add_le _ _
    linarith
  linarith

theorem neg_pair {m2 L2 x2 : ℝ} (hL2 : |L2| ≤ m2) (h2 : |x2 - L2| ≤ m2 / 2 ^ 51 + 1 / 2 ^ 1073) :
    |-L2| ≤ m2 ∧ |-x2 - -L2| ≤ m2 / 2 ^ 51 + 1 / 2 ^ 1073 := by
  rw [abs_neg, show -x2 - -L2 = -(x2 - L2) by ring, abs_neg]
  exact ⟨hL2, h2⟩

/-- `pair_dist` for a difference. -/
theorem pair_dist_sub {m1 m2 L1 L2 x1 x2 t : ℝ} (hL1 : |L1| ≤ m1) (hL2 : |L2| ≤ m2)
    (h1 : |x1 - L1| ≤ m1 / 2 ^ 51 + 1 / 2 ^ 1073) (h2 : |x2 - L2| ≤ m2 / 2 ^ 51 + 1 / 2 ^ 1073)
    (ht : |t - (x1 - x2)| ≤ |x1 - x2| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |t - (L1 - L2)| ≤ 5 * (m1 + m2) / 2 ^ 52 + 3 / 2 ^ 1073 := by
  obtain ⟨n1, n2⟩ := neg_pair hL2 h2
  rw [sub_eq_add_neg] at ht ⊢
  exact pair_dist hL1 n1 h1 n2 ht

/-! ### The step of a part's loop -/

/-- **The step of the error bound of a part.**  A state end `x` within `k (S 2^-49 + 2^-1071)` of
the exact partial end `L`, plus a term end `y` within `5 m 2^-52 + 3 2^-1073` of the exact term
`A`, rounded and moved outward to `v`, lies within `(k + 1) ((S + m) 2^-49 + 2^-1071)` of
`L + A`, for `k < 2^29`; for `S + m ≤ 2^898` the sum `x + y` is at most `2^899` in magnitude. -/
theorem cstep_arith {k : ℕ} (hk : k < 2 ^ 29) {S m L A x y : ℝ} (hS : 0 ≤ S) (hL : |L| ≤ S)
    (hA : |A| ≤ m) (hx : |x - L| ≤ k * (S / 2 ^ 49 + 1 / 2 ^ 1071))
    (hy : |y - A| ≤ 5 * m / 2 ^ 52 + 3 / 2 ^ 1073) :
    (S + m ≤ 2 ^ 898 → |x + y| ≤ 2 ^ 899) ∧
      ∀ v : ℝ, |v - (x + y)| ≤ |x + y| / 2 ^ 51 + 1 / 2 ^ 1074 →
        |v - (L + A)| ≤ (k + 1) * ((S + m) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  have hk' : (k : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hk.le
  have hE : (k : ℝ) * (S / 2 ^ 49 + 1 / 2 ^ 1071) ≤ S / 2 ^ 20 + 1 / 2 ^ 1042 := by
    have := mul_le_mul_of_nonneg_right hk' (by positivity : (0 : ℝ) ≤ S / 2 ^ 49 + 1 / 2 ^ 1071)
    linarith
  have hx' := abs_sub_abs_le_abs_sub x L
  have hy' := abs_sub_abs_le_abs_sub y A
  have hm0 : 0 ≤ m := (abs_nonneg A).trans hA
  have hxy : |x + y| ≤ (S + m) * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 1041 := by
    have := abs_add_le x y
    linarith
  refine ⟨fun hSm => by linarith, fun v hv => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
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

/-! ### A part's loop over sequences of terms -/

/-- The sum of the first `k` values of `g`. -/
noncomputable def psum (g : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, g i

theorem psum_succ (g : ℕ → ℝ) (k : ℕ) : psum g (k + 1) = psum g k + g k :=
  Finset.sum_range_succ _ _

/-- Exact term ends `lo i` and `hi i` bounded in magnitude by `mag i`. -/
def Mags (lo hi mag : ℕ → ℝ) : Prop := ∀ i, |lo i| ≤ mag i ∧ |hi i| ≤ mag i

theorem psum_mag_nonneg {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) (k : ℕ) : 0 ≤ psum mag k :=
  Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (hM i).1

theorem psum_mag_mono {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) {k k' : ℕ} (h : k ≤ k') :
    psum mag k ≤ psum mag k' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ =>
    (abs_nonneg _).trans (hM i).1

theorem abs_psum_lo {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) (k : ℕ) :
    |psum lo k| ≤ psum mag k :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hM i).1)

theorem abs_psum_hi {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) (k : ℕ) :
    |psum hi k| ≤ psum mag k :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (hM i).2)

/-- An accepted state after `k` terms has ends within `k (S_k 2^-49 + 2^-1071)` of the exact
partial ends. -/
def NearG (lo hi mag : ℕ → ℝ) (k : ℕ) (s : Interval) : Prop :=
  s.status = 0 →
    |value s.lo.toBits - psum lo k| ≤ k * (psum mag k / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value s.hi.toBits - psum hi k| ≤ k * (psum mag k / 2 ^ 49 + 1 / 2 ^ 1071)

/-- An accepted term `k` has ends within `5 mag_k 2^-52 + 3 2^-1073` of `lo k` and `hi k`. -/
def TermNear (lo hi mag : ℕ → ℝ) (k : ℕ) (t : Interval) : Prop :=
  t.status = 0 →
    |value t.lo.toBits - lo k| ≤ 5 * mag k / 2 ^ 52 + 3 / 2 ^ 1073 ∧
      |value t.hi.toBits - hi k| ≤ 5 * mag k / 2 ^ 52 + 3 / 2 ^ 1073

theorem nearG_zero (lo hi mag : ℕ → ℝ) : NearG lo hi mag 0 ⟨0, 0.0, 0.0⟩ :=
  fun _ => by constructor <;> simp [psum, zero_lit_value.2]

theorem nearG_step {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) {k : ℕ} (hk : k < 2 ^ 29)
    {s t : Interval} (h : NearG lo hi mag k s) (ht : TermNear lo hi mag k t) :
    NearG lo hi mag (k + 1) (add s t) := by
  intro hs'
  obtain ⟨ss, ts, -⟩ := add_sound hs'
  obtain ⟨el, eh⟩ := h ss
  obtain ⟨dl, dh⟩ := ht ts
  have hS0 := psum_mag_nonneg hM k
  unfold add at hs' ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted hs'
  rw [he, psum_succ, psum_succ, psum_succ, Nat.cast_succ]
  exact ⟨(cstep_arith hk hS0 (abs_psum_lo hM k) (hM k).1 el dl).2 _ (outAdd_near h1),
    (cstep_arith hk hS0 (abs_psum_hi hM k) (hM k).2 eh dh).2 _ (outAdd_near h2)⟩

/-- An accepted state after `k` terms with finite ends within the distance of `NearG`. -/
def CloseG (lo hi mag : ℕ → ℝ) (k : ℕ) (s : Interval) : Prop :=
  s.status = 0 ∧ Finite s.lo.toBits ∧ Finite s.hi.toBits ∧ NearG lo hi mag k s

/-- An accepted term with finite ends within the distance of `TermNear`. -/
def TermClose (lo hi mag : ℕ → ℝ) (k : ℕ) (t : Interval) : Prop :=
  t.status = 0 ∧ Finite t.lo.toBits ∧ Finite t.hi.toBits ∧ TermNear lo hi mag k t

theorem closeG_step {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) {k : ℕ} (hk : k < 2 ^ 29)
    (hm : psum mag (k + 1) ≤ 2 ^ 898) {s t : Interval} (h : CloseG lo hi mag k s)
    (ht : TermClose lo hi mag k t) : CloseG lo hi mag (k + 1) (add s t) := by
  obtain ⟨ss, fsl, fsh, hnear⟩ := h
  obtain ⟨el, eh⟩ := hnear ss
  obtain ⟨ts, ftl, fth, tnear⟩ := ht
  obtain ⟨dl, dh⟩ := tnear ts
  have hS0 := psum_mag_nonneg hM k
  rw [psum_succ] at hm
  have bl := (cstep_arith hk hS0 (abs_psum_lo hM k) (hM k).1 el dl).1 hm
  have bh := (cstep_arith hk hS0 (abs_psum_hi hM k) (hM k).2 eh dh).1 hm
  obtain ⟨s1, o1, -⟩ := outAdd_close false fsl ftl bl
  obtain ⟨s2, o2, -⟩ := outAdd_close true fsh fth bh
  have he := add_accepted ss ts s1 s2
  exact ⟨by rw [he], by rw [he]; exact o1, by rw [he]; exact o2,
    nearG_step hM hk (fun _ => ⟨el, eh⟩) tnear⟩

/-- An accepted widening of a state within the distance of `NearG` after `n < 2^29` terms has
ends within `(n + 1) ((S_n + r) 2^-49 + 2^-1071)` of the exact ends moved by `r`. -/
theorem widenG_near {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) {n : ℕ} (hn : n < 2 ^ 29)
    {s : Interval} {r : Float} (fr : Finite r.toBits) (hr : 0 ≤ value r.toBits)
    (h : (widen s r).status = 0) (hs : NearG lo hi mag n s) :
    |value (widen s r).lo.toBits - (psum lo n - value r.toBits)| ≤
        (n + 1) * ((psum mag n + value r.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value (widen s r).hi.toBits - (psum hi n + value r.toBits)| ≤
        (n + 1) * ((psum mag n + value r.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) := by
  rw [widen_eq] at h ⊢
  obtain ⟨ss, -, -⟩ := add_sound h
  obtain ⟨el, eh⟩ := hs ss
  have hS0 := psum_mag_nonneg hM n
  obtain ⟨-, yl, al⟩ := neg_box fr hr
  obtain ⟨yh, ah⟩ := pos_box hr
  unfold add at h ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted h
  rw [he, sub_eq_add_neg]
  exact ⟨step_dist hn hS0 (abs_psum_lo hM n) al el yl (outAdd_near h1),
    step_dist hn hS0 (abs_psum_hi hM n) ah eh yh (outAdd_near h2)⟩

/-- The widening of a state that `CloseG` describes after `n < 2^29` terms, with
`S_n + r ≤ 2^898`, is accepted. -/
theorem widenG_accepts {lo hi mag : ℕ → ℝ} (hM : Mags lo hi mag) {n : ℕ} (hn : n < 2 ^ 29)
    {s : Interval} {r : Float} (fr : Finite r.toBits) (hr : 0 ≤ value r.toBits)
    (hm : psum mag n + value r.toBits ≤ 2 ^ 898) (hs : CloseG lo hi mag n s) :
    (widen s r).status = 0 := by
  obtain ⟨ss, fsl, fsh, hnear⟩ := hs
  obtain ⟨el, eh⟩ := hnear ss
  have hS0 := psum_mag_nonneg hM n
  obtain ⟨fn, yl, al⟩ := neg_box fr hr
  obtain ⟨yh, ah⟩ := pos_box hr
  obtain ⟨bl, -⟩ := step_arith hn hS0 hm (abs_psum_lo hM n) al el yl
  obtain ⟨bh, -⟩ := step_arith hn hS0 hm (abs_psum_hi hM n) ah eh yh
  obtain ⟨s1, -, -⟩ := outAdd_close false fsl fn bl
  obtain ⟨s2, -, -⟩ := outAdd_close true fsh fr bh
  rw [widen_eq, add_accepted (t := (⟨0, -r, r⟩ : Interval)) ss rfl s1 s2]

/-! ### The complex terms -/

theorem mag2_nonneg (X Y : Interval) : 0 ≤ mag2 X Y :=
  mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) ((abs_nonneg _).trans (le_max_left _ _))

/-- The ends of an accepted real part of a product of complex intervals lie within
`5 (m_ac + m_bd) 2^-52 + 3 2^-1073` of `prodLow(a, c) - prodHigh(b, d)` and
`prodHigh(a, c) - prodLow(b, d)`. -/
theorem cre_near {a b c d : Interval} (h : (cmul a b c d).1.status = 0) :
    |value (cmul a b c d).1.lo.toBits -
        (prodLow (value a.lo.toBits) (value a.hi.toBits) (value c.lo.toBits) (value c.hi.toBits) -
          prodHigh (value b.lo.toBits) (value b.hi.toBits) (value d.lo.toBits)
            (value d.hi.toBits))| ≤ 5 * (mag2 a c + mag2 b d) / 2 ^ 52 + 3 / 2 ^ 1073 ∧
      |value (cmul a b c d).1.hi.toBits -
        (prodHigh (value a.lo.toBits) (value a.hi.toBits) (value c.lo.toBits) (value c.hi.toBits) -
          prodLow (value b.lo.toBits) (value b.hi.toBits) (value d.lo.toBits)
            (value d.hi.toBits))| ≤ 5 * (mag2 a c + mag2 b d) / 2 ^ 52 + 3 / 2 ^ 1073 := by
  change (sub (mul a c) (mul b d)).status = 0 at h
  change |value (sub (mul a c) (mul b d)).lo.toBits - _| ≤ _ ∧
    |value (sub (mul a c) (mul b d)).hi.toBits - _| ≤ _
  obtain ⟨s1, s2, -⟩ := sub_sound h
  obtain ⟨l1, u1⟩ := mul_near s1
  obtain ⟨l2, u2⟩ := mul_near s2
  unfold sub at h ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted h
  rw [he]
  exact ⟨pair_dist_sub (prodLow_abs _ _ _ _) (prodHigh_abs _ _ _ _) l1 u2 (outSub_near h1),
    pair_dist_sub (prodHigh_abs _ _ _ _) (prodLow_abs _ _ _ _) u1 l2 (outSub_near h2)⟩

/-- The ends of an accepted imaginary part of a product of complex intervals lie within
`5 (m_ad + m_bc) 2^-52 + 3 2^-1073` of `prodLow(a, d) + prodLow(b, c)` and
`prodHigh(a, d) + prodHigh(b, c)`. -/
theorem cim_near {a b c d : Interval} (h : (cmul a b c d).2.status = 0) :
    |value (cmul a b c d).2.lo.toBits -
        (prodLow (value a.lo.toBits) (value a.hi.toBits) (value d.lo.toBits) (value d.hi.toBits) +
          prodLow (value b.lo.toBits) (value b.hi.toBits) (value c.lo.toBits)
            (value c.hi.toBits))| ≤ 5 * (mag2 a d + mag2 b c) / 2 ^ 52 + 3 / 2 ^ 1073 ∧
      |value (cmul a b c d).2.hi.toBits -
        (prodHigh (value a.lo.toBits) (value a.hi.toBits) (value d.lo.toBits) (value d.hi.toBits) +
          prodHigh (value b.lo.toBits) (value b.hi.toBits) (value c.lo.toBits)
            (value c.hi.toBits))| ≤ 5 * (mag2 a d + mag2 b c) / 2 ^ 52 + 3 / 2 ^ 1073 := by
  change (add (mul a d) (mul b c)).status = 0 at h
  change |value (add (mul a d) (mul b c)).lo.toBits - _| ≤ _ ∧
    |value (add (mul a d) (mul b c)).hi.toBits - _| ≤ _
  obtain ⟨s1, s2, -⟩ := add_sound h
  obtain ⟨l1, u1⟩ := mul_near s1
  obtain ⟨l2, u2⟩ := mul_near s2
  unfold add at h ⊢
  obtain ⟨-, h1, h2, he⟩ := join_accepted h
  rw [he]
  exact ⟨pair_dist (prodLow_abs _ _ _ _) (prodLow_abs _ _ _ _) l1 l2 (outAdd_near h1),
    pair_dist (prodHigh_abs _ _ _ _) (prodHigh_abs _ _ _ _) u1 u2 (outAdd_near h2)⟩

/-- Accepted intervals with finite ends `a`, `b`, `c`, `d`, with `m_ac + m_bd ≤ 2^898`, give an
accepted real part with finite ends. -/
theorem cre_close {a b c d : Interval} (sa : a.status = 0) (sb : b.status = 0)
    (sc : c.status = 0) (sd : d.status = 0) (fa : Finite a.lo.toBits ∧ Finite a.hi.toBits)
    (fb : Finite b.lo.toBits ∧ Finite b.hi.toBits) (fc : Finite c.lo.toBits ∧ Finite c.hi.toBits)
    (fd : Finite d.lo.toBits ∧ Finite d.hi.toBits) (hm : mag2 a c + mag2 b d ≤ 2 ^ 898) :
    (cmul a b c d).1.status = 0 ∧ Finite (cmul a b c d).1.lo.toBits ∧
      Finite (cmul a b c d).1.hi.toBits := by
  have m1 := mag2_nonneg a c
  have m2 := mag2_nonneg b d
  have s1 := mul_accepts sa sc fa.1 fa.2 fc.1 fc.2 (by linarith)
  have s2 := mul_accepts sb sd fb.1 fb.2 fd.1 fd.2 (by linarith)
  obtain ⟨l1, u1⟩ := mul_near s1
  obtain ⟨l2, u2⟩ := mul_near s2
  obtain ⟨g1, g2⟩ := mul_finite s1
  obtain ⟨g3, g4⟩ := mul_finite s2
  obtain ⟨n1, n2⟩ := neg_pair (prodHigh_abs _ _ _ _) u2
  obtain ⟨n3, n4⟩ := neg_pair (prodLow_abs _ _ _ _) l2
  have b1 := pair_sum_abs (prodLow_abs _ _ _ _) n1 l1 n2
  have b2 := pair_sum_abs (prodHigh_abs _ _ _ _) n3 u1 n4
  rw [← sub_eq_add_neg] at b1 b2
  obtain ⟨t1, o1⟩ := outSub_close false g1 g4 (by linarith)
  obtain ⟨t2, o2⟩ := outSub_close true g2 g3 (by linarith)
  change (sub (mul a c) (mul b d)).status = 0 ∧ Finite (sub (mul a c) (mul b d)).lo.toBits ∧
    Finite (sub (mul a c) (mul b d)).hi.toBits
  rw [sub_accepted s1 s2 t1 t2]
  exact ⟨rfl, o1, o2⟩

/-- Accepted intervals with finite ends `a`, `b`, `c`, `d`, with `m_ad + m_bc ≤ 2^898`, give an
accepted imaginary part with finite ends. -/
theorem cim_close {a b c d : Interval} (sa : a.status = 0) (sb : b.status = 0)
    (sc : c.status = 0) (sd : d.status = 0) (fa : Finite a.lo.toBits ∧ Finite a.hi.toBits)
    (fb : Finite b.lo.toBits ∧ Finite b.hi.toBits) (fc : Finite c.lo.toBits ∧ Finite c.hi.toBits)
    (fd : Finite d.lo.toBits ∧ Finite d.hi.toBits) (hm : mag2 a d + mag2 b c ≤ 2 ^ 898) :
    (cmul a b c d).2.status = 0 ∧ Finite (cmul a b c d).2.lo.toBits ∧
      Finite (cmul a b c d).2.hi.toBits := by
  have m1 := mag2_nonneg a d
  have m2 := mag2_nonneg b c
  have s1 := mul_accepts sa sd fa.1 fa.2 fd.1 fd.2 (by linarith)
  have s2 := mul_accepts sb sc fb.1 fb.2 fc.1 fc.2 (by linarith)
  obtain ⟨l1, u1⟩ := mul_near s1
  obtain ⟨l2, u2⟩ := mul_near s2
  obtain ⟨g1, g2⟩ := mul_finite s1
  obtain ⟨g3, g4⟩ := mul_finite s2
  have b1 := pair_sum_abs (prodLow_abs _ _ _ _) (prodLow_abs _ _ _ _) l1 l2
  have b2 := pair_sum_abs (prodHigh_abs _ _ _ _) (prodHigh_abs _ _ _ _) u1 u2
  obtain ⟨t1, o1, -⟩ := outAdd_close false g1 g3 (by linarith)
  obtain ⟨t2, o2, -⟩ := outAdd_close true g2 g4 (by linarith)
  change (add (mul a d) (mul b c)).status = 0 ∧ Finite (add (mul a d) (mul b c)).lo.toBits ∧
    Finite (add (mul a d) (mul b c)).hi.toBits
  rw [add_accepted s1 s2 t1 t2]
  exact ⟨rfl, o1, o2⟩

/-! ### The loop of each part -/

section Parts

variable (wrl wrh wil wih frl frh fil fih : Array Float)

/-- The term at index `k`. -/
abbrev cterm (k : ℕ) : Interval × Interval :=
  cmul ⟨0, wrl[k]!, wrh[k]!⟩ ⟨0, wil[k]!, wih[k]!⟩ ⟨0, frl[k]!, frh[k]!⟩ ⟨0, fil[k]!, fih[k]!⟩

/-- The exact lower end of the real part of term `i`. -/
noncomputable def reLo (i : ℕ) : ℝ :=
  prodLow (val wrl i) (val wrh i) (val frl i) (val frh i) -
    prodHigh (val wil i) (val wih i) (val fil i) (val fih i)

/-- The exact upper end of the real part of term `i`. -/
noncomputable def reHi (i : ℕ) : ℝ :=
  prodHigh (val wrl i) (val wrh i) (val frl i) (val frh i) -
    prodLow (val wil i) (val wih i) (val fil i) (val fih i)

/-- The magnitude of the real part of term `i`. -/
noncomputable def reM (i : ℕ) : ℝ :=
  max |val wrl i| |val wrh i| * max |val frl i| |val frh i| +
    max |val wil i| |val wih i| * max |val fil i| |val fih i|

/-- The exact lower end of the imaginary part of term `i`. -/
noncomputable def imLo (i : ℕ) : ℝ :=
  prodLow (val wrl i) (val wrh i) (val fil i) (val fih i) +
    prodLow (val wil i) (val wih i) (val frl i) (val frh i)

/-- The exact upper end of the imaginary part of term `i`. -/
noncomputable def imHi (i : ℕ) : ℝ :=
  prodHigh (val wrl i) (val wrh i) (val fil i) (val fih i) +
    prodHigh (val wil i) (val wih i) (val frl i) (val frh i)

/-- The magnitude of the imaginary part of term `i`. -/
noncomputable def imM (i : ℕ) : ℝ :=
  max |val wrl i| |val wrh i| * max |val fil i| |val fih i| +
    max |val wil i| |val wih i| * max |val frl i| |val frh i|

theorem abs_sub_le_add (p q : ℝ) : |p - q| ≤ |p| + |q| := by
  have := abs_add_le p (-q)
  rwa [abs_neg, ← sub_eq_add_neg] at this

theorem re_mags : Mags (reLo wrl wrh wil wih frl frh fil fih) (reHi wrl wrh wil wih frl frh fil fih)
    (reM wrl wrh wil wih frl frh fil fih) := fun _ =>
  ⟨(abs_sub_le_add _ _).trans (add_le_add (prodLow_abs _ _ _ _) (prodHigh_abs _ _ _ _)),
    (abs_sub_le_add _ _).trans (add_le_add (prodHigh_abs _ _ _ _) (prodLow_abs _ _ _ _))⟩

theorem im_mags : Mags (imLo wrl wrh wil wih frl frh fil fih) (imHi wrl wrh wil wih frl frh fil fih)
    (imM wrl wrh wil wih frl frh fil fih) := fun _ =>
  ⟨(abs_add_le _ _).trans (add_le_add (prodLow_abs _ _ _ _) (prodLow_abs _ _ _ _)),
    (abs_add_le _ _).trans (add_le_add (prodHigh_abs _ _ _ _) (prodHigh_abs _ _ _ _))⟩

theorem complexLoop_eq' :
    complexLoop wrl wrh wil wih frl frh fil fih =
      LeanExe.loop wrl.size.toUInt64 ((⟨0, 0.0, 0.0⟩ : Interval), (⟨0, 0.0, 0.0⟩ : Interval))
        fun j s => (add s.1 (cterm wrl wrh wil wih frl frh fil fih j.toNat).1,
          add s.2 (cterm wrl wrh wil wih frl frh fil fih j.toNat).2) := rfl

/-- The real part of the loop is within the distance of `NearG` of the exact ends. -/
theorem complexLoop_near (hn : wrl.size ≤ 2 ^ 29) :
    NearG (reLo wrl wrh wil wih frl frh fil fih) (reHi wrl wrh wil wih frl frh fil fih)
        (reM wrl wrh wil wih frl frh fil fih) wrl.size (complexLoop wrl wrh wil wih frl frh fil fih).1 ∧
      NearG (imLo wrl wrh wil wih frl frh fil fih) (imHi wrl wrh wil wih frl frh fil fih)
        (imM wrl wrh wil wih frl frh fil fih) wrl.size
        (complexLoop wrl wrh wil wih frl frh fil fih).2 := by
  have hw64 : wrl.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  rw [complexLoop_eq']
  have := LeanExe.Dialect.loop_induction (n := wrl.size.toUInt64)
    (init := ((⟨0, 0.0, 0.0⟩ : Interval), (⟨0, 0.0, 0.0⟩ : Interval)))
    (f := fun j s => (add s.1 (cterm wrl wrh wil wih frl frh fil fih j.toNat).1,
          add s.2 (cterm wrl wrh wil wih frl frh fil fih j.toNat).2))
    (fun k s =>
      NearG (reLo wrl wrh wil wih frl frh fil fih) (reHi wrl wrh wil wih frl frh fil fih)
        (reM wrl wrh wil wih frl frh fil fih) k s.1 ∧
      NearG (imLo wrl wrh wil wih frl frh fil fih) (imHi wrl wrh wil wih frl frh fil fih)
        (imM wrl wrh wil wih frl frh fil fih) k s.2)
    ⟨nearG_zero _ _ _, nearG_zero _ _ _⟩
    (fun k s hk ih => by
      rw [toNat_toUInt64 hw64] at hk
      rw [ofNat_toNat (hk.trans hw64)]
      exact ⟨nearG_step (re_mags wrl wrh wil wih frl frh fil fih) (lt_of_lt_of_le hk hn) ih.1 fun h => cre_near h,
        nearG_step (im_mags wrl wrh wil wih frl frh fil fih) (lt_of_lt_of_le hk hn) ih.2 fun h => cim_near h⟩)
  rwa [toNat_toUInt64 hw64] at this

theorem cterm_re_close {k : ℕ} (hf : FiniteParts wrl wrh wil wih frl frh fil fih)
    (hk : k < wrl.size) (hm : reM wrl wrh wil wih frl frh fil fih k ≤ 2 ^ 898) :
    TermClose (reLo wrl wrh wil wih frl frh fil fih) (reHi wrl wrh wil wih frl frh fil fih)
      (reM wrl wrh wil wih frl frh fil fih) k (cterm wrl wrh wil wih frl frh fil fih k).1 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf k hk
  obtain ⟨s, o1, o2⟩ := cre_close (a := ⟨0, wrl[k]!, wrh[k]!⟩) (b := ⟨0, wil[k]!, wih[k]!⟩)
    (c := ⟨0, frl[k]!, frh[k]!⟩) (d := ⟨0, fil[k]!, fih[k]!⟩) rfl rfl rfl rfl ⟨f1, f2⟩ ⟨f3, f4⟩
    ⟨f5, f6⟩ ⟨f7, f8⟩ hm
  exact ⟨s, o1, o2, fun h => cre_near h⟩

theorem cterm_im_close {k : ℕ} (hf : FiniteParts wrl wrh wil wih frl frh fil fih)
    (hk : k < wrl.size) (hm : imM wrl wrh wil wih frl frh fil fih k ≤ 2 ^ 898) :
    TermClose (imLo wrl wrh wil wih frl frh fil fih) (imHi wrl wrh wil wih frl frh fil fih)
      (imM wrl wrh wil wih frl frh fil fih) k (cterm wrl wrh wil wih frl frh fil fih k).2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf k hk
  obtain ⟨s, o1, o2⟩ := cim_close (a := ⟨0, wrl[k]!, wrh[k]!⟩) (b := ⟨0, wil[k]!, wih[k]!⟩)
    (c := ⟨0, frl[k]!, frh[k]!⟩) (d := ⟨0, fil[k]!, fih[k]!⟩) rfl rfl rfl rfl ⟨f1, f2⟩ ⟨f3, f4⟩
    ⟨f5, f6⟩ ⟨f7, f8⟩ hm
  exact ⟨s, o1, o2, fun h => cim_near h⟩

/-- The real part of the loop is accepted, with finite ends, when the real parts' magnitude is at
most `2^898`. -/
theorem complexLoop_re_close (hn : wrl.size ≤ 2 ^ 29)
    (hf : FiniteParts wrl wrh wil wih frl frh fil fih)
    (hm : psum (reM wrl wrh wil wih frl frh fil fih) wrl.size ≤ 2 ^ 898) :
    CloseG (reLo wrl wrh wil wih frl frh fil fih) (reHi wrl wrh wil wih frl frh fil fih)
      (reM wrl wrh wil wih frl frh fil fih) wrl.size
      (complexLoop wrl wrh wil wih frl frh fil fih).1 := by
  have hw64 : wrl.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have hM := re_mags wrl wrh wil wih frl frh fil fih
  rw [complexLoop_eq']
  have := LeanExe.Dialect.loop_induction (n := wrl.size.toUInt64)
    (init := ((⟨0, 0.0, 0.0⟩ : Interval), (⟨0, 0.0, 0.0⟩ : Interval)))
    (f := fun j s => (add s.1 (cterm wrl wrh wil wih frl frh fil fih j.toNat).1,
          add s.2 (cterm wrl wrh wil wih frl frh fil fih j.toNat).2))
    (fun k s => CloseG (reLo wrl wrh wil wih frl frh fil fih) (reHi wrl wrh wil wih frl frh fil fih)
        (reM wrl wrh wil wih frl frh fil fih) k s.1)
    ⟨rfl, zero_lit_value.1, zero_lit_value.1, nearG_zero _ _ _⟩
    (fun k s hk ih => by
      rw [toNat_toUInt64 hw64] at hk
      rw [ofNat_toNat (hk.trans hw64)]
      have hmk : psum (reM wrl wrh wil wih frl frh fil fih) (k + 1) ≤ 2 ^ 898 :=
        (psum_mag_mono hM hk).trans hm
      have hterm : reM wrl wrh wil wih frl frh fil fih k ≤ 2 ^ 898 := by
        have := psum_mag_nonneg hM k
        rw [psum_succ] at hmk
        linarith
      exact closeG_step hM (lt_of_lt_of_le hk hn) hmk ih
        (cterm_re_close wrl wrh wil wih frl frh fil fih hf hk hterm))
  rwa [toNat_toUInt64 hw64] at this

/-- The imaginary part of the loop is accepted, with finite ends, when the imaginary parts'
magnitude is at most `2^898`. -/
theorem complexLoop_im_close (hn : wrl.size ≤ 2 ^ 29)
    (hf : FiniteParts wrl wrh wil wih frl frh fil fih)
    (hm : psum (imM wrl wrh wil wih frl frh fil fih) wrl.size ≤ 2 ^ 898) :
    CloseG (imLo wrl wrh wil wih frl frh fil fih) (imHi wrl wrh wil wih frl frh fil fih)
      (imM wrl wrh wil wih frl frh fil fih) wrl.size
      (complexLoop wrl wrh wil wih frl frh fil fih).2 := by
  have hw64 : wrl.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have hM := im_mags wrl wrh wil wih frl frh fil fih
  rw [complexLoop_eq']
  have := LeanExe.Dialect.loop_induction (n := wrl.size.toUInt64)
    (init := ((⟨0, 0.0, 0.0⟩ : Interval), (⟨0, 0.0, 0.0⟩ : Interval)))
    (f := fun j s => (add s.1 (cterm wrl wrh wil wih frl frh fil fih j.toNat).1,
          add s.2 (cterm wrl wrh wil wih frl frh fil fih j.toNat).2))
    (fun k s => CloseG (imLo wrl wrh wil wih frl frh fil fih) (imHi wrl wrh wil wih frl frh fil fih)
        (imM wrl wrh wil wih frl frh fil fih) k s.2)
    ⟨rfl, zero_lit_value.1, zero_lit_value.1, nearG_zero _ _ _⟩
    (fun k s hk ih => by
      rw [toNat_toUInt64 hw64] at hk
      rw [ofNat_toNat (hk.trans hw64)]
      have hmk : psum (imM wrl wrh wil wih frl frh fil fih) (k + 1) ≤ 2 ^ 898 :=
        (psum_mag_mono hM hk).trans hm
      have hterm : imM wrl wrh wil wih frl frh fil fih k ≤ 2 ^ 898 := by
        have := psum_mag_nonneg hM k
        rw [psum_succ] at hmk
        linarith
      exact closeG_step hM (lt_of_lt_of_le hk hn) hmk ih
        (cterm_im_close wrl wrh wil wih frl frh fil fih hf hk hterm))
  rwa [toNat_toUInt64 hw64] at this

theorem reLow_eq :
    let n := wrl.size
    reLow (vec n wrl) (vec n wrh) (vec n wil) (vec n wih) (vec n frl) (vec n frh) (vec n fil)
      (vec n fih) = psum (reLo wrl wrh wil wih frl frh fil fih) n :=
  Fin.sum_univ_eq_sum_range (reLo wrl wrh wil wih frl frh fil fih) _

theorem reHigh_eq :
    let n := wrl.size
    reHigh (vec n wrl) (vec n wrh) (vec n wil) (vec n wih) (vec n frl) (vec n frh) (vec n fil)
      (vec n fih) = psum (reHi wrl wrh wil wih frl frh fil fih) n :=
  Fin.sum_univ_eq_sum_range (reHi wrl wrh wil wih frl frh fil fih) _

theorem reMag_eq :
    let n := wrl.size
    reMag (vec n wrl) (vec n wrh) (vec n wil) (vec n wih) (vec n frl) (vec n frh) (vec n fil)
      (vec n fih) = psum (reM wrl wrh wil wih frl frh fil fih) n :=
  Fin.sum_univ_eq_sum_range (reM wrl wrh wil wih frl frh fil fih) _

theorem imLow_eq :
    let n := wrl.size
    imLow (vec n wrl) (vec n wrh) (vec n wil) (vec n wih) (vec n frl) (vec n frh) (vec n fil)
      (vec n fih) = psum (imLo wrl wrh wil wih frl frh fil fih) n :=
  Fin.sum_univ_eq_sum_range (imLo wrl wrh wil wih frl frh fil fih) _

theorem imHigh_eq :
    let n := wrl.size
    imHigh (vec n wrl) (vec n wrh) (vec n wil) (vec n wih) (vec n frl) (vec n frh) (vec n fil)
      (vec n fih) = psum (imHi wrl wrh wil wih frl frh fil fih) n :=
  Fin.sum_univ_eq_sum_range (imHi wrl wrh wil wih frl frh fil fih) _

theorem imMag_eq :
    let n := wrl.size
    imMag (vec n wrl) (vec n wrh) (vec n wil) (vec n wih) (vec n frl) (vec n frh) (vec n fil)
      (vec n fih) = psum (imM wrl wrh wil wih frl frh fil fih) n :=
  Fin.sum_univ_eq_sum_range (imM wrl wrh wil wih frl frh fil fih) _

end Parts

/-! ### The result -/

theorem complexWeightedSum_of_valid {wrl wrh wil wih frl frh fil fih : Array Float}
    {rre rim : Float} (hv : validComplex wrl wrh wil wih frl frh fil fih rre rim = true) :
    complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim =
      (widen (complexLoop wrl wrh wil wih frl frh fil fih).1 rre,
        widen (complexLoop wrl wrh wil wih frl frh fil fih).2 rim) := by
  rw [complexWeightedSum_eq, ite_eq_left hv]

/-- **Distance.**  For fewer than `2^29` terms, the ends of an accepted real part lie within
`(n + 1) ((M + rre) 2^-49 + 2^-1071)` of `reLow - rre` and `reHigh + rre`, with `M = reMag`, and
those of an accepted imaginary part within `(n + 1) ((M' + rim) 2^-49 + 2^-1071)` of
`imLow - rim` and `imHigh + rim`, with `M' = imMag`. -/
theorem complexWeightedSum_near {wrl wrh wil wih frl frh fil fih : Array Float} {rre rim : Float}
    (h1 : wrl.size < 2 ^ 29) (h2 : wrh.size < 2 ^ 64) (h3 : wil.size < 2 ^ 64)
    (h4 : wih.size < 2 ^ 64) (h5 : frl.size < 2 ^ 64) (h6 : frh.size < 2 ^ 64)
    (h7 : fil.size < 2 ^ 64) (h8 : fih.size < 2 ^ 64) :
    let res := complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim
    let n := wrl.size
    let a := vec n wrl
    let b := vec n wrh
    let c := vec n wil
    let d := vec n wih
    let e := vec n frl
    let f := vec n frh
    let g := vec n fil
    let h := vec n fih
    (res.1.status = 0 →
      |value res.1.lo.toBits - (reLow a b c d e f g h - value rre.toBits)| ≤
        (n + 1) * ((reMag a b c d e f g h + value rre.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value res.1.hi.toBits - (reHigh a b c d e f g h + value rre.toBits)| ≤
        (n + 1) * ((reMag a b c d e f g h + value rre.toBits) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
    (res.2.status = 0 →
      |value res.2.lo.toBits - (imLow a b c d e f g h - value rim.toBits)| ≤
        (n + 1) * ((imMag a b c d e f g h + value rim.toBits) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
      |value res.2.hi.toBits - (imHigh a b c d e f g h + value rim.toBits)| ≤
        (n + 1) * ((imMag a b c d e f g h + value rim.toBits) / 2 ^ 49 + 1 / 2 ^ 1071)) := by
  intro res n a b c d e f g h
  have g1 : wrl.size < 2 ^ 64 := h1.trans (by norm_num)
  obtain ⟨s1, s2⟩ := complexWeightedSum_sound g1 h2 h3 h4 h5 h6 h7 h8 (rre := rre) (rim := rim)
  obtain ⟨n1, n2⟩ := complexLoop_near wrl wrh wil wih frl frh fil fih h1.le
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨hV, -⟩ := s1 h0
    have hv := (validComplex_iff g1 h2 h3 h4 h5 h6 h7 h8).mpr hV
    have hres := complexWeightedSum_of_valid hv
    have h' : (widen (complexLoop wrl wrh wil wih frl frh fil fih).1 rre).status = 0 := by
      have : res.1.status = 0 := h0
      rwa [show res = _ from hres] at this
    have := widenG_near (re_mags wrl wrh wil wih frl frh fil fih) h1 hV.2.1.2.2.2.1 hV.2.1.2.2.2.2.1 h' n1
    rw [← reLow_eq, ← reHigh_eq, ← reMag_eq] at this
    show |value res.1.lo.toBits - _| ≤ _ ∧ |value res.1.hi.toBits - _| ≤ _
    rw [show res = _ from hres]
    exact this
  · obtain ⟨hV, -⟩ := s2 h0
    have hv := (validComplex_iff g1 h2 h3 h4 h5 h6 h7 h8).mpr hV
    have hres := complexWeightedSum_of_valid hv
    have h' : (widen (complexLoop wrl wrh wil wih frl frh fil fih).2 rim).status = 0 := by
      have : res.2.status = 0 := h0
      rwa [show res = _ from hres] at this
    have := widenG_near (im_mags wrl wrh wil wih frl frh fil fih) h1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 h' n2
    rw [← imLow_eq, ← imHigh_eq, ← imMag_eq] at this
    show |value res.2.lo.toBits - _| ≤ _ ∧ |value res.2.hi.toBits - _| ≤ _
    rw [show res = _ from hres]
    exact this

/-- **Acceptance.**  For valid input of fewer than `2^29` terms, the real part is accepted when
`reMag + rre ≤ 2^898` and the imaginary part when `imMag + rim ≤ 2^898`. -/
theorem complexWeightedSum_accepts {wrl wrh wil wih frl frh fil fih : Array Float}
    {rre rim : Float} (hn : wrl.size < 2 ^ 29)
    (hV : ValidComplex wrl wrh wil wih frl frh fil fih rre rim) :
    let res := complexWeightedSum wrl wrh wil wih frl frh fil fih rre rim
    let n := wrl.size
    let a := vec n wrl
    let b := vec n wrh
    let c := vec n wil
    let d := vec n wih
    let e := vec n frl
    let f := vec n frh
    let g := vec n fil
    let h := vec n fih
    (reMag a b c d e f g h + value rre.toBits ≤ 2 ^ 898 → res.1.status = 0) ∧
      (imMag a b c d e f g h + value rim.toBits ≤ 2 ^ 898 → res.2.status = 0) := by
  intro res n a b c d e f g h
  have g1 : wrl.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨e0, ⟨e2, e3, e4, fr, hr, ha⟩, ⟨e6, e7, e8, fi, hi, hb⟩⟩ := hV
  have hv := (validComplex_iff g1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).mpr
    ⟨e0, ⟨e2, e3, e4, fr, hr, ha⟩, ⟨e6, e7, e8, fi, hi, hb⟩⟩
  have hf : FiniteParts wrl wrh wil wih frl frh fil fih := fun j hj => by
    obtain ⟨f1, f2, f5, f6, -⟩ := ha j hj
    obtain ⟨f3, f4, f7, f8, -⟩ := hb j (by omega)
    exact ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩
  have hres : res = _ := complexWeightedSum_of_valid hv
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hres]
    rw [reMag_eq] at hm
    have hM := psum_mag_nonneg (re_mags wrl wrh wil wih frl frh fil fih) wrl.size
    exact widenG_accepts (re_mags wrl wrh wil wih frl frh fil fih) hn fr hr hm
      (complexLoop_re_close wrl wrh wil wih frl frh fil fih hn.le hf (by linarith))
  · rw [hres]
    rw [imMag_eq] at hm
    have hM := psum_mag_nonneg (im_mags wrl wrh wil wih frl frh fil fih) wrl.size
    exact widenG_accepts (im_mags wrl wrh wil wih frl frh fil fih) hn fi hi hm
      (complexLoop_im_close wrl wrh wil wih frl frh fil fih hn.le hf (by linarith))

end Library.Numerics.LinearAlgebra.Interval.Contraction
