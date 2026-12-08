module

public import Library.Numerics.Integration.Gauss.Accept
public import Library.Numerics.Integration.Fourier.Width

@[expose] public section

/-!
The widths of the node intervals and the distance of the rule's result.  `gaussNode_width` bounds
the width of an accepted node interval by `(|x| + |y|) 2^-48 + 2^-1066` for the cell `[x, y]`,
through the widths and magnitudes of the steps: `add_width` and `sub_width` from the outward sums'
distances `outAdd_near` and `outSub_near`, and the Fourier coefficient family's `mul_width` for the
products.  `average_near` places the ends of a cell's average within `μ 2^-49 + 2^-1072` of the
means of the two lower and the two upper ends, `cellGauss_upper` and `gaussRemainder_upper` bound
the rounded remainder from above by `R (1 + 2^-20) + N 2^-559`, and `gaussLegendre2_near` combines
them with the quadrature contractions' `weightedSum_near` and the panel integrator's
`widths_ends_near` into the distance `gaussDist` of the result's ends from `gaussLow - R` and
`gaussHigh + R`.
-/

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.Polynomial.Rounding
open Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)
open Library.Numerics.Integration.Fourier (wd mg mul_width)
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)
open MeasureTheory Set

set_option exponentiation.threshold 4096

/-! ### Sums and differences -/

theorem abs_add_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B := by
  have := abs_le.mp ha
  have := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_sub_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  have := abs_le.mp ha
  have := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The end `r` of an outward operation within `|z| 2^-51 + 2^-1074` of `z`, with `|z| ≤ M`, is at
most `M (1 + 2^-51) + 2^-1074` in magnitude. -/
theorem end_abs_le {r z M : ℝ} (hz : |z| ≤ M) (h : |r - z| ≤ |z| / 2 ^ 51 + 1 / 2 ^ 1074) :
    |r| ≤ M * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
  have := abs_le.mp h
  have := abs_le.mp hz
  have h0 : 0 ≤ |z| := abs_nonneg z
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- An accepted sum of intervals is at most `wd X + wd Y + 2 ((mg X + mg Y) 2^-51 + 2^-1074)` wide
and at most `(mg X + mg Y) (1 + 2^-51) + 2^-1074` in magnitude. -/
theorem add_width {X Y : Interval} (h : (add X Y).status = 0) :
    wd (add X Y) ≤ wd X + wd Y + 2 * ((mg X + mg Y) / 2 ^ 51 + 1 / 2 ^ 1074) ∧
      mg (add X Y) ≤ (mg X + mg Y) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
  have e : add X Y = join (X.status == 0 && Y.status == 0) (outAdd false X.lo Y.lo)
      (outAdd true X.hi Y.hi) := rfl
  rw [e] at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  rw [he]
  have n1 := outAdd_near hl
  have n2 := outAdd_near hh
  have a1 : |value X.lo.toBits + value Y.lo.toBits| ≤ mg X + mg Y :=
    abs_add_le_of (le_max_left _ _) (le_max_left _ _)
  have a2 : |value X.hi.toBits + value Y.hi.toBits| ≤ mg X + mg Y :=
    abs_add_le_of (le_max_right _ _) (le_max_right _ _)
  have b1 := end_abs_le a1 n1
  have b2 := end_abs_le a2 n2
  have l1 := abs_le.mp n1
  have l2 := abs_le.mp n2
  refine ⟨?_, max_le b1 b2⟩
  simp only [wd]
  linarith

/-- An accepted difference of intervals is at most `wd X + wd Y + 2 ((mg X + mg Y) 2^-51 + 2^-1074)`
wide and at most `(mg X + mg Y) (1 + 2^-51) + 2^-1074` in magnitude. -/
theorem sub_width {X Y : Interval} (h : (sub X Y).status = 0) :
    wd (sub X Y) ≤ wd X + wd Y + 2 * ((mg X + mg Y) / 2 ^ 51 + 1 / 2 ^ 1074) ∧
      mg (sub X Y) ≤ (mg X + mg Y) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
  have e : sub X Y = join (X.status == 0 && Y.status == 0) (outSub false X.lo Y.hi)
      (outSub true X.hi Y.lo) := rfl
  rw [e] at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  rw [he]
  have n1 := Library.Numerics.LinearAlgebra.Interval.Contraction.outSub_near hl
  have n2 := Library.Numerics.LinearAlgebra.Interval.Contraction.outSub_near hh
  have a1 : |value X.lo.toBits - value Y.hi.toBits| ≤ mg X + mg Y :=
    abs_sub_le_of (le_max_left _ _) (le_max_right _ _)
  have a2 : |value X.hi.toBits - value Y.lo.toBits| ≤ mg X + mg Y :=
    abs_sub_le_of (le_max_right _ _) (le_max_left _ _)
  have b1 := end_abs_le a1 n1
  have b2 := end_abs_le a2 n2
  have l1 := abs_le.mp n1
  have l2 := abs_le.mp n2
  refine ⟨?_, max_le b1 b2⟩
  simp only [wd]
  linarith

theorem wd_nonneg_of_contains {X : Interval} {t : ℝ} (h : Contains X t) : 0 ≤ wd X := by
  obtain ⟨-, -, -, l1, l2⟩ := h
  simp only [wd]
  linarith

/-! ### The node intervals -/

theorem gqI_facts : wd gqI = 1 / 2 ^ 53 ∧ 0 ≤ mg gqI ∧ mg gqI ≤ 0.578 := by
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
  have e1 : value gqI.lo.toBits = 5200308914369308 / 2 ^ 53 := by
    show value (Float.ofBits 0x3FE279A74590331C).toBits = _; rw [hlo, vlo]
  have e2 : value gqI.hi.toBits = 5200308914369309 / 2 ^ 53 := by
    show value (Float.ofBits 0x3FE279A74590331D).toBits = _; rw [hhi, vhi]
  refine ⟨by simp only [wd]; rw [e1, e2]; norm_num, (abs_nonneg _).trans (le_max_left _ _), ?_⟩
  simp only [mg]; rw [e1, e2]
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> norm_num

theorem word_facts (x : Float) :
    wd (⟨0, x, x⟩ : Interval) = 0 ∧ mg (⟨0, x, x⟩ : Interval) = |value x.toBits| := by
  simp only [wd, mg, sub_self, max_self]
  exact ⟨trivial, trivial⟩

theorem half_facts : wd (point 0.5) = 0 ∧ mg (point 0.5) = 1 / 2 := by
  rw [point_eq_of half_value.1]
  simp only [wd, mg, sub_self, max_self, half_value.2]
  exact ⟨trivial, abs_of_pos (by norm_num)⟩

/-- The arithmetic of a node interval's width. -/
theorem node_arith {X Y wA mA wC mC wS mS wG mG wE mE wN g : ℝ} (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hA : wA ≤ 0 + 0 + 2 * ((X + Y) / 2 ^ 51 + 1 / 2 ^ 1074))
    (hmA : mA ≤ (X + Y) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074)
    (hC : wC ≤ mA * 0 + wA * (1 / 2) + 2 * (mA * (1 / 2) / 2 ^ 51 + 1 / 2 ^ 1073))
    (hmC : mC ≤ mA * (1 / 2) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073)
    (hS : wS ≤ 0 + 0 + 2 * ((Y + X) / 2 ^ 51 + 1 / 2 ^ 1074))
    (hmS : mS ≤ (Y + X) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074)
    (hG : wG ≤ mS * 0 + wS * (1 / 2) + 2 * (mS * (1 / 2) / 2 ^ 51 + 1 / 2 ^ 1073))
    (hmG : mG ≤ mS * (1 / 2) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073)
    (hE : wE ≤ mG * (1 / 2 ^ 53) + wG * g + 2 * (mG * g / 2 ^ 51 + 1 / 2 ^ 1073))
    (hmE : mE ≤ mG * g * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073)
    (g1 : g ≤ 0.578) (wG0 : 0 ≤ wG) (mG0 : 0 ≤ mG)
    (hN : wN ≤ wC + wE + 2 * ((mC + mE) / 2 ^ 51 + 1 / 2 ^ 1074)) :
    wN ≤ (X + Y) / 2 ^ 48 + 1 / 2 ^ 1066 := by
  have p1 := mul_le_mul_of_nonneg_left g1 wG0
  have p2 := mul_le_mul_of_nonneg_left g1 mG0
  have p3 : mG * g * (1 + 1 / 2 ^ 51) ≤ mG * 0.578 * (1 + 1 / 2 ^ 51) :=
    mul_le_mul_of_nonneg_right p2 (by norm_num)
  linarith

/-- The width of a node interval from the widths of its two parts, the center and the offset. -/
theorem node_parts_width {x y : Float} (fx : Finite x.toBits) (fy : Finite y.toBits)
    (hC : (mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5)).status = 0)
    (hE : (mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI).status = 0) {wN : ℝ}
    (bN : wN ≤ wd (mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5)) +
        wd (mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI) +
      2 * ((mg (mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5)) +
        mg (mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI)) / 2 ^ 51 + 1 / 2 ^ 1074)) :
    wN ≤ (|value x.toBits| + |value y.toBits|) / 2 ^ 48 + 1 / 2 ^ 1066 := by
  have hA := (mul_sound hC).1
  have hH := (mul_sound hC).2.1
  have hG := (mul_sound hE).1
  have hS := (mul_sound hG).1
  have cP : Contains (⟨0, x, x⟩ : Interval) (value x.toBits) := ⟨rfl, fx, fx, le_rfl, le_rfl⟩
  have cQ : Contains (⟨0, y, y⟩ : Interval) (value y.toBits) := ⟨rfl, fy, fy, le_rfl, le_rfl⟩
  have cA := (add_sound hA).2.2 _ _ cP cQ
  have cS := (sub_sound hS).2.2 _ _ cQ cP
  have cG := (mul_sound hG).2.2 _ _ cS (encloses_half hH)
  have wA0 := wd_nonneg_of_contains cA
  have wG0 := wd_nonneg_of_contains cG
  obtain ⟨wP, mP⟩ := word_facts x
  obtain ⟨wQ, mQ⟩ := word_facts y
  obtain ⟨wH, mH⟩ := half_facts
  obtain ⟨wq, -, mq1⟩ := gqI_facts
  obtain ⟨bA, bmA⟩ := add_width hA
  obtain ⟨bC, bmC⟩ := mul_width hC
  obtain ⟨bS, bmS⟩ := sub_width hS
  obtain ⟨bG, bmG⟩ := mul_width hG
  obtain ⟨bE, bmE⟩ := mul_width hE
  rw [wP, wQ, mP, mQ] at bA
  rw [mP, mQ] at bmA
  rw [wP, wQ, mP, mQ] at bS
  rw [mP, mQ] at bmS
  rw [wH, mH, abs_zero, abs_of_nonneg wA0] at bC
  rw [mH] at bmC
  rw [wH, mH, abs_zero, abs_of_nonneg (wd_nonneg_of_contains cS)] at bG
  rw [mH] at bmG
  rw [wq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53), abs_of_nonneg wG0] at bE
  have mG0 : 0 ≤ mg (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) :=
    (abs_nonneg _).trans (le_max_left _ _)
  exact node_arith (abs_nonneg _) (abs_nonneg _) bA bmA bC bmC bS bmS bG bmG bE bmE mq1 wG0
    mG0 bN

/-- **The width of a node interval.**  An accepted node interval of the cell `[x, y]` is at most
`(|x| + |y|) 2^-48 + 2^-1066` wide. -/
theorem gaussNode_width {x y : Float} (fx : Finite x.toBits) (fy : Finite y.toBits) (s : Bool)
    (h : (gaussNode x y s).status = 0) :
    wd (gaussNode x y s) ≤ (|value x.toBits| + |value y.toBits|) / 2 ^ 48 + 1 / 2 ^ 1066 := by
  cases s
  · have e : gaussNode x y false = sub (mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5))
        (mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI) := rfl
    rw [e] at h ⊢
    exact node_parts_width fx fy (sub_sound h).1 (sub_sound h).2.1 (sub_width h).1
  · have e : gaussNode x y true = add (mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5))
        (mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI) := rfl
    rw [e] at h ⊢
    exact node_parts_width fx fy (add_sound h).1 (add_sound h).2.1 (add_width h).1

/-- On an accepted result of `gaussNodes`, entry `2i + s` is the node interval `gaussNode` of cell
`i`, which is accepted, and the mesh is `ValidPoints`. -/
theorem gaussNodes_get {xs : Array Float} (h1 : xs.size < 2 ^ 32) (h : (gaussNodes xs).status = 0)
    {i : ℕ} (hi : i < xs.size - 1) (s : Bool) :
    ValidPoints xs ∧ (gaussNode xs[i]! xs[i + 1]! s).status = 0 ∧
      (gaussNodes xs).lo[2 * i + if s then 1 else 0]! = (gaussNode xs[i]! xs[i + 1]! s).lo ∧
      (gaussNodes xs).hi[2 * i + if s then 1 else 0]! = (gaussNode xs[i]! xs[i + 1]! s).hi := by
  have h64 : xs.size < 2 ^ 64 := h1.trans (by norm_num)
  obtain ⟨d1, d2, d3⟩ := node_index (i := i) (by omega) s
  have hk : 2 * i + (if s then 1 else 0) < 2 * (xs.size - 1) := by split_ifs <;> omega
  generalize 2 * i + (if s then 1 else 0) = k at d1 d2 d3 hk ⊢
  rw [gaussNodes_eq] at h ⊢
  split_ifs at h ⊢ with hv ha
  · have hP := (validPoints_iff h64).mp hv
    have hn : (2 * (xs.size.toUInt64 - 1)).toNat = 2 * (xs.size - 1) := by
      rw [UInt64.toNat_mul, toNat_sub_one h64 hP.1]; simp; omega
    have hacc := allAccepted_iff.mp ha
    rw [hn] at hacc
    have hj : k < (2 * (xs.size.toUInt64 - 1)).toNat := by rw [hn]; exact hk
    have hs := hacc _ hk
    rw [LeanExe.Dialect.build_get hj, d1, d2, d3] at hs
    refine ⟨hP, hs, ?_, ?_⟩
    · rw [LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), LeanExe.Dialect.build_get hj,
        d1, d2, d3]
    · rw [LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), LeanExe.Dialect.build_get hj,
        d1, d2, d3]
  · simp at h
  · simp at h

/-- **The widths of the node intervals.**  Each interval of an accepted result of `gaussNodes` for
the cell `[xᵢ, xᵢ₊₁]` is at most `(|xᵢ| + |xᵢ₊₁|) 2^-48 + 2^-1066` wide. -/
theorem gaussNodes_width {xs : Array Float} (h1 : xs.size < 2 ^ 32)
    (h : (gaussNodes xs).status = 0) :
    ∀ i < xs.size - 1,
      value (gaussNodes xs).hi[2 * i]!.toBits - value (gaussNodes xs).lo[2 * i]!.toBits ≤
          (|node xs i| + |node xs (i + 1)|) / 2 ^ 48 + 1 / 2 ^ 1066 ∧
        value (gaussNodes xs).hi[2 * i + 1]!.toBits -
            value (gaussNodes xs).lo[2 * i + 1]!.toBits ≤
          (|node xs i| + |node xs (i + 1)|) / 2 ^ 48 + 1 / 2 ^ 1066 := by
  intro i hi
  have hw : ∀ s : Bool,
      value (gaussNodes xs).hi[2 * i + if s then 1 else 0]!.toBits -
          value (gaussNodes xs).lo[2 * i + if s then 1 else 0]!.toBits ≤
        (|node xs i| + |node xs (i + 1)|) / 2 ^ 48 + 1 / 2 ^ 1066 := fun s => by
    obtain ⟨hP, hs, el, eh⟩ := gaussNodes_get h1 h hi s
    rw [el, eh]
    exact gaussNode_width (hP.2.1 i (by omega)) (hP.2.1 (i + 1) (by omega)) s hs
  exact ⟨by simpa using hw false, by simpa using hw true⟩

/-! ### The averages -/

/-- The ends of an accepted average of `[l1, h1]` and `[l2, h2]` lie within `μ 2^-49 + 2^-1072` of
`(l1 + l2)/2` and `(h1 + h2)/2`, for `μ = (max(|l1|, |h1|) + max(|l2|, |h2|))/2`. -/
theorem average_near {l1 h1 l2 h2 : Float} (h : (average l1 h1 l2 h2).status = 0)
    (f1 : Finite l1.toBits) (g1 : Finite h1.toBits) (f2 : Finite l2.toBits)
    (g2 : Finite h2.toBits) (o1 : value l1.toBits ≤ value h1.toBits)
    (o2 : value l2.toBits ≤ value h2.toBits) :
    |value (average l1 h1 l2 h2).lo.toBits - (value l1.toBits + value l2.toBits) / 2| ≤
        (max |value l1.toBits| |value h1.toBits| + max |value l2.toBits| |value h2.toBits|) / 2 /
          2 ^ 49 + 1 / 2 ^ 1072 ∧
      |value (average l1 h1 l2 h2).hi.toBits - (value h1.toBits + value h2.toBits) / 2| ≤
        (max |value l1.toBits| |value h1.toBits| + max |value l2.toBits| |value h2.toBits|) / 2 /
          2 ^ 49 + 1 / 2 ^ 1072 := by
  have e : average l1 h1 l2 h2 = mul (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩) (point 0.5) := rfl
  rw [e] at h ⊢
  have hA := (mul_sound h).1
  have eA : add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩ =
      join ((⟨0, l1, h1⟩ : Interval).status == 0 && (⟨0, l2, h2⟩ : Interval).status == 0)
        (outAdd false l1 l2) (outAdd true h1 h2) := rfl
  have hA' := hA
  rw [eA] at hA'
  obtain ⟨-, sl, sh, ej⟩ := join_accepted hA'
  have cA := (add_sound hA).2.2 _ _ (⟨rfl, f1, g1, le_rfl, o1⟩ : Contains ⟨0, l1, h1⟩ _)
    (⟨rfl, f2, g2, le_rfl, o2⟩ : Contains ⟨0, l2, h2⟩ _)
  have oA := cA.2.2.2.1.trans cA.2.2.2.2
  obtain ⟨-, bmA⟩ := add_width hA
  obtain ⟨n1, n2⟩ := mul_near h
  have hH : point 0.5 = ⟨0, 0.5, 0.5⟩ := point_eq_of half_value.1
  have hm : mag2 (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩) (point 0.5) =
      mg (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩) * mg (point 0.5) := rfl
  rw [hm, half_facts.2] at n1 n2
  rw [hH] at n1 n2 ⊢
  simp only [half_value.2] at n1 n2
  have pl : prodLow (value (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).lo.toBits)
      (value (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).hi.toBits) (1 / 2) (1 / 2) =
      value (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).lo.toBits * (1 / 2) := by
    simp only [prodLow, min_self]
    exact min_eq_left (mul_le_mul_of_nonneg_right oA (by norm_num))
  have ph : prodHigh (value (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).lo.toBits)
      (value (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).hi.toBits) (1 / 2) (1 / 2) =
      value (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).hi.toBits * (1 / 2) := by
    simp only [prodHigh, max_self]
    exact max_eq_right (mul_le_mul_of_nonneg_right oA (by norm_num))
  rw [pl] at n1
  rw [ph] at n2
  have elo : (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).lo = (outAdd false l1 l2).value := by rw [eA, ej]
  have ehi : (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩).hi = (outAdd true h1 h2).value := by rw [eA, ej]
  have r1 := outAdd_near sl
  have r2 := outAdd_near sh
  rw [← elo] at r1
  rw [← ehi] at r2
  have q1 : |value l1.toBits + value l2.toBits| ≤
      max |value l1.toBits| |value h1.toBits| + max |value l2.toBits| |value h2.toBits| :=
    abs_add_le_of (le_max_left _ _) (le_max_left _ _)
  have q2 : |value h1.toBits + value h2.toBits| ≤
      max |value l1.toBits| |value h1.toBits| + max |value l2.toBits| |value h2.toBits| :=
    abs_add_le_of (le_max_right _ _) (le_max_right _ _)
  have mA : mg (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩) ≤
      (max |value l1.toBits| |value h1.toBits| + max |value l2.toBits| |value h2.toBits|) *
        (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := bmA
  have a1 := abs_le.mp n1
  have a2 := abs_le.mp n2
  have b1 := abs_le.mp r1
  have b2 := abs_le.mp r2
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-! ### The remainder from above -/

theorem c4320_upper : value c4320.toBits ≤ 1 / 4320 * (1 + 1 / 2 ^ 54) := by
  have hb : c4320.toBits = 0x3F2E573AC901E574 := toBits_ofBits_of_finite (by decide)
  have hs : Wasm.IEEE64.scaledValue 0x3F2E573AC901E574 = 8540159293384052 * 2 ^ 1009 := by
    decide +kernel
  rw [hb]; simp only [value, hs]; push_cast; norm_num

/-- One rounded product from above: for `0 ≤ x ≤ X + dx` and `0 ≤ y ≤ Y + dy`, a value within
`x y 2^-51 + 2^-1073` of `x y` is at most `X Y (1 + 2^-51)` plus the propagated `dx` and `dy`. -/
theorem mul_up_step {x y X Y dx dy w : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (X0 : 0 ≤ X) (dx0 : 0 ≤ dx)
    (hx : x ≤ X + dx) (hy : y ≤ Y + dy)
    (hw : |w - x * y| ≤ |x * y| / 2 ^ 51 + 1 / 2 ^ 1073) :
    w ≤ X * Y * (1 + 1 / 2 ^ 51) +
      ((X * dy + dx * Y + dx * dy) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) := by
  rw [abs_of_nonneg (mul_nonneg x0 y0)] at hw
  have p := mul_le_mul hx hy y0 (add_nonneg X0 dx0)
  have q := (abs_le.mp hw).2
  have p' := mul_le_mul_of_nonneg_right p (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 51)
  linarith

/-- The arithmetic of a cell's remainder from above. -/
theorem cell_chain {sv m c D D2 D4 D5 P Q : ℝ} (s0 : 0 ≤ sv) (s1 : sv ≤ 2 ^ 101) (hm0 : 0 ≤ m)
    (hm : m ≤ 2 ^ 100) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 4320 * (1 + 1 / 2 ^ 54))
    (uD : sv ≤ D) (nD : |D - sv| ≤ |sv| / 2 ^ 51 + 1 / 2 ^ 1074)
    (uD2 : D * D ≤ D2) (nD2 : |D2 - D * D| ≤ |D * D| / 2 ^ 51 + 1 / 2 ^ 1073)
    (uD4 : D2 * D2 ≤ D4) (nD4 : |D4 - D2 * D2| ≤ |D2 * D2| / 2 ^ 51 + 1 / 2 ^ 1073)
    (uD5 : D4 * D ≤ D5) (nD5 : |D5 - D4 * D| ≤ |D4 * D| / 2 ^ 51 + 1 / 2 ^ 1073)
    (uP : m * D5 ≤ P) (nP : |P - m * D5| ≤ |m * D5| / 2 ^ 51 + 1 / 2 ^ 1073)
    (nQ : |Q - P * c| ≤ |P * c| / 2 ^ 51 + 1 / 2 ^ 1073) :
    Q ≤ m * sv ^ 5 / 4320 * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 560 := by
  rw [abs_of_nonneg s0] at nD
  have D0 : 0 ≤ D := s0.trans uD
  obtain ⟨X1, hX1⟩ : ∃ X1 : ℝ, X1 = sv * (1 + 1 / 2 ^ 51) := ⟨_, rfl⟩
  have X10 : 0 ≤ X1 := by rw [hX1]; positivity
  have X1b : X1 ≤ 2 ^ 102 := by rw [hX1]; linarith
  have bD : D ≤ X1 + 1 / 2 ^ 1074 := by rw [hX1]; linarith [(abs_le.mp nD).2]
  have D20 : 0 ≤ D2 := (mul_nonneg D0 D0).trans uD2
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℝ, X2 = X1 * X1 * (1 + 1 / 2 ^ 51) := ⟨_, rfl⟩
  have X20 : 0 ≤ X2 := by rw [hX2]; positivity
  have X2b : X2 ≤ 2 ^ 205 := by
    have := mul_le_mul X1b X1b X10 (by norm_num)
    rw [hX2]; nlinarith
  have bD2 : D2 ≤ X2 + 1 / 2 ^ 969 := by
    have := mul_up_step D0 D0 X10 (by norm_num) bD bD nD2
    rw [hX2]; linarith
  have D40 : 0 ≤ D4 := (mul_nonneg D20 D20).trans uD4
  obtain ⟨X4, hX4⟩ : ∃ X4 : ℝ, X4 = X2 * X2 * (1 + 1 / 2 ^ 51) := ⟨_, rfl⟩
  have X40 : 0 ≤ X4 := by rw [hX4]; positivity
  have X4b : X4 ≤ 2 ^ 411 := by
    have := mul_le_mul X2b X2b X20 (by norm_num)
    rw [hX4]; nlinarith
  have bD4 : D4 ≤ X4 + 1 / 2 ^ 762 := by
    have := mul_up_step D20 D20 X20 (by norm_num) bD2 bD2 nD4
    rw [hX4]; linarith
  have D50 : 0 ≤ D5 := (mul_nonneg D40 D0).trans uD5
  obtain ⟨X5, hX5⟩ : ∃ X5 : ℝ, X5 = X4 * X1 * (1 + 1 / 2 ^ 51) := ⟨_, rfl⟩
  have bD5 : D5 ≤ X5 + 1 / 2 ^ 659 := by
    have := mul_up_step D40 D0 X40 (by norm_num) bD4 bD nD5
    rw [hX5]; linarith
  have P0 : 0 ≤ P := (mul_nonneg hm0 D50).trans uP
  obtain ⟨Xp, hXp⟩ : ∃ Xp : ℝ, Xp = m * X5 * (1 + 1 / 2 ^ 51) := ⟨_, rfl⟩
  have bP : P ≤ Xp + 1 / 2 ^ 558 := by
    have := mul_up_step hm0 D50 hm0 le_rfl (by linarith : m ≤ m + 0) bD5 nP
    have : m * (1 / 2 ^ 659) ≤ 2 ^ 100 * (1 / 2 ^ 659) := mul_le_mul_of_nonneg_right hm (by norm_num)
    rw [hXp]; linarith
  have Xp0 : 0 ≤ Xp := by rw [hXp, hX5]; positivity
  have bQ := mul_up_step P0 hc0 Xp0 (by norm_num) bP (by linarith : c ≤ c + 0) nQ
  have ekey : Xp * c * (1 + 1 / 2 ^ 51) = m * sv ^ 5 * (c * (1 + 1 / 2 ^ 51) ^ 11) := by
    rw [hXp, hX5, hX4, hX2, hX1]; ring
  have hcE : c * (1 + 1 / 2 ^ 51) ^ 11 ≤ 1 / 4320 * (1 + 1 / 2 ^ 47) := by
    have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (1 + 1 / 2 ^ 51) ^ 11)
    have h11 : (1 / 4320 * (1 + 1 / 2 ^ 54)) * (1 + 1 / 2 ^ 51 : ℝ) ^ 11 ≤
        1 / 4320 * (1 + 1 / 2 ^ 47) := by norm_num
    linarith
  have hms : 0 ≤ m * sv ^ 5 := mul_nonneg hm0 (by positivity)
  have fin := mul_le_mul_of_nonneg_left hcE hms
  have e2 : m * sv ^ 5 * (1 / 4320 * (1 + 1 / 2 ^ 47)) = m * sv ^ 5 / 4320 * (1 + 1 / 2 ^ 47) := by
    ring
  have : 1 / 2 ^ 558 * c ≤ 1 / 2 ^ 558 * (1 / 4320 * (1 + 1 / 2 ^ 54)) :=
    mul_le_mul_of_nonneg_left hc (by norm_num)
  linarith

/-- **A cell's remainder from above.**  For a cell `[x, y]` within `[-2^100, 2^100]` and
`0 ≤ m ≤ 2^100`, an accepted bound of the cell's remainder is at most
`m (y - x)⁵ / 4320 (1 + 2^-47) + 2^-560`. -/
theorem cellGauss_upper {x y m : Float} (h : (cellGauss x y m).status = 0)
    (hxy : value x.toBits ≤ value y.toBits) (hm0 : 0 ≤ value m.toBits)
    (hx : |value x.toBits| ≤ 2 ^ 100) (hy : |value y.toBits| ≤ 2 ^ 100)
    (hm : value m.toBits ≤ 2 ^ 100) :
    value (cellGauss x y m).value.toBits ≤
      value m.toBits * (value y.toBits - value x.toBits) ^ 5 / 4320 * (1 + 1 / 2 ^ 47) +
        1 / 2 ^ 560 := by
  obtain ⟨d, d2, d4, d5, p, q, e1, e2, e3, e4, e5, e6, ec⟩ := cellGauss_steps x y m
  rw [ec] at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    subst e1 e2 e3 e4 e5 e6
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    exact cell_chain (by linarith) (by linarith) hm0 hm
      (le_trans (by norm_num) c4320_value.2) c4320_upper
      (outSub_up c1).2 (Library.Numerics.LinearAlgebra.Interval.Contraction.outSub_near c1)
      (outMul_up c2).2 (outMul_near c2) (outMul_up c3).2 (outMul_near c3)
      (outMul_up c4).2 (outMul_near c4) (outMul_up c5).2 (outMul_near c5) (outMul_near c6)
  · simp at h

/-- One rounded addition of the remainder's sum. -/
theorem sum_step {k Q c s q w : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 2 ^ 29) (Q0 : 0 ≤ Q) (c0 : 0 ≤ c)
    (s0 : 0 ≤ s) (q0 : 0 ≤ q) (hs : s ≤ (1 + 2 * k / 2 ^ 51) * Q + 2 * k / 2 ^ 1074) (hq : q ≤ c)
    (hw : |w - (s + q)| ≤ |s + q| / 2 ^ 51 + 1 / 2 ^ 1074) :
    w ≤ (1 + 2 * (k + 1) / 2 ^ 51) * (Q + c) + 2 * (k + 1) / 2 ^ 1074 := by
  rw [abs_of_nonneg (add_nonneg s0 q0)] at hw
  have h1 := (abs_le.mp hw).2
  have p1 : k * Q ≤ 2 ^ 29 * Q := mul_le_mul_of_nonneg_right k1 Q0
  have p2 : 0 ≤ k * c := mul_nonneg k0 c0
  linarith

/-- **The remainder's sum from above.**  For `n ≤ 2^29` cells within `[-2^100, 2^100]` with bounds
`0 ≤ m4[i] ≤ 2^100`, an accepted bound of the remainders is at most
`(1 + 2^-20) Σᵢ m4[i] hᵢ⁵/4320 + n 2^-559`. -/
theorem gaussRemainder_upper {xs m4 : Array Float} {n : UInt64} (hn : n.toNat ≤ 2 ^ 29)
    (hc : GaussFacts xs m4 n.toNat)
    (hb : ∀ i < n.toNat, |value xs[i]!.toBits| ≤ 2 ^ 100 ∧ |value xs[i + 1]!.toBits| ≤ 2 ^ 100 ∧
      value m4[i]!.toBits ≤ 2 ^ 100)
    (h : (gaussRemainder xs m4 n).status = 0) :
    value (gaussRemainder xs m4 n).value.toBits ≤
      gaussRemainderReal xs m4 n.toNat * (1 + 1 / 2 ^ 20) + n.toNat / 2 ^ 559 := by
  have hn64 : n.toNat < 2 ^ 64 := n.toNat_lt
  set Q : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k,
    (value m4[i]!.toBits * width xs i ^ 5 / 4320 * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 560) with hQ
  have term0 : ∀ i < n.toNat,
      0 ≤ value m4[i]!.toBits * width xs i ^ 5 / 4320 * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 560 :=
    fun i hi => by
      obtain ⟨-, -, -, l1, l2⟩ := hc i hi
      have : 0 ≤ width xs i := by unfold width; linarith
      positivity
  have hQ0 : ∀ k ≤ n.toNat, 0 ≤ Q k := fun k hk =>
    Finset.sum_nonneg fun i hi => term0 i (by have := Finset.mem_range.mp hi; omega)
  rw [gaussRemainder_eq] at h ⊢
  have key := LeanExe.Dialect.loop_induction (n := n) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      if s.status == 0 && (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).status == 0
      then outAdd true s.value (cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!).value
      else ⟨1, 0.0⟩)
    (fun k s => k ≤ n.toNat → s.status = 0 → 0 ≤ value s.value.toBits ∧
      value s.value.toBits ≤ (1 + 2 * k / 2 ^ 51) * Q k + 2 * k / 2 ^ 1074)
    (fun _ _ => ⟨by rw [zero_lit_value.2], by simp [hQ, zero_lit_value.2]⟩)
    (fun k s hk ih hkn hs => by
      rw [ofNat_toNat (by omega), ofNat_succ_toNat (by omega)] at hs ⊢
      split_ifs at hs ⊢ with hcd
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcd
        obtain ⟨s0, su⟩ := ih (by omega) hcd.1
        obtain ⟨-, -, -, l1, l2⟩ := hc k hk
        obtain ⟨bx, by', bm⟩ := hb k hk
        obtain ⟨-, lq⟩ := cellGauss_lower hcd.2 l1 l2
        have uq := cellGauss_upper hcd.2 l1 l2 bx by' bm
        have un := (outAdd_up hs).2
        have nn := outAdd_near hs
        have w0 : 0 ≤ value xs[k + 1]!.toBits - value xs[k]!.toBits := by
          have : node xs k ≤ node xs (k + 1) := l1
          unfold node at this
          linarith
        have r0 : 0 ≤ value m4[k]!.toBits * (value xs[k + 1]!.toBits - value xs[k]!.toBits) ^ 5 /
            4320 := by positivity
        have q0 := r0.trans lq
        refine ⟨by linarith, ?_⟩
        have eQ : Q (k + 1) = Q k +
            (value m4[k]!.toBits * width xs k ^ 5 / 4320 * (1 + 1 / 2 ^ 47) + 1 / 2 ^ 560) := by
          simp only [hQ]
          rw [Finset.sum_range_succ]
        rw [eQ]
        push_cast
        have hk1 : (k : ℝ) ≤ 2 ^ 29 := by exact_mod_cast (show k ≤ 2 ^ 29 by omega)
        exact sum_step (Nat.cast_nonneg k) hk1 (hQ0 k hk.le) (term0 k hk) s0 q0 su uq nn
      · simp at hs)
  have hb' := key le_rfl h
  have hR : Q n.toNat = gaussRemainderReal xs m4 n.toNat * (1 + 1 / 2 ^ 47) +
      n.toNat / 2 ^ 560 := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [gaussRemainderReal, Finset.sum_mul]
    ring
  rw [hR] at hb'
  have hNr : (n.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  have hR0 : 0 ≤ gaussRemainderReal xs m4 n.toNat :=
    Finset.sum_nonneg fun i hi => by
      obtain ⟨-, -, -, l1, l2⟩ := hc i (Finset.mem_range.mp hi)
      have : 0 ≤ width xs i := by unfold width; linarith
      positivity
  have p1 : (n.toNat : ℝ) * gaussRemainderReal xs m4 n.toNat ≤
      2 ^ 29 * gaussRemainderReal xs m4 n.toNat := mul_le_mul_of_nonneg_right hNr hR0
  have p2 : (n.toNat : ℝ) * n.toNat ≤ 2 ^ 29 * n.toNat := mul_le_mul_of_nonneg_right hNr hN0
  nlinarith

/-! ### The distance of the rule -/

/-- The entries of the averages' arrays: entry `i` is the average of cell `i`'s two intervals. -/
theorem avg_entry {flo fhi : Array Float} {N : ℕ} (hN : N < 2 ^ 32) {i : ℕ} (hi : i < N) :
    (avgCells flo fhi N.toUInt64)[i]! =
        average flo[2 * i]! fhi[2 * i]! flo[2 * i + 1]! fhi[2 * i + 1]! ∧
      (avgLo flo fhi N.toUInt64)[i]! =
        (average flo[2 * i]! fhi[2 * i]! flo[2 * i + 1]! fhi[2 * i + 1]!).lo ∧
      (avgHi flo fhi N.toUInt64)[i]! =
        (average flo[2 * i]! fhi[2 * i]! flo[2 * i + 1]! fhi[2 * i + 1]!).hi := by
  have hnn : N.toUInt64.toNat = N := toNat_toUInt64 (by omega)
  have hi' : i < N.toUInt64.toNat := by rw [hnn]; exact hi
  have hget : (avgCells flo fhi N.toUInt64)[i]! =
      average flo[2 * i]! fhi[2 * i]! flo[2 * i + 1]! fhi[2 * i + 1]! := by
    rw [avgCells, LeanExe.Dialect.build_get hi', cellAverage, (cell_index (by omega)).1,
      (cell_index (by omega)).2]
  have e1 : (avgLo flo fhi N.toUInt64)[i]! =
      (avgCells flo fhi N.toUInt64)[(UInt64.ofNat i).toNat]!.lo := LeanExe.Dialect.build_get hi'
  have e2 : (avgHi flo fhi N.toUInt64)[i]! =
      (avgCells flo fhi N.toUInt64)[(UInt64.ofNat i).toNat]!.hi := LeanExe.Dialect.build_get hi'
  rw [ofNat_toNat (by omega), hget] at e1 e2
  exact ⟨hget, e1, e2⟩

/-- On valid input with accepted averages, the averages' ends lie within `μᵢ 2^-49 + 2^-1072` of
the means of the lower and the upper ends, for `μᵢ` the mean of the two nodes' magnitudes. -/
theorem avg_near {xs flo fhi m4 : Array Float} {a b : Float} (hV : ValidGauss xs flo fhi m4 a b)
    (hG : allAccepted (avgCells flo fhi m4.size.toUInt64) m4.size.toUInt64 = true) {i : ℕ}
    (hi : i < m4.size) :
    |value (avgLo flo fhi m4.size.toUInt64)[i]!.toBits -
        (value flo[2 * i]!.toBits + value flo[2 * i + 1]!.toBits) / 2| ≤
      (nodeMag flo fhi (2 * i) + nodeMag flo fhi (2 * i + 1)) / 2 / 2 ^ 49 + 1 / 2 ^ 1072 ∧
    |value (avgHi flo fhi m4.size.toUInt64)[i]!.toBits -
        (value fhi[2 * i]!.toBits + value fhi[2 * i + 1]!.toBits) / 2| ≤
      (nodeMag flo fhi (2 * i) + nodeMag flo fhi (2 * i + 1)) / 2 / 2 ^ 49 + 1 / 2 ^ 1072 := by
  have hn := hV.1
  have hacc := allAccepted_iff.mp hG
  rw [toNat_toUInt64 (by omega)] at hacc
  obtain ⟨ec, el, eh⟩ := avg_entry (flo := flo) (fhi := fhi) hn hi
  have hs := hacc i hi
  rw [ec] at hs
  obtain ⟨f1, g1, o1⟩ := hV.2.2.2.2.2.1 (2 * i) (by omega)
  obtain ⟨f2, g2, o2⟩ := hV.2.2.2.2.2.1 (2 * i + 1) (by omega)
  rw [el, eh]
  exact average_near hs f1 g1 f2 g2 o1 o2

/-- The arithmetic of the distance of the rule. -/
theorem gauss_dist {N S Z R Rc Ws SA ZA Sw d1 d2 d3 : ℝ} (hN0 : 0 ≤ N) (hN : N + 1 ≤ 2 ^ 29)
    (hS : 0 ≤ S) (hZ : 0 ≤ Z) (hR : 0 ≤ R) (hW0 : 0 ≤ Ws) (hWs : Ws ≤ N * 2 ^ 101)
    (ZA0 : 0 ≤ ZA)
    (hSA : SA ≤ S * (1 + 1 / 2 ^ 49) + Ws / 2 ^ 1072)
    (hZA : ZA ≤ Z * (1 + 1 / 2 ^ 49) + N / 2 ^ 1072)
    (hR2 : Rc ≤ R * (1 + 1 / 2 ^ 20) + N / 2 ^ 559)
    (hSw : Sw ≤ SA + (SA / 2 ^ 51 + ZA / 2 ^ 1074))
    (hd1 : d1 ≤ (N + 1) * ((Sw + Rc) / 2 ^ 49 + 1 / 2 ^ 1071))
    (hd2 : d2 ≤ SA / 2 ^ 51 + ZA / 2 ^ 1074)
    (hd3 : d3 ≤ S / 2 ^ 49 + Ws / 2 ^ 1072) :
    d1 + d2 + d3 + (Rc - R) ≤
      (N + 2) * ((S + 2 * R) / 2 ^ 48 + 1 / 2 ^ 1070) + Z / 2 ^ 1072 + R / 2 ^ 20 +
        N / 2 ^ 550 := by
  have p1 : N * Sw ≤ N * (SA + (SA / 2 ^ 51 + ZA / 2 ^ 1074)) := mul_le_mul_of_nonneg_left hSw hN0
  have p2 : N * SA ≤ N * (S * (1 + 1 / 2 ^ 49) + Ws / 2 ^ 1072) := mul_le_mul_of_nonneg_left hSA hN0
  have p3 : N * ZA ≤ 2 ^ 29 * ZA := mul_le_mul_of_nonneg_right (by linarith) ZA0
  have p4 : N * Ws ≤ 2 ^ 29 * Ws := mul_le_mul_of_nonneg_right (by linarith) hW0
  have p5 : N * Rc ≤ N * (R * (1 + 1 / 2 ^ 20) + N / 2 ^ 559) := mul_le_mul_of_nonneg_left hR2 hN0
  have p6 : N * N ≤ 2 ^ 29 * N := mul_le_mul_of_nonneg_right (by linarith) hN0
  have p7 : 0 ≤ N * S := mul_nonneg hN0 hS
  have p8 : 0 ≤ N * R := mul_nonneg hN0 hR
  linarith

/-- **The bracket of the rule.**  The ends of an accepted result lie at or beyond
`gaussLow - R` and `gaussHigh + R`, for `R = gaussRemainderReal`. -/
theorem gaussLegendre2_bracket {xs flo fhi m4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : m4.size < 2 ^ 64) (h : (gaussLegendre2 xs flo fhi m4 a b).status = 0) :
    value (gaussLegendre2 xs flo fhi m4 a b).lo.toBits ≤
        gaussLow xs flo m4.size - gaussRemainderReal xs m4 m4.size ∧
      gaussHigh xs fhi m4.size + gaussRemainderReal xs m4 m4.size ≤
        value (gaussLegendre2 xs flo fhi m4 a b).hi.toBits := by
  obtain ⟨hv, hw, hG, hr⟩ := gaussLegendre2_accepted h
  have hV := (validGauss_iff h1 h2 h3 h4).mp hv
  obtain ⟨e, -, hR1, hwb⟩ := gaussLegendre2_of_valid h1 h2 h3 h4 hv hw hG hr
  obtain ⟨-, hs1, havg⟩ := avg_facts h4 hV hG
  have hs : (widthLo xs m4.size.toUInt64).size = m4.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h4]
  have q2 : (widthHi xs m4.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4
  have q4 : (avgHi flo fhi m4.size.toUInt64).size < 2 ^ 64 := by
    rw [avgHi, LeanExe.Dialect.build_size, toNat_toUInt64 h4]; exact h4
  rw [e] at h ⊢
  obtain ⟨-, -, -, l, u⟩ := weightedSum_ends (by rw [hs]; exact h4) q2 (by rw [hs1]; exact h4) q4 h
  set W1 := widthLo xs m4.size.toUInt64
  set W2 := widthHi xs m4.size.toUInt64
  set A1 := avgLo flo fhi m4.size.toUInt64
  set A2 := avgHi flo fhi m4.size.toUInt64
  have hF := hV.2.2.2.2.2.1
  have eL : sumLow (vec W1.size W1) (vec W1.size W2) (vec W1.size A1) (vec W1.size A2) =
      ∑ i ∈ Finset.range m4.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value A1[i]!.toBits) (value A2[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value A1[i]!.toBits) (value A2[i]!.toBits)) _
  have eU : sumHigh (vec W1.size W1) (vec W1.size W2) (vec W1.size A1) (vec W1.size A2) =
      ∑ i ∈ Finset.range m4.size, prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value A1[i]!.toBits) (value A2[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodHigh (value W1[i]!.toBits)
        (value W2[i]!.toBits) (value A1[i]!.toBits) (value A2[i]!.toBits)) _
  rw [eL] at l
  rw [eU] at u
  have sL : ∑ i ∈ Finset.range m4.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
      (value A1[i]!.toBits) (value A2[i]!.toBits) ≤ gaussLow xs flo m4.size :=
    Finset.sum_le_sum fun j hj => by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨-, -, o1⟩ := hF (2 * j) (by omega)
      obtain ⟨-, -, o2⟩ := hF (2 * j + 1) (by omega)
      obtain ⟨a1, a2⟩ := havg j hj' _ _ ⟨le_rfl, o1⟩ ⟨le_rfl, o2⟩
      exact prodLow_le (hwb j hj').1 (hwb j hj').2 a1 a2
  have sU : gaussHigh xs fhi m4.size ≤ ∑ i ∈ Finset.range m4.size, prodHigh (value W1[i]!.toBits)
      (value W2[i]!.toBits) (value A1[i]!.toBits) (value A2[i]!.toBits) :=
    Finset.sum_le_sum fun j hj => by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨-, -, o1⟩ := hF (2 * j) (by omega)
      obtain ⟨-, -, o2⟩ := hF (2 * j + 1) (by omega)
      obtain ⟨a1, a2⟩ := havg j hj' _ _ ⟨o1, le_rfl⟩ ⟨o2, le_rfl⟩
      exact le_prodHigh (hwb j hj').1 (hwb j hj').2 a1 a2
  exact ⟨by linarith, by linarith⟩

/-- **The distance of the rule.**  For fewer than `2^29` cells, `|a|`, `|b|`, and every `m4[i]` at
most `2^100`, the ends of an accepted result lie within `gaussDist` of `gaussLow - R` and
`gaussHigh + R`, for `R = gaussRemainderReal`. -/
theorem gaussLegendre2_near {xs flo fhi m4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (hn : m4.size < 2 ^ 29) (h : (gaussLegendre2 xs flo fhi m4 a b).status = 0)
    (ha : |value a.toBits| ≤ 2 ^ 100) (hb : |value b.toBits| ≤ 2 ^ 100)
    (hm : ∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100) :
    |value (gaussLegendre2 xs flo fhi m4 a b).lo.toBits -
        (gaussLow xs flo m4.size - gaussRemainderReal xs m4 m4.size)| ≤ gaussDist xs flo fhi m4 ∧
      |value (gaussLegendre2 xs flo fhi m4 a b).hi.toBits -
        (gaussHigh xs fhi m4.size + gaussRemainderReal xs m4 m4.size)| ≤
        gaussDist xs flo fhi m4 := by
  have h4 : m4.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨hv, hw, hG, hr⟩ := gaussLegendre2_accepted h
  have hV := (validGauss_iff h1 h2 h3 h4).mp hv
  obtain ⟨e, -, hR1, -⟩ := gaussLegendre2_of_valid h1 h2 h3 h4 hv hw hG hr
  obtain ⟨hM, hs1, -⟩ := avg_facts h4 hV hG
  have hnn : m4.size.toUInt64.toNat = m4.size := toNat_toUInt64 h4
  have hbd := nodes_bounded hM ha hb
  rw [hs1] at hbd
  -- the remainder
  have hR2 := gaussRemainder_upper (xs := xs) (m4 := m4) (n := m4.size.toUInt64)
    (by rw [hnn]; omega) (by rw [hnn]; exact gaussFacts_of_valid hV)
    (fun i hi => by rw [hnn] at hi; exact ⟨hbd i hi.le, hbd (i + 1) hi, hm i hi⟩) hr
  rw [hnn] at hR2
  -- the widths
  have hw' := widthsOk_iff.mp hw
  rw [hnn, ← hs1] at hw'
  have h2a : (avgLo flo fhi m4.size.toUInt64).size < 2 ^ 64 := by rw [hs1]; exact h4
  have hu : (avgLo flo fhi m4.size.toUInt64).size.toUInt64 = m4.size.toUInt64 := by rw [hs1]
  obtain ⟨wl, wu⟩ := widths_ends_near h2a hM hw'
  have hMag := widths_mag_le h2a hM hw'
  dsimp only at wl wu hMag
  rw [hu] at wl wu hMag
  have hs : (widthLo xs m4.size.toUInt64).size = m4.size := by
    rw [widthLo, LeanExe.Dialect.build_size, hnn]
  have q2 : (widthHi xs m4.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, hnn]; exact h4
  have q4 : (avgHi flo fhi m4.size.toUInt64).size < 2 ^ 64 := by
    rw [avgHi, LeanExe.Dialect.build_size, hnn]; exact h4
  rw [e] at h ⊢
  obtain ⟨dl, dh⟩ := weightedSum_near (by rw [hs]; exact hn) q2 h2a q4 h
  rw [hs] at dl dh wl wu hMag
  set W1 := widthLo xs m4.size.toUInt64
  set W2 := widthHi xs m4.size.toUInt64
  set A1 := avgLo flo fhi m4.size.toUInt64 with hA1
  set A2 := avgHi flo fhi m4.size.toUInt64 with hA2
  set Rc := value (gaussRemainder xs m4 m4.size.toUInt64).value.toBits
  -- the cells' averages
  set μ : ℕ → ℝ := fun i => (nodeMag flo fhi (2 * i) + nodeMag flo fhi (2 * i + 1)) / 2 with hμ
  have μ0 : ∀ i, 0 ≤ μ i := fun i => by
    simp only [hμ, nodeMag]
    have := (abs_nonneg (value flo[2 * i]!.toBits)).trans (le_max_left _ (|value fhi[2 * i]!.toBits|))
    have := (abs_nonneg (value flo[2 * i + 1]!.toBits)).trans
      (le_max_left _ (|value fhi[2 * i + 1]!.toBits|))
    linarith
  have hnear := fun i (hi : i < m4.size) => avg_near hV hG hi
  have wnn : ∀ i < m4.size, 0 ≤ width xs i := fun i hi => width_nonneg hM (by rw [hs1]; exact hi)
  have magi : ∀ i < m4.size, max |value A1[i]!.toBits| |value A2[i]!.toBits| ≤
      μ i + (μ i / 2 ^ 49 + 1 / 2 ^ 1072) := fun i hi => by
    have hμi : μ i = (max |value flo[2 * i]!.toBits| |value fhi[2 * i]!.toBits| +
        max |value flo[2 * i + 1]!.toBits| |value fhi[2 * i + 1]!.toBits|) / 2 := rfl
    have n1 : |value A1[i]!.toBits - (value flo[2 * i]!.toBits + value flo[2 * i + 1]!.toBits) / 2| ≤
        μ i / 2 ^ 49 + 1 / 2 ^ 1072 := (hnear i hi).1
    have n2 : |value A2[i]!.toBits - (value fhi[2 * i]!.toBits + value fhi[2 * i + 1]!.toBits) / 2| ≤
        μ i / 2 ^ 49 + 1 / 2 ^ 1072 := (hnear i hi).2
    have l1 := abs_le.mp (abs_add_le_of (le_max_left |value flo[2 * i]!.toBits| |value fhi[2 * i]!.toBits|)
      (le_max_left |value flo[2 * i + 1]!.toBits| |value fhi[2 * i + 1]!.toBits|))
    have l2 := abs_le.mp (abs_add_le_of (le_max_right |value flo[2 * i]!.toBits| |value fhi[2 * i]!.toBits|)
      (le_max_right |value flo[2 * i + 1]!.toBits| |value fhi[2 * i + 1]!.toBits|))
    have a1 := abs_le.mp n1
    have a2 := abs_le.mp n2
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  set Ws := ∑ i ∈ Finset.range m4.size, width xs i with hWs
  set S := gaussMag xs flo fhi m4.size with hS
  set Z := gaussValueMag flo fhi m4.size with hZ
  have eS : S = ∑ i ∈ Finset.range m4.size, width xs i * μ i := rfl
  have eZ : Z = ∑ i ∈ Finset.range m4.size, μ i := rfl
  have hW0 : 0 ≤ Ws := Finset.sum_nonneg fun i hi => wnn i (Finset.mem_range.mp hi)
  have hWb : Ws ≤ m4.size * 2 ^ 101 := by
    calc Ws ≤ ∑ _i ∈ Finset.range m4.size, (2 : ℝ) ^ 101 := Finset.sum_le_sum fun i hi => by
          have hi' := Finset.mem_range.mp hi
          have := abs_le.mp (hbd i hi'.le)
          have := abs_le.mp (hbd (i + 1) hi')
          unfold width; linarith
      _ = m4.size * 2 ^ 101 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS0 : 0 ≤ S := by
    rw [eS]; exact Finset.sum_nonneg fun i hi => mul_nonneg (wnn i (Finset.mem_range.mp hi)) (μ0 i)
  have hZ0 : 0 ≤ Z := by rw [eZ]; exact Finset.sum_nonneg fun i _ => μ0 i
  have hSA : panelMag xs A1 A2 ≤ S * (1 + 1 / 2 ^ 49) + Ws / 2 ^ 1072 := by
    unfold panelMag
    rw [hs1]
    calc ∑ i ∈ Finset.range m4.size, width xs i * max |value A1[i]!.toBits| |value A2[i]!.toBits|
        ≤ ∑ i ∈ Finset.range m4.size, width xs i * (μ i + (μ i / 2 ^ 49 + 1 / 2 ^ 1072)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (magi i (Finset.mem_range.mp hi)) (wnn i (Finset.mem_range.mp hi))
      _ = S * (1 + 1 / 2 ^ 49) + Ws / 2 ^ 1072 := by
          rw [eS, hWs, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hZA : valueMag A1 A2 ≤ Z * (1 + 1 / 2 ^ 49) + m4.size / 2 ^ 1072 := by
    unfold valueMag
    rw [hs1]
    calc ∑ i ∈ Finset.range m4.size, max |value A1[i]!.toBits| |value A2[i]!.toBits|
        ≤ ∑ i ∈ Finset.range m4.size, (μ i + (μ i / 2 ^ 49 + 1 / 2 ^ 1072)) :=
          Finset.sum_le_sum fun i hi => magi i (Finset.mem_range.mp hi)
      _ = Z * (1 + 1 / 2 ^ 49) + m4.size / 2 ^ 1072 := by
          rw [eZ, Finset.sum_mul]
          rw [show (∑ i ∈ Finset.range m4.size, (μ i + (μ i / 2 ^ 49 + 1 / 2 ^ 1072))) =
              ∑ i ∈ Finset.range m4.size, (μ i * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 1072) from
            Finset.sum_congr rfl fun i _ => by ring]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hd3l : |panelLow xs A1 - gaussLow xs flo m4.size| ≤ S / 2 ^ 49 + Ws / 2 ^ 1072 := by
    unfold panelLow gaussLow
    rw [hs1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range m4.size, |width xs i * value A1[i]!.toBits - width xs i *
            ((value flo[2 * i]!.toBits + value flo[2 * i + 1]!.toBits) / 2)|
        ≤ ∑ i ∈ Finset.range m4.size, width xs i * (μ i / 2 ^ 49 + 1 / 2 ^ 1072) :=
          Finset.sum_le_sum fun i hi => by
            have hi' := Finset.mem_range.mp hi
            rw [← mul_sub, abs_mul, abs_of_nonneg (wnn i hi')]
            exact mul_le_mul_of_nonneg_left (hnear i hi').1 (wnn i hi')
      _ = S / 2 ^ 49 + Ws / 2 ^ 1072 := by
          rw [eS, hWs, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hd3h : |panelHigh xs A1 A2 - gaussHigh xs fhi m4.size| ≤ S / 2 ^ 49 + Ws / 2 ^ 1072 := by
    unfold panelHigh gaussHigh
    rw [hs1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range m4.size, |width xs i * value A2[i]!.toBits - width xs i *
            ((value fhi[2 * i]!.toBits + value fhi[2 * i + 1]!.toBits) / 2)|
        ≤ ∑ i ∈ Finset.range m4.size, width xs i * (μ i / 2 ^ 49 + 1 / 2 ^ 1072) :=
          Finset.sum_le_sum fun i hi => by
            have hi' := Finset.mem_range.mp hi
            rw [← mul_sub, abs_mul, abs_of_nonneg (wnn i hi')]
            exact mul_le_mul_of_nonneg_left (hnear i hi').2 (wnn i hi')
      _ = S / 2 ^ 49 + Ws / 2 ^ 1072 := by
          rw [eS, hWs, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hR0 : 0 ≤ gaussRemainderReal xs m4 m4.size := gaussRemainderReal_nonneg hV
  have hZA0 : 0 ≤ valueMag A1 A2 := valueMag_nonneg A1 A2
  have hN0 : (0 : ℝ) ≤ m4.size := Nat.cast_nonneg _
  have hN : (m4.size : ℝ) + 1 ≤ 2 ^ 29 := by exact_mod_cast Nat.succ_le_of_lt hn
  unfold gaussDist
  rw [← hS, ← hZ]
  constructor
  · have k := gauss_dist hN0 hN hS0 hZ0 hR0 hW0 hWb hZA0 hSA hZA hR2 hMag (hd1 := dl) (hd2 := wl)
      (hd3 := hd3l)
    have x1 := abs_le.mp (le_refl |value (weightedSum W1 W2 A1 A2
      (gaussRemainder xs m4 m4.size.toUInt64).value).lo.toBits -
      (sumLow (vec m4.size W1) (vec m4.size W2) (vec m4.size A1) (vec m4.size A2) - Rc)|)
    have x2 := abs_le.mp (le_refl |sumLow (vec m4.size W1) (vec m4.size W2) (vec m4.size A1)
      (vec m4.size A2) - panelLow xs A1|)
    have x3 := abs_le.mp (le_refl |panelLow xs A1 - gaussLow xs flo m4.size|)
    rw [abs_le]
    constructor <;> linarith
  · have k := gauss_dist hN0 hN hS0 hZ0 hR0 hW0 hWb hZA0 hSA hZA hR2 hMag (hd1 := dh) (hd2 := wu)
      (hd3 := hd3h)
    have x1 := abs_le.mp (le_refl |value (weightedSum W1 W2 A1 A2
      (gaussRemainder xs m4 m4.size.toUInt64).value).hi.toBits -
      (sumHigh (vec m4.size W1) (vec m4.size W2) (vec m4.size A1) (vec m4.size A2) + Rc)|)
    have x2 := abs_le.mp (le_refl |sumHigh (vec m4.size W1) (vec m4.size W2) (vec m4.size A1)
      (vec m4.size A2) - panelHigh xs A1 A2|)
    have x3 := abs_le.mp (le_refl |panelHigh xs A1 A2 - gaussHigh xs fhi m4.size|)
    rw [abs_le]
    constructor <;> linarith

/-! ### The polynomial form -/

/-- **The bracket and the distance of the polynomial form.**  The ends of an accepted result lie at
or beyond `gaussLow - R` and `gaussHigh + R` of the polynomial's intervals on the node enclosures,
`polyNodesLo` and `polyNodesHi`, and, for fewer than `2^29` cells with `|a|`, `|b|`, and every
`m4[i]` at most `2^100`, within `gaussDist` of them. -/
theorem gaussPolynomial_near {c xs m4 : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hc : c.size < 2 ^ 64) (hn : m4.size < 2 ^ 29) (h : (gaussPolynomial c xs m4 a b).status = 0) :
    value (gaussPolynomial c xs m4 a b).lo.toBits ≤
        gaussLow xs (polyNodesLo c xs m4.size.toUInt64) m4.size -
          gaussRemainderReal xs m4 m4.size ∧
      gaussHigh xs (polyNodesHi c xs m4.size.toUInt64) m4.size +
          gaussRemainderReal xs m4 m4.size ≤ value (gaussPolynomial c xs m4 a b).hi.toBits ∧
      (|value a.toBits| ≤ 2 ^ 100 → |value b.toBits| ≤ 2 ^ 100 →
        (∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100) →
        |value (gaussPolynomial c xs m4 a b).lo.toBits -
            (gaussLow xs (polyNodesLo c xs m4.size.toUInt64) m4.size -
              gaussRemainderReal xs m4 m4.size)| ≤
          gaussDist xs (polyNodesLo c xs m4.size.toUInt64) (polyNodesHi c xs m4.size.toUInt64) m4 ∧
        |value (gaussPolynomial c xs m4 a b).hi.toBits -
            (gaussHigh xs (polyNodesHi c xs m4.size.toUInt64) m4.size +
              gaussRemainderReal xs m4 m4.size)| ≤
          gaussDist xs (polyNodesLo c xs m4.size.toUInt64) (polyNodesHi c xs m4.size.toUInt64)
            m4) := by
  have h4 : m4.size < 2 ^ 64 := hn.trans (by norm_num)
  rw [gaussPolynomial_eq] at h ⊢
  split_ifs at h ⊢ with hv ha
  · have hV := (validGaussPoly_iff h1 hc h4).mp hv
    obtain ⟨s1, s2, -⟩ := polyNodes_facts hc hV ha
    have hm := hV.1
    have q1 : (polyNodesLo c xs m4.size.toUInt64).size < 2 ^ 64 := by rw [s1]; omega
    have q2 : (polyNodesHi c xs m4.size.toUInt64).size < 2 ^ 64 := by rw [s2]; omega
    obtain ⟨l, u⟩ := gaussLegendre2_bracket h1 q1 q2 h4 h
    exact ⟨l, u, fun ha hb hm4 => gaussLegendre2_near h1 q1 q2 hn h ha hb hm4⟩
  · simp at h
  · simp at h

end Library.Numerics.Integration.Gauss
