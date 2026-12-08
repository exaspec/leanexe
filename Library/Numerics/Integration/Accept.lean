module

public import Library.Numerics.Integration.Proof
public import Library.Numerics.LinearAlgebra.Interval.Contraction.ComplexAccept

@[expose] public section

/-!
Acceptance of the panel integrator and the distance of its ends from `panelLow` and `panelHigh`.
An accepted width interval lies within `h 2^-51 + 2^-1074` of the width `h` (`width_near`, from
the quadrature contractions' `outSub_near`), so the exact ends of the weighted sum of the width
intervals and the cells' intervals, `sumLow` and `sumHigh` of the quadrature contractions, lie
within `Σᵢ (hᵢ 2^-51 + 2^-1074) mᵢ` of `panelLow` and `panelHigh`, where
`mᵢ = max(|flo[i]|, |fhi[i]|)` (`prodLow_shift`, from the quadrature contractions' `min4_dist`).
With `weightedSum_near` the ends of an accepted result lie within
`(N + 2) (S 2^-48 + 2^-1071) + Z 2^-1073` of `panelLow` and `panelHigh`, for `N` cells, the
magnitude `S = panelMag`, and `Z = valueMag`.  A width of at most `2^899` is accepted
(`cellWidth_accepts`, from the quadrature contractions' `outSub_close`), and `weightedSum_accepts`
then accepts valid input with `S + Z 2^-1073 ≤ 2^897`.
-/

namespace Library.Numerics.Integration

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### One width -/

/-- An accepted width interval of a cell `[x, y]` with `x ≤ y` has ends within
`(y - x) 2^-51 + 2^-1074` of `y - x`. -/
theorem width_near {x y : Float} (hx : Finite x.toBits) (hy : Finite y.toBits)
    (hle : value x.toBits ≤ value y.toBits) (h : (cellWidth x y).status = 0) :
    |value (cellWidth x y).lo.toBits - (value y.toBits - value x.toBits)| ≤
        (value y.toBits - value x.toBits) / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      |value (cellWidth x y).hi.toBits - (value y.toBits - value x.toBits)| ≤
        (value y.toBits - value x.toBits) / 2 ^ 51 + 1 / 2 ^ 1074 := by
  have hd : 0 ≤ value y.toBits - value x.toBits := sub_nonneg.mpr hle
  unfold cellWidth at h ⊢
  by_cases he : (x == y) = true
  · rw [ite_eq_left he]
    have ev := (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ hx hy).mp he
    simp only [zero_lit_value.2, ev, sub_self, abs_zero, zero_div, zero_add]
    exact ⟨by positivity, by positivity⟩
  · rw [ite_eq_right he] at h ⊢
    unfold sub at h ⊢
    obtain ⟨-, h1, h2, e⟩ := join_accepted h
    rw [e]
    have d1 := outSub_near h1
    have d2 := outSub_near h2
    simp only at d1 d2 ⊢
    rw [abs_of_nonneg hd] at d1 d2
    exact ⟨d1, d2⟩

/-- The width interval of a cell `[x, y]` of finite points at most `2^899` apart is accepted. -/
theorem cellWidth_accepts {x y : Float} (hx : Finite x.toBits) (hy : Finite y.toBits)
    (hw : |value y.toBits - value x.toBits| ≤ 2 ^ 899) : (cellWidth x y).status = 0 := by
  unfold cellWidth
  by_cases he : (x == y) = true
  · rw [ite_eq_left he]
  · rw [ite_eq_right he, sub_accepted (s := ⟨0, y, y⟩) (t := ⟨0, x, x⟩) rfl rfl
      (outSub_close false hy hx hw).1 (outSub_close true hy hx hw).1]

/-! ### One term -/

/-- The least corner product of `[wl, wh]` and `[fl, fh]` lies within `e m` of `h fl` when `wl` and
`wh` lie within `e` of `h ≥ 0`, `fl ≤ fh`, and `m = max(|fl|, |fh|)`. -/
theorem prodLow_shift {wl wh fl fh h e : ℝ} (hh : 0 ≤ h) (hf : fl ≤ fh) (hl : |wl - h| ≤ e)
    (hu : |wh - h| ≤ e) : |prodLow wl wh fl fh - h * fl| ≤ e * max |fl| |fh| := by
  have hm : prodLow h h fl fh = h * fl := by
    unfold prodLow
    have : h * fl ≤ h * fh := mul_le_mul_of_nonneg_left hf hh
    simp [min_eq_left this]
  have he : 0 ≤ e := (abs_nonneg _).trans hl
  have c : ∀ w f : ℝ, |w - h| ≤ e → |f| ≤ max |fl| |fh| → |w * f - h * f| ≤ e * max |fl| |fh| :=
    fun w f hw hf' => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul hw hf' (abs_nonneg _) he
  rw [← hm]
  exact min4_dist (c _ _ hl (le_max_left _ _)) (c _ _ hl (le_max_right _ _))
    (c _ _ hu (le_max_left _ _)) (c _ _ hu (le_max_right _ _))

/-- The greatest corner product lies within `e m` of `h fh` under the hypotheses of
`prodLow_shift`. -/
theorem prodHigh_shift {wl wh fl fh h e : ℝ} (hh : 0 ≤ h) (hf : fl ≤ fh) (hl : |wl - h| ≤ e)
    (hu : |wh - h| ≤ e) : |prodHigh wl wh fl fh - h * fh| ≤ e * max |fl| |fh| := by
  have hm : prodHigh h h fl fh = h * fh := by
    unfold prodHigh
    have : h * fl ≤ h * fh := mul_le_mul_of_nonneg_left hf hh
    simp [max_eq_right this]
  have he : 0 ≤ e := (abs_nonneg _).trans hl
  have c : ∀ w f : ℝ, |w - h| ≤ e → |f| ≤ max |fl| |fh| → |w * f - h * f| ≤ e * max |fl| |fh| :=
    fun w f hw hf' => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul hw hf' (abs_nonneg _) he
  rw [← hm]
  exact max4_dist (c _ _ hl (le_max_left _ _)) (c _ _ hl (le_max_right _ _))
    (c _ _ hu (le_max_left _ _)) (c _ _ hu (le_max_right _ _))

/-- The magnitude of a width interval within `e` of `h ≥ 0` is at most `h + e`. -/
theorem mag_shift {wl wh h e : ℝ} (hh : 0 ≤ h) (hl : |wl - h| ≤ e) (hu : |wh - h| ≤ e) :
    max |wl| |wh| ≤ h + e := by
  have a1 := abs_sub_abs_le_abs_sub wl h
  have a2 := abs_sub_abs_le_abs_sub wh h
  rw [abs_of_nonneg hh] at a1 a2
  exact max_le (by linarith) (by linarith)

/-! ### The sums -/

/-- The facts of accepted widths on valid input, cell by cell. -/
theorem widths_facts {xs flo fhi : Array Float} {a b : Float} (h2 : flo.size < 2 ^ 64)
    (hV : ValidMesh xs flo fhi a b)
    (hw : ∀ k < flo.size, (cellWidth xs[k]! xs[k + 1]!).status = 0) {j : ℕ} (hj : j < flo.size) :
    let W1 := widthLo xs flo.size.toUInt64
    let W2 := widthHi xs flo.size.toUInt64
    0 ≤ width xs j ∧
      |value W1[j]!.toBits - width xs j| ≤ width xs j / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      |value W2[j]!.toBits - width xs j| ≤ width xs j / 2 ^ 51 + 1 / 2 ^ 1074 := by
  intro W1 W2
  obtain ⟨hxs, -, hN, -⟩ := hV
  have hj' : j < flo.size.toUInt64.toNat := by rw [toNat_toUInt64 h2]; exact hj
  have hle := hN.2.2.2.2.2.2 j (by omega)
  have hn := width_near (hN.2.2.2.1 j (by omega)) (hN.2.2.2.1 (j + 1) (by omega)) hle (hw j hj)
  refine ⟨sub_nonneg.mpr hle, ?_, ?_⟩
  · show |value (widthLo xs flo.size.toUInt64)[j]!.toBits - _| ≤ _
    rw [widthLo_get hj']
    exact hn.1
  · show |value (widthHi xs flo.size.toUInt64)[j]!.toBits - _| ≤ _
    rw [widthHi_get hj']
    exact hn.2

/-- **Distance.**  For fewer than `2^29` cells, the ends of an accepted result lie within
`(N + 2) (S 2^-48 + 2^-1071) + Z 2^-1073` of `panelLow` and `panelHigh`, with `S = panelMag` and
`Z = valueMag`. -/
theorem integratePanels_near {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hn : flo.size < 2 ^ 29) (h3 : fhi.size < 2 ^ 64)
    (h : (integratePanels xs flo fhi a b).status = 0) :
    let res := integratePanels xs flo fhi a b
    let N := flo.size
    let D := (N + 2) * (panelMag xs flo fhi / 2 ^ 48 + 1 / 2 ^ 1071) + valueMag flo fhi / 2 ^ 1073
    |value res.lo.toBits - panelLow xs flo| ≤ D ∧
      |value res.hi.toBits - panelHigh xs flo fhi| ≤ D := by
  dsimp only
  have h2 : flo.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨hv, hw, e⟩ := integratePanels_accepted h1 h2 h3 h
  have hV := (validMesh_iff h1 h2 h3).mp hv
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h2] at hw'
  obtain ⟨⟨-, -, -, -, -, hall⟩, -⟩ := widths_valid h2 hV hw'
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hs' : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  rw [e] at h ⊢
  have near := weightedSum_near (by rw [hs]; exact hn) hs' h2 h3 h
  set W1 := widthLo xs flo.size.toUInt64
  set W2 := widthHi xs flo.size.toUInt64
  simp only [zero_lit_value.2, sub_zero, add_zero] at near
  obtain ⟨dl, dh⟩ := near
  set m : ℕ → ℝ := fun i => max |value flo[i]!.toBits| |value fhi[i]!.toBits|
  set e : ℕ → ℝ := fun i => width xs i / 2 ^ 51 + 1 / 2 ^ 1074
  have fact := fun j (hj : j < flo.size) => widths_facts h2 hV hw' hj
  have hord : ∀ j < flo.size, value flo[j]!.toBits ≤ value fhi[j]!.toBits := fun j hj =>
    (hall j (by rw [hs]; exact hj)).2.2.2.2.2
  have eL : sumLow (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  have eU : sumHigh (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  have eM : sumMag (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, max |value W1[i]!.toBits| |value W2[i]!.toBits| * m i := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range
      (fun i => max |value W1[i]!.toBits| |value W2[i]!.toBits| * m i) _
  rw [eL, eM, hs] at dl
  rw [eU, eM, hs] at dh
  -- the exact ends of the weighted sum against panelLow and panelHigh
  have sL : |(∑ i ∈ Finset.range flo.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
      (value flo[i]!.toBits) (value fhi[i]!.toBits)) - panelLow xs flo| ≤
      ∑ i ∈ Finset.range flo.size, e i * m i := by
    rw [panelLow, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    obtain ⟨h0, n1, n2⟩ := fact j hj'
    exact prodLow_shift h0 (hord j hj') n1 n2
  have sU : |(∑ i ∈ Finset.range flo.size, prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
      (value flo[i]!.toBits) (value fhi[i]!.toBits)) - panelHigh xs flo fhi| ≤
      ∑ i ∈ Finset.range flo.size, e i * m i := by
    rw [panelHigh, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    obtain ⟨h0, n1, n2⟩ := fact j hj'
    exact prodHigh_shift h0 (hord j hj') n1 n2
  -- the magnitude of the weighted sum
  have hm0 : ∀ i, 0 ≤ m i := fun i => (abs_nonneg _).trans (le_max_left _ _)
  have sM : ∑ i ∈ Finset.range flo.size, max |value W1[i]!.toBits| |value W2[i]!.toBits| * m i ≤
      ∑ i ∈ Finset.range flo.size, (width xs i + e i) * m i :=
    Finset.sum_le_sum fun j hj => by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨h0, n1, n2⟩ := fact j hj'
      exact mul_le_mul_of_nonneg_right (mag_shift h0 n1 n2) (hm0 j)
  have eE : ∑ i ∈ Finset.range flo.size, e i * m i =
      panelMag xs flo fhi / 2 ^ 51 + valueMag flo fhi / 2 ^ 1074 := by
    simp only [e, panelMag, valueMag, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have eW : ∑ i ∈ Finset.range flo.size, (width xs i + e i) * m i =
      panelMag xs flo fhi + ∑ i ∈ Finset.range flo.size, e i * m i := by
    rw [panelMag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [eW, eE] at sM
  rw [eE] at sL sU
  have hS : 0 ≤ panelMag xs flo fhi := Finset.sum_nonneg fun j hj =>
    mul_nonneg (fact j (Finset.mem_range.mp hj)).1 (hm0 j)
  have hZ : 0 ≤ valueMag flo fhi := Finset.sum_nonneg fun j _ => hm0 j
  have hN : (flo.size : ℝ) + 1 ≤ 2 ^ 49 := by
    have : (flo.size : ℝ) < 2 ^ 29 := by exact_mod_cast hn
    linarith [show (2 : ℝ) ^ 29 + 1 ≤ 2 ^ 49 by norm_num]
  have hN0 : (0 : ℝ) ≤ flo.size := Nat.cast_nonneg _
  set S := panelMag xs flo fhi
  set Z := valueMag flo fhi
  set M := ∑ i ∈ Finset.range flo.size, max |value W1[i]!.toBits| |value W2[i]!.toBits| * m i
  have key : ((flo.size : ℝ) + 1) * ((M) / 2 ^ 49 + 1 / 2 ^ 1071) + (S / 2 ^ 51 + Z / 2 ^ 1074) ≤
      ((flo.size : ℝ) + 2) * (S / 2 ^ 48 + 1 / 2 ^ 1071) + Z / 2 ^ 1073 := by
    have hM : M / 2 ^ 49 ≤ (S + (S / 2 ^ 51 + Z / 2 ^ 1074)) / 2 ^ 49 :=
      div_le_div_of_nonneg_right sM (by norm_num)
    have t1 : ((flo.size : ℝ) + 1) * (M / 2 ^ 49) ≤
        ((flo.size : ℝ) + 1) * ((S + (S / 2 ^ 51 + Z / 2 ^ 1074)) / 2 ^ 49) :=
      mul_le_mul_of_nonneg_left hM (by linarith)
    have t2 : ((flo.size : ℝ) + 1) * (Z / 2 ^ 1074 / 2 ^ 49) ≤ Z / 2 ^ 1074 := by
      have : ((flo.size : ℝ) + 1) * (Z / 2 ^ 1074 / 2 ^ 49) = ((flo.size : ℝ) + 1) / 2 ^ 49 *
          (Z / 2 ^ 1074) := by ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by norm_num)).mpr hN)
    have t3 : ((flo.size : ℝ) + 1) * (S / 2 ^ 51 / 2 ^ 49) ≤ ((flo.size : ℝ) + 1) * (S / 2 ^ 49) :=
      mul_le_mul_of_nonneg_left (by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        linarith [show S / 2 ^ 51 ≤ S from div_le_self hS (by norm_num)]) (by linarith)
    have e1 : ((flo.size : ℝ) + 1) * ((S + (S / 2 ^ 51 + Z / 2 ^ 1074)) / 2 ^ 49) =
        ((flo.size : ℝ) + 1) * (S / 2 ^ 49) + ((flo.size : ℝ) + 1) * (S / 2 ^ 51 / 2 ^ 49) +
          ((flo.size : ℝ) + 1) * (Z / 2 ^ 1074 / 2 ^ 49) := by ring
    have e2 : ((flo.size : ℝ) + 2) * (S / 2 ^ 48 + 1 / 2 ^ 1071) =
        ((flo.size : ℝ) + 1) * (S / 2 ^ 49) + ((flo.size : ℝ) + 1) * (S / 2 ^ 49) + S / 2 ^ 48 +
          ((flo.size : ℝ) + 1) * (1 / 2 ^ 1071) + 1 / 2 ^ 1071 := by ring
    have t4 : S / 2 ^ 51 ≤ S / 2 ^ 48 := div_le_div_of_nonneg_left hS (by norm_num) (by norm_num)
    have t5 : Z / 2 ^ 1074 + Z / 2 ^ 1074 ≤ Z / 2 ^ 1073 := le_of_eq (by ring)
    rw [mul_add, e2]
    nlinarith [t1, t2, t3, t4, t5, e1]
  constructor
  · have := abs_sub_le (value (weightedSum W1 W2 flo fhi 0.0).lo.toBits)
      (∑ i ∈ Finset.range flo.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) (panelLow xs flo)
    linarith
  · have := abs_sub_le (value (weightedSum W1 W2 flo fhi 0.0).hi.toBits)
      (∑ i ∈ Finset.range flo.size, prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) (panelHigh xs flo fhi)
    linarith

/-- On valid input with `b - a ≤ 2^899`, every cell's width interval is accepted. -/
theorem widths_accept {xs flo fhi : Array Float} {a b : Float} (hV : ValidMesh xs flo fhi a b)
    (hb : value b.toBits - value a.toBits ≤ 2 ^ 899) :
    ∀ k < flo.size, (cellWidth xs[k]! xs[k + 1]!).status = 0 := by
  obtain ⟨hxs, -, hN, -⟩ := hV
  have hmono : ∀ i < flo.size, node xs i ≤ node xs (i + 1) := fun i hi =>
    hN.2.2.2.2.2.2 i (by omega)
  have h0 : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hN' : node xs flo.size = value b.toBits := by
    rw [← hN.2.2.2.2.2.1, hxs]; rfl
  intro k hk
  have l1 := seq_mono hmono (Nat.zero_le k) (by omega)
  have l2 := seq_mono hmono (show k + 1 ≤ flo.size by omega) le_rfl
  have l3 := hmono k hk
  rw [h0] at l1
  rw [hN'] at l2
  refine cellWidth_accepts (hN.2.2.2.1 k (by omega)) (hN.2.2.2.1 (k + 1) (by omega)) ?_
  show |node xs (k + 1) - node xs k| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr l3)]
  linarith

/-- On valid input with accepted widths, the magnitude of the weighted sum of the widths'
intervals and the cells' intervals, the quadrature contractions' `sumMag`, is at most
`S + S 2^-51 + Z 2^-1074` for `S = panelMag` and `Z = valueMag`. -/
theorem widths_mag_le {xs flo fhi : Array Float} {a b : Float} (h2 : flo.size < 2 ^ 64)
    (hV : ValidMesh xs flo fhi a b)
    (hw' : ∀ k < flo.size, (cellWidth xs[k]! xs[k + 1]!).status = 0) :
    let W1 := widthLo xs flo.size.toUInt64
    let W2 := widthHi xs flo.size.toUInt64
    sumMag (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) ≤
      panelMag xs flo fhi + (panelMag xs flo fhi / 2 ^ 51 + valueMag flo fhi / 2 ^ 1074) := by
  intro W1 W2
  have hs : W1.size = flo.size := by
    show (widthLo xs flo.size.toUInt64).size = _
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  set m : ℕ → ℝ := fun i => max |value flo[i]!.toBits| |value fhi[i]!.toBits|
  have hm0 : ∀ i, 0 ≤ m i := fun i => (abs_nonneg _).trans (le_max_left _ _)
  have eM : sumMag (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, max |value W1[i]!.toBits| |value W2[i]!.toBits| * m i := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range
      (fun i => max |value W1[i]!.toBits| |value W2[i]!.toBits| * m i) _
  have sM : ∑ i ∈ Finset.range flo.size, max |value W1[i]!.toBits| |value W2[i]!.toBits| * m i ≤
      ∑ i ∈ Finset.range flo.size, (width xs i + (width xs i / 2 ^ 51 + 1 / 2 ^ 1074)) * m i :=
    Finset.sum_le_sum fun j hj => by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨h0, n1, n2⟩ := widths_facts h2 hV hw' hj'
      exact mul_le_mul_of_nonneg_right (mag_shift h0 n1 n2) (hm0 j)
  have eW : ∑ i ∈ Finset.range flo.size, (width xs i + (width xs i / 2 ^ 51 + 1 / 2 ^ 1074)) * m i =
      panelMag xs flo fhi + (panelMag xs flo fhi / 2 ^ 51 + valueMag flo fhi / 2 ^ 1074) := by
    simp only [panelMag, valueMag, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [eM]
  exact sM.trans (le_of_eq eW)

/-- On valid input with accepted widths, the exact ends of the weighted sum of the widths'
intervals and the cells' intervals lie within `S 2^-51 + Z 2^-1074` of `panelLow` and
`panelHigh`. -/
theorem widths_ends_near {xs flo fhi : Array Float} {a b : Float} (h2 : flo.size < 2 ^ 64)
    (hV : ValidMesh xs flo fhi a b)
    (hw' : ∀ k < flo.size, (cellWidth xs[k]! xs[k + 1]!).status = 0) :
    let W1 := widthLo xs flo.size.toUInt64
    let W2 := widthHi xs flo.size.toUInt64
    |sumLow (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) -
        panelLow xs flo| ≤ panelMag xs flo fhi / 2 ^ 51 + valueMag flo fhi / 2 ^ 1074 ∧
      |sumHigh (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) -
        panelHigh xs flo fhi| ≤ panelMag xs flo fhi / 2 ^ 51 + valueMag flo fhi / 2 ^ 1074 := by
  intro W1 W2
  have hs : W1.size = flo.size := by
    show (widthLo xs flo.size.toUInt64).size = _
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  obtain ⟨⟨-, -, -, -, -, hall⟩, -⟩ := widths_valid h2 hV hw'
  have hord : ∀ j < flo.size, value flo[j]!.toBits ≤ value fhi[j]!.toBits := fun j hj =>
    (hall j (by rw [hs]; exact hj)).2.2.2.2.2
  set m : ℕ → ℝ := fun i => max |value flo[i]!.toBits| |value fhi[i]!.toBits|
  set e : ℕ → ℝ := fun i => width xs i / 2 ^ 51 + 1 / 2 ^ 1074
  have eL : sumLow (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  have eU : sumHigh (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  have eE : ∑ i ∈ Finset.range flo.size, e i * m i =
      panelMag xs flo fhi / 2 ^ 51 + valueMag flo fhi / 2 ^ 1074 := by
    simp only [e, m, panelMag, valueMag, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [eL, eU, ← eE]
  constructor
  · rw [panelLow, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    obtain ⟨h0, n1, n2⟩ := widths_facts h2 hV hw' hj'
    exact prodLow_shift h0 (hord j hj') n1 n2
  · rw [panelHigh, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    obtain ⟨h0, n1, n2⟩ := widths_facts h2 hV hw' hj'
    exact prodHigh_shift h0 (hord j hj') n1 n2

theorem panelMag_nonneg {xs flo fhi : Array Float} {a b : Float} (hV : ValidMesh xs flo fhi a b) :
    0 ≤ panelMag xs flo fhi := Finset.sum_nonneg fun j hj =>
  mul_nonneg (width_nonneg hV (Finset.mem_range.mp hj)) ((abs_nonneg _).trans (le_max_left _ _))

theorem valueMag_nonneg (flo fhi : Array Float) : 0 ≤ valueMag flo fhi :=
  Finset.sum_nonneg fun _ _ => (abs_nonneg _).trans (le_max_left _ _)

/-- **Acceptance.**  Valid input of fewer than `2^29` cells with `b - a ≤ 2^899` and
`S + Z 2^-1073 ≤ 2^897`, for `S = panelMag` and `Z = valueMag`, is accepted. -/
theorem integratePanels_accepts {xs flo fhi : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hn : flo.size < 2 ^ 29) (h3 : fhi.size < 2 ^ 64) (hV : ValidMesh xs flo fhi a b)
    (hb : value b.toBits - value a.toBits ≤ 2 ^ 899)
    (hm : panelMag xs flo fhi + valueMag flo fhi / 2 ^ 1073 ≤ 2 ^ 897) :
    (integratePanels xs flo fhi a b).status = 0 := by
  have h2 : flo.size < 2 ^ 64 := hn.trans (by norm_num)
  have hv := (validMesh_iff h1 h2 h3).mpr hV
  have hw' := widths_accept hV hb
  have hw : widthsOk xs flo.size.toUInt64 = true :=
    widthsOk_iff.mpr (by rw [toNat_toUInt64 h2]; exact hw')
  obtain ⟨e, -⟩ := integratePanels_of_valid h1 h2 h3 hv hw
  obtain ⟨hVS, -⟩ := widths_valid h2 hV hw'
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  rw [e]
  refine weightedSum_accepts (by rw [hs]; exact hn) hVS ?_
  have hM := widths_mag_le h2 hV hw'
  rw [zero_lit_value.2, add_zero]
  have hS := panelMag_nonneg hV
  have hZ := valueMag_nonneg flo fhi
  have : panelMag xs flo fhi / 2 ^ 51 ≤ 2 ^ 897 / 2 ^ 51 :=
    div_le_div_of_nonneg_right (by linarith [div_nonneg hZ (by norm_num : (0 : ℝ) ≤ 2 ^ 1073)])
      (by norm_num)
  have : valueMag flo fhi / 2 ^ 1074 ≤ valueMag flo fhi / 2 ^ 1073 :=
    div_le_div_of_nonneg_left hZ (by norm_num) (by norm_num)
  have : (2 : ℝ) ^ 897 + 2 ^ 897 / 2 ^ 51 ≤ 2 ^ 898 := by norm_num
  linarith

end Library.Numerics.Integration
