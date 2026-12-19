module

public import Library.Numerics.Fourier.Fno.AcceptSpectral

@[expose] public section

/-!
Acceptance of the Fourier coefficients with a bound proportional to the input.  The proofs follow
the coefficient family's `cell_bounded` and `mean_accepts` with a bound `M` of the cells' intervals
in place of the constant `2^400`: each integrand on a cell is at most `2M + 1` (`cells_bounded`), a
mean of such intervals at most `2C + 1` for cells at most `C` (`mean_bounded`), so a coefficient at
most `4M + 3` (`fourierCoeff_bounded`), and every coefficient of a field of channels lies within
that bound (`coeffField_bounded`).
-/

set_option exponentiation.threshold 4096

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Polynomial (Bounded Bounded.mono add_bounded sub_bounded mul_bounded
  point_bounded)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)
open Library.Numerics.Integration (node width ValidNodes ValidMesh panelMag valueMag panelLow
  panelHigh width_nonneg integratePanels_accepts integratePanels_ends integratePanels_near
  panelMag_nonneg valueMag_nonneg)
open Library.Numerics.Integration.Fourier (phase_bounded div_point_bounded cosI_bounded sinI_bounded
  cellCos cellSin mean modeCoeff fourierCoeff fourierCoeffWith ValidInput cosCells sinCells
  modeCoeff_eq fourierCoeff_eq allAccepted_iff validInput_iff modeOk_iff panel_abs_le)
open Library.Numerics.LinearAlgebra.Interval (ofNat_toNat toNat_toUInt64)

/-- The integrands of the cosine and the sine on a cell of `[0, L]` with an interval at most `M` in
magnitude are accepted, ordered, and at most `2M + 1` in magnitude. -/
theorem cells_bounded {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 20 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 20)
    {x y zl zh : Float} (fx : Finite x.toBits) (fy : Finite y.toBits) (hx0 : 0 ≤ value x.toBits)
    (hxy : value x.toBits ≤ value y.toBits) (hyL : value y.toBits ≤ value L.toBits)
    (fzl : Finite zl.toBits) (fzh : Finite zh.toBits) (hz : value zl.toBits ≤ value zh.toBits)
    {M : ℝ} (hM : M ≤ 2 ^ 400) (bzl : |value zl.toBits| ≤ M) (bzh : |value zh.toBits| ≤ M) :
    (Bounded (cellCos Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (Library.Numerics.Integration.Fourier.frequency L k) zl zh x y) (2 * (M * 1) + 1) ∧
      value (cellCos Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (Library.Numerics.Integration.Fourier.frequency L k) zl zh x y).lo.toBits ≤
      value (cellCos Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (Library.Numerics.Integration.Fourier.frequency L k) zl zh x y).hi.toBits) ∧
    (Bounded (cellSin Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (Library.Numerics.Integration.Fourier.frequency L k) zl zh x y) (2 * (M * 1) + 1) ∧
      value (cellSin Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (Library.Numerics.Integration.Fourier.frequency L k) zl zh x y).lo.toBits ≤
      value (cellSin Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        (Library.Numerics.Integration.Fourier.frequency L k) zl zh x y).hi.toBits) := by
  obtain ⟨bt, ct⟩ := phase_bounded hk hL (le_trans (by norm_num) hl) (hh.trans (by norm_num)) fx fy
    hx0 hxy hyL
  have bz : Bounded ⟨0, zl, zh⟩ M := ⟨rfl, fzl, fzh, bzl, bzh⟩
  have cz : Contains ⟨0, zl, zh⟩ (value zl.toBits) := ⟨rfl, fzl, fzh, le_rfl, hz⟩
  have bcos := cosI_bounded bt (by norm_num) ct
  have bsin := sinI_bounded bt (by norm_num) ct
  have mc := bmul bz bcos (by linarith)
  have ms := bmul bz bsin (by linarith)
  obtain ⟨-, -, -, l1, l2⟩ := (mul_sound mc.1).2.2 _ _ cz ((cosI_sound bcos.1).2 _ ct)
  obtain ⟨-, -, -, l3, l4⟩ := (mul_sound ms.1).2.2 _ _ cz ((sinI_sound bsin.1).2 _ ct)
  exact ⟨⟨mc, l1.trans l2⟩, ⟨ms, l3.trans l4⟩⟩

/-- `mean` on a mesh of `[0, L]` of fewer than `2^29` cells with `2^-20 ≤ L ≤ 2^20`, whose cells'
intervals are accepted, ordered, and at most `C ≤ 2^400` in magnitude, is accepted and at most
`2C + 1` in magnitude. -/
theorem mean_bounded {xs : Array Float} {cells : Array Interval} {n : UInt64} {L : Float}
    (h1 : xs.size < 2 ^ 64) (hn : n.toNat < 2 ^ 29) (hN : ValidNodes xs 0.0 L)
    (hsz : xs.size = n.toNat + 1) (hl : 1 / 2 ^ 20 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 20) {C : ℝ} (hC0 : 0 ≤ C) (hC : C ≤ 2 ^ 400)
    (hc : ∀ i < n.toNat, Bounded cells[i]! C ∧
      value cells[i]!.lo.toBits ≤ value cells[i]!.hi.toBits) :
    Bounded (mean xs cells n L) (2 * C + 1) := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  have hL : Finite L.toBits := hN.2.2.1
  unfold mean
  generalize hplo : (LeanExe.build n fun i => cells[i.toNat]!.lo) = plo
  generalize hphi : (LeanExe.build n fun i => cells[i.toNat]!.hi) = phi
  have hs1 : plo.size = n.toNat := by rw [← hplo]; exact LeanExe.Dialect.build_size _ _
  have hs2 : phi.size = n.toNat := by rw [← hphi]; exact LeanExe.Dialect.build_size _ _
  have hget : ∀ i < n.toNat, plo[i]! = cells[i]!.lo ∧ phi[i]! = cells[i]!.hi := fun i hi => by
    rw [← hplo, ← hphi, LeanExe.Dialect.build_get hi, LeanExe.Dialect.build_get hi,
      ofNat_toNat (by omega)]
    exact ⟨rfl, rfl⟩
  have hV : ValidMesh xs plo phi 0.0 L := by
    refine ⟨by rw [hs1]; exact hsz, by rw [hs1, hs2], hN, fun i hi => ?_⟩
    rw [hs1] at hi
    obtain ⟨e1, e2⟩ := hget i hi
    obtain ⟨⟨-, f1, f2, -, -⟩, hle⟩ := hc i hi
    rw [e1, e2]
    exact ⟨f1, f2, hle⟩
  have hw : ∑ i ∈ Finset.range plo.size, width xs i = value L.toBits := by
    rw [hs1]
    simp only [width]
    rw [Finset.sum_range_sub (fun i => node xs i)]
    have h0 : node xs 0 = 0 := by rw [hN.2.2.2.2.1, zero_lit_value.2]
    have hNn : node xs n.toNat = value L.toBits := by
      rw [← hN.2.2.2.2.2.1, hsz]; rfl
    rw [h0, hNn, sub_zero]
  have hmax : ∀ i ∈ Finset.range plo.size,
      max |value plo[i]!.toBits| |value phi[i]!.toBits| ≤ C := fun i hi => by
    rw [Finset.mem_range, hs1] at hi
    obtain ⟨e1, e2⟩ := hget i hi
    obtain ⟨⟨-, -, -, b1, b2⟩, -⟩ := hc i hi
    rw [e1, e2]
    exact max_le b1 b2
  have hS : panelMag xs plo phi ≤ C * value L.toBits := by
    unfold panelMag
    calc ∑ i ∈ Finset.range plo.size, width xs i * max |value plo[i]!.toBits| |value phi[i]!.toBits|
        ≤ ∑ i ∈ Finset.range plo.size, width xs i * C :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi)
            (width_nonneg hV (Finset.mem_range.mp hi))
      _ = C * value L.toBits := by rw [← Finset.sum_mul, hw, mul_comm]
  have hZ : valueMag plo phi ≤ (n.toNat : ℝ) * C := by
    unfold valueMag
    calc ∑ i ∈ Finset.range plo.size, max |value plo[i]!.toBits| |value phi[i]!.toBits|
        ≤ ∑ _i ∈ Finset.range plo.size, C := Finset.sum_le_sum hmax
      _ = (n.toNat : ℝ) * C := by rw [Finset.sum_const, Finset.card_range, hs1, nsmul_eq_mul]
  have hnR : (n.toNat : ℝ) < 2 ^ 29 := by exact_mod_cast hn
  have hS0 : 0 ≤ panelMag xs plo phi := panelMag_nonneg hV
  have hZ0 : 0 ≤ valueMag plo phi := valueMag_nonneg plo phi
  have hCL : C * value L.toBits ≤ 2 ^ 420 := by nlinarith
  have hacc := integratePanels_accepts h1 (by rw [hs1]; exact hn) (by rw [hs2]; omega) hV
    (by rw [zero_lit_value.2]; linarith) (by nlinarith)
  have h2' : plo.size < 2 ^ 64 := by rw [hs1]; omega
  have h3' : phi.size < 2 ^ 64 := by rw [hs2]; omega
  obtain ⟨fl, fh, -, -, -⟩ := integratePanels_ends h1 h2' h3' hacc
  obtain ⟨nl, nh⟩ := integratePanels_near h1 (by rw [hs1]; exact hn) h3' hacc
  obtain ⟨pl, ph⟩ := panel_abs_le hV
  rw [hs1] at nl nh
  set D := ((n.toNat : ℝ) + 2) * (panelMag xs plo phi / 2 ^ 48 + 1 / 2 ^ 1071) +
    valueMag plo phi / 2 ^ 1073 with hD
  set W := C * value L.toBits * (1 + 1 / 2 ^ 18) + (C + 1) / 2 ^ 1000 with hW
  have hDb : panelMag xs plo phi + D ≤ W := by
    rw [hD, hW]
    nlinarith
  have bI : Bounded (Library.Numerics.Integration.integratePanels xs plo phi 0.0 L) W := by
    refine ⟨hacc, fl, fh, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub
        (value (Library.Numerics.Integration.integratePanels xs plo phi 0.0 L).lo.toBits)
        (panelLow xs plo)
      linarith
    · have := abs_sub_abs_le_abs_sub
        (value (Library.Numerics.Integration.integratePanels xs plo phi 0.0 L).hi.toBits)
        (panelHigh xs plo phi)
      linarith
  have hWL : W / value L.toBits ≤ C * (1 + 1 / 2 ^ 18) + (C + 1) / 2 ^ 970 := by
    rw [div_le_iff₀ hp, hW]
    have : (C + 1) / 2 ^ 1000 ≤ (C + 1) / 2 ^ 970 * value L.toBits := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    nlinarith
  have hW0 : 0 ≤ W / value L.toBits := by rw [hW]; positivity
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  refine (div_point_bounded bI hL hp (by rw [hu, hη]; nlinarith)).mono ?_
  rw [hu, hη]
  nlinarith

/-- A negated interval keeps its bound. -/
theorem neg_bounded {X : Interval} {B : ℝ} (h : Bounded X B) : Bounded (neg X) B := by
  obtain ⟨s, fl, fh, bl, bh⟩ := h
  obtain ⟨g1, v1⟩ := neg_value fh
  obtain ⟨g2, v2⟩ := neg_value fl
  have e : neg X = ⟨0, -X.hi, -X.lo⟩ := by unfold neg; rw [ite_eq_left (by simp [s])]
  rw [e]
  exact ⟨rfl, g1, g2, by rw [v1, abs_neg]; exact bh, by rw [v2, abs_neg]; exact bl⟩

open Library.Numerics.Integration.Fourier (node_mem) in
/-- **Acceptance of one coefficient.**  On a mesh of `[0, L]` of fewer than `2^29` cells with
`2^-20 ≤ L ≤ 2^20`, `|k| ≤ 2^53`, and cells' intervals at most `M ≤ 2^390` in magnitude, both
intervals of `fourierCoeff` are accepted and at most `4M + 3` in magnitude. -/
theorem fourierCoeff_bounded {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (hn : zlo.size < 2 ^ 29) (h3 : zhi.size < 2 ^ 64)
    (hI : ValidInput xs zlo zhi L) (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hl : 1 / 2 ^ 20 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 20) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M ≤ 2 ^ 390)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ M ∧ |value zhi[i]!.toBits| ≤ M) :
    Bounded (fourierCoeff xs zlo zhi L k).1 (2 * (2 * (M * 1) + 1) + 1) ∧
      Bounded (fourierCoeff xs zlo zhi L k).2 (2 * (2 * (M * 1) + 1) + 1) := by
  have hV := hI.2
  have h2 : zlo.size < 2 ^ 64 := hn.trans (by norm_num)
  have hnn : zlo.size.toUInt64.toNat = zlo.size := toNat_toUInt64 h2
  have hL : Finite L.toBits := hV.2.2.1.2.2.1
  have cells : ∀ i < zlo.size,
      (Bounded (cellCos Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          (Library.Numerics.Integration.Fourier.frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]!)
          (2 * (M * 1) + 1) ∧
        value (cellCos Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          (Library.Numerics.Integration.Fourier.frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).lo.toBits ≤
        value (cellCos Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          (Library.Numerics.Integration.Fourier.frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).hi.toBits) ∧
      (Bounded (cellSin Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          (Library.Numerics.Integration.Fourier.frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]!)
          (2 * (M * 1) + 1) ∧
        value (cellSin Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          (Library.Numerics.Integration.Fourier.frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).lo.toBits ≤
        value (cellSin Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          (Library.Numerics.Integration.Fourier.frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).hi.toBits) := fun i hi => by
    obtain ⟨n0, -⟩ := node_mem hV (i := i) hi.le
    obtain ⟨-, nL⟩ := node_mem hV (i := i + 1) hi
    have hxs := hV.2.2.1.2.2.2.1
    have hsz := hV.1
    obtain ⟨fz1, fz2, hzle⟩ := hV.2.2.2 i hi
    exact cells_bounded hk hL hl hh (hxs i (by omega)) (hxs (i + 1) (by omega)) n0
      (hV.2.2.1.2.2.2.2.2.2 i (by omega)) nL fz1 fz2 hzle (by linarith) (hz i hi).1 (hz i hi).2
  have hget : ∀ i < zlo.size,
      (cosCells Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs zlo zhi
        L k)[i]! = cellCos Library.Numerics.Float64.Trig.invPi
          Library.Numerics.Float64.Trig.halfPi (Library.Numerics.Integration.Fourier.frequency L k)
          zlo[i]! zhi[i]! xs[i]! xs[i + 1]! ∧
        (sinCells Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs zlo
          zhi L k)[i]! = cellSin Library.Numerics.Float64.Trig.invPi
          Library.Numerics.Float64.Trig.halfPi (Library.Numerics.Integration.Fourier.frequency L k)
          zlo[i]! zhi[i]! xs[i]! xs[i + 1]! := fun i hi => by
    have hi' : i < zlo.size.toUInt64.toNat := by rw [hnn]; exact hi
    simp only [cosCells, sinCells]
    rw [LeanExe.Dialect.build_get hi', LeanExe.Dialect.build_get hi', ofNat_toNat (by omega),
      Library.Numerics.Integration.ofNat_succ_toNat (by omega)]
    exact ⟨rfl, rfl⟩
  have hC : 2 * (M * 1) + 1 ≤ 2 ^ 400 := by nlinarith
  have mc := mean_bounded h1 (by rw [hnn]; exact hn) hV.2.2.1 (by rw [hnn]; exact hV.1) hl hh
    (by positivity) hC fun i hi => by rw [hnn] at hi; rw [(hget i hi).1]; exact (cells i hi).1
  have ms := mean_bounded h1 (by rw [hnn]; exact hn) hV.2.2.1 (by rw [hnn]; exact hV.1) hl hh
    (by positivity) hC fun i hi => by rw [hnn] at hi; rw [(hget i hi).2]; exact (cells i hi).2
  have hac : Library.Numerics.Integration.Fourier.allAccepted
      (cosCells Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs zlo zhi
        L k) zlo.size.toUInt64 = true :=
    allAccepted_iff.mpr fun i hi => by
      rw [hnn] at hi; rw [(hget i hi).1]; exact (cells i hi).1.1.1
  have has : Library.Numerics.Integration.Fourier.allAccepted
      (sinCells Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs zlo zhi
        L k) zlo.size.toUInt64 = true :=
    allAccepted_iff.mpr fun i hi => by
      rw [hnn] at hi; rw [(hget i hi).2]; exact (cells i hi).2.1.1
  have mn := neg_bounded ms
  rw [fourierCoeff_eq, ite_eq_left (by
    rw [Bool.and_eq_true, validInput_iff h1 h2 h3, modeOk_iff]
    exact ⟨hI, hk⟩), modeCoeff_eq, ite_eq_left (by
      simp only [hac, has, mc.1, mn.1, beq_self_eq_true, Bool.and_self])]
  exact ⟨mc, mn⟩

open Library.Numerics.Integration.Fourier (count_toNat mode_toInt fourierCoeff_sound) in
/-- **Acceptance of the coefficients of a field.**  For a field of `cin` channels whose value
intervals are finite, ordered, and at most `M ≤ 2^390` in magnitude on the cells of a mesh of
`[0, L]` with `2^-20 ≤ L ≤ 2^20`, `coeffField` is accepted, and each of its intervals is finite,
ordered, and at most `4M + 3` in magnitude. -/
theorem coeffField_bounded {xs vlo vhi : Array Float} {L : Float} {n cin K : UInt64}
    (hxs : xs.size = n.toNat + 1) (hn : n.toNat ≤ 2 ^ 20) (hcin : cin.toNat ≤ 256)
    (hK : K.toNat ≤ 1024) (hN : ValidNodes xs 0.0 L) (hp : 0 < value L.toBits)
    (hl : 1 / 2 ^ 20 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 20) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : M ≤ 2 ^ 390)
    (hv : ∀ j < cin.toNat, ∀ i < n.toNat, Finite vlo[j * n.toNat + i]!.toBits ∧
      Finite vhi[j * n.toNat + i]!.toBits ∧
      value vlo[j * n.toNat + i]!.toBits ≤ value vhi[j * n.toNat + i]!.toBits ∧
      |value vlo[j * n.toNat + i]!.toBits| ≤ M ∧ |value vhi[j * n.toNat + i]!.toBits| ≤ M) :
    (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L vlo
      vhi n cin K).status = 0 ∧
    ∀ t < cin.toNat * (2 * K.toNat + 1),
      Bounded ⟨0, (coeffField Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi xs L vlo vhi n cin K).relo[t]!,
        (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L
          vlo vhi n cin K).rehi[t]!⟩ (2 * (2 * (M * 1) + 1) + 1) ∧
      value (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        xs L vlo vhi n cin K).relo[t]!.toBits ≤
        value (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          xs L vlo vhi n cin K).rehi[t]!.toBits ∧
      Bounded ⟨0, (coeffField Library.Numerics.Float64.Trig.invPi
        Library.Numerics.Float64.Trig.halfPi xs L vlo vhi n cin K).imlo[t]!,
        (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L
          vlo vhi n cin K).imhi[t]!⟩ (2 * (2 * (M * 1) + 1) + 1) ∧
      value (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
        xs L vlo vhi n cin K).imlo[t]!.toBits ≤
        value (coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
          xs L vlo vhi n cin K).imhi[t]!.toBits := by
  have hm : (2 * K + 1).toNat = 2 * K.toNat + 1 := count_toNat (by omega)
  have hcmb : cin.toNat * (2 * K.toNat + 1) ≤ 256 * 2049 := Nat.mul_le_mul hcin (by omega)
  have hcm : (cin * (2 * K + 1)).toNat = cin.toNat * (2 * K.toNat + 1) := by
    rw [w_mul (by rw [hm]; omega), hm]
  set m := 2 * K + 1 with hmdef
  set cs := LeanExe.build (cin * m) fun t =>
    fourierCoeffWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
      (LeanExe.build n fun i => vlo[((t / m) * n + i).toNat]!)
      (LeanExe.build n fun i => vhi[((t / m) * n + i).toNat]!) L
      ((t % m).toInt64 - K.toInt64) with hcs
  -- the entry `t` of `cs` and its bounds
  have entry : ∀ t < cin.toNat * (2 * K.toNat + 1),
      Bounded cs[t]!.1 (2 * (2 * (M * 1) + 1) + 1) ∧ Bounded cs[t]!.2 (2 * (2 * (M * 1) + 1) + 1) ∧
        value cs[t]!.1.lo.toBits ≤ value cs[t]!.1.hi.toBits ∧
        value cs[t]!.2.lo.toBits ≤ value cs[t]!.2.hi.toBits := by
    intro t ht
    set j := t / (2 * K.toNat + 1)
    set q := t % (2 * K.toNat + 1)
    have hj : j < cin.toNat := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have hq : q < 2 * K.toNat + 1 := Nat.mod_lt _ (by omega)
    have hdiv : UInt64.ofNat t / m = UInt64.ofNat j := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, ofNat_toNat (by omega), ofNat_toNat (by omega), hm]
    have hmod : UInt64.ofNat t % m = UInt64.ofNat q := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, ofNat_toNat (by omega), ofNat_toNat (by omega), hm]
    have hcs' : cs[t]! = fourierCoeff xs
        (LeanExe.build n fun i => vlo[(UInt64.ofNat j * n + i).toNat]!)
        (LeanExe.build n fun i => vhi[(UInt64.ofNat j * n + i).toNat]!) L
        ((UInt64.ofNat q).toInt64 - K.toInt64) := by
      rw [hcs, LeanExe.Dialect.build_get (by rw [hcm]; exact ht), hdiv, hmod]
      rfl
    have hsl : ∀ A : Array Float, ∀ i < n.toNat,
        (LeanExe.build n fun i => A[(UInt64.ofNat j * n + i).toNat]!)[i]! = A[j * n.toNat + i]! :=
      fun A i hi => by
        have hj' : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
        have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
        have m1 : j * n.toNat ≤ 256 * 2 ^ 20 := Nat.mul_le_mul (by omega) hn
        rw [LeanExe.Dialect.build_get hi, toNat_mul_add (by rw [hj', hi']; omega), hj', hi']
    have hsz : ∀ A : Array Float, (LeanExe.build n fun i => A[(UInt64.ofNat j * n + i).toNat]!).size
        = n.toNat := fun A => LeanExe.Dialect.build_size _ _
    have hI : ValidInput xs (LeanExe.build n fun i => vlo[(UInt64.ofNat j * n + i).toNat]!)
        (LeanExe.build n fun i => vhi[(UInt64.ofNat j * n + i).toNat]!) L := by
      refine ⟨hp, by rw [hsz]; exact hxs, by rw [hsz, hsz], hN, fun i hi => ?_⟩
      rw [hsz] at hi
      rw [hsl vlo i hi, hsl vhi i hi]
      obtain ⟨f1, f2, o, -, -⟩ := hv j hj i hi
      exact ⟨f1, f2, o⟩
    obtain ⟨e, he⟩ := mode_toInt (K := K) (by omega) (j := q) hq
    have hb := fourierCoeff_bounded (k := (UInt64.ofNat q).toInt64 - K.toInt64)
      (by omega) (by rw [hsz]; omega) (by rw [hsz]; omega) hI (by rw [e]; exact he) hl hh hM0 hM
      fun i hi => by
        rw [hsz] at hi
        rw [hsl vlo i hi, hsl vhi i hi]
        obtain ⟨-, -, -, b1, b2⟩ := hv j hj i hi
        exact ⟨b1, b2⟩
    obtain ⟨-, -, ⟨⟨x1, cx1⟩, ⟨x2, cx2⟩⟩, -⟩ := fourierCoeff_sound (by omega) (by rw [hsz]; omega)
      (by rw [hsz]; omega) hb.1.1
    rw [hcs']
    exact ⟨hb.1, hb.2, cx1.2.2.2.1.trans cx1.2.2.2.2, cx2.2.2.2.1.trans cx2.2.2.2.2⟩
  have hl' : (LeanExe.loop (cin * m) true fun t ok =>
      ok && (cs[t.toNat]!.1.status == 0 && cs[t.toNat]!.2.status == 0)) = true := by
    refine LeanExe.Dialect.loop_and_iff.mpr fun t ht => ?_
    rw [hcm] at ht
    rw [ofNat_toNat (by omega)]
    obtain ⟨b1, b2, -, -⟩ := entry t ht
    simp only [b1.1, b2.1, beq_self_eq_true, Bool.and_self]
  have hcf : coeffField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      xs L vlo vhi n cin K =
      ⟨0, LeanExe.build (cin * m) fun t => cs[t.toNat]!.1.lo,
        LeanExe.build (cin * m) fun t => cs[t.toNat]!.1.hi,
        LeanExe.build (cin * m) fun t => cs[t.toNat]!.2.lo,
        LeanExe.build (cin * m) fun t => cs[t.toNat]!.2.hi⟩ := by
    show (if (LeanExe.loop (cin * m) true fun t ok =>
        ok && (cs[t.toNat]!.1.status == 0 && cs[t.toNat]!.2.status == 0)) then _ else _) = _
    rw [ite_eq_left hl']
  rw [hcf]
  refine ⟨rfl, fun t ht => ?_⟩
  have hb : ∀ f : (Interval × Interval) → Float,
      (LeanExe.build (cin * m) fun t => f cs[t.toNat]!)[t]! = f cs[t]! := fun f => by
    rw [LeanExe.Dialect.build_get (by rw [hcm]; exact ht), ofNat_toNat (by omega)]
  simp only
  rw [hb (fun p => p.1.lo), hb (fun p => p.1.hi), hb (fun p => p.2.lo), hb (fun p => p.2.hi)]
  obtain ⟨⟨-, f1, f2, b1, b2⟩, ⟨-, g1, g2, c1, c2⟩, o1, o2⟩ := entry t ht
  exact ⟨⟨rfl, f1, f2, b1, b2⟩, o1, ⟨rfl, g1, g2, c1, c2⟩, o2⟩

end Library.Numerics.Fourier.Fno
