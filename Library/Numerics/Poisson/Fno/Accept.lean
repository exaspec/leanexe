module

public import Library.Numerics.Poisson.Fno.Proof
public import Library.Numerics.Fourier.Fno.Accept
public import Library.Numerics.Poisson.Checker.Accept

@[expose] public section

/-!
The checker against its relation.  `fnoPoissonCheck_spec` composes the network family's
`fno_sound_spec`, whose output jets enclose the exact network on every cell for every family that
the input jets enclose, with the per-cell residual and boundary bounds of `Proof.lean`, the
polynomial checker's `finish_bounds`, and the Poisson family's `poisson_stability`.  For acceptance,
the network family's `fno_accepts` bounds the output jets by the budget after the last layer, which
bounds each cell's residual interval and the boundary intervals, and `finish_accepts` takes the
words.
-/

set_option exponentiation.threshold 4096

namespace Library.Numerics.Poisson.Fno

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Integration (node ValidNodes)
open Library.Numerics.LinearAlgebra.Interval (toNat_toUInt64)
open Library.Numerics.Polynomial (Bounded point_bounded)
open Library.Numerics.Fourier.Fno (ValidFno FieldJets FnoLimits budget fno fno_sound_spec
  fno_accepts cell_of_point node_zero node_last nodes_mono budget_ge_one)
open Library.Numerics.Fourier.Layer (cellAt)
open Library.Numerics.Poisson.Checker (Report finish finish_bounds finish_accepts neg_bounded)
open Library.Numerics.Poisson.Rectangle.Checker (maxLoop_accepts slope_le)
open Library.Numerics.Interval.Cells (slope)

/-- `[lo[i], hi[i]]` with finite ends in order contains its lower end. -/
theorem cellI_contains {lo hi : Array Float} {i : UInt64} (fl : Finite lo[i.toNat]!.toBits)
    (fh : Finite hi[i.toNat]!.toBits) (o : value lo[i.toNat]!.toBits ≤ value hi[i.toNat]!.toBits) :
    Contains (cellI lo hi i) (value lo[i.toNat]!.toBits) :=
  ⟨rfl, fl, fh, le_rfl, o⟩

/-- A cell's residual bound within `2 (M + M₀) + 1` for second-derivative ends at most `M` and
forcing ends at most `M₀`. -/
theorem cellResidual_accepts {alo ahi d2lo d2hi : Array Float} {i : UInt64} {M M₀ : ℝ}
    (hd : Bounded (cellI d2lo d2hi i) M)
    (hdo : value d2lo[i.toNat]!.toBits ≤ value d2hi[i.toNat]!.toBits)
    (ha : Bounded (cellI alo ahi i) M₀)
    (hao : value alo[i.toNat]!.toBits ≤ value ahi[i.toNat]!.toBits) (hM : M + M₀ ≤ 2 ^ 890) :
    (0.0 : Float) ≤ cellResidual alo ahi d2lo d2hi i ∧
      Finite (cellResidual alo ahi d2lo d2hi i).toBits ∧
      value (cellResidual alo ahi d2lo d2hi i).toBits ≤ residualCeiling M M₀ := by
  have cd := cellI_contains hd.2.1 hd.2.2.1 hdo
  have ca := cellI_contains ha.2.1 ha.2.2.1 hao
  exact slope_le (bsub (neg_bounded hd) ha hM)
    (encloses_sub (encloses_neg fun _ => cd) fun _ => ca)

/-- A boundary gap within `2 (M + |g|) + 1` for value ends at most `M`. -/
theorem endGap_accepts {vlo vhi : Array Float} {i : UInt64} {g : Float} {M : ℝ}
    (hv : Bounded (cellI vlo vhi i) M)
    (ho : value vlo[i.toNat]!.toBits ≤ value vhi[i.toNat]!.toBits) (hg : Finite g.toBits)
    (hM : M + |value g.toBits| ≤ 2 ^ 890) :
    (0.0 : Float) ≤ endGap vlo vhi i g ∧ Finite (endGap vlo vhi i g).toBits ∧
      value (endGap vlo vhi i g).toBits ≤ 2 * (M + |value g.toBits|) + 1 := by
  have cv := cellI_contains hv.2.1 hv.2.2.1 ho
  exact slope_le (bsub hv (point_bounded hg) hM)
    (encloses_sub (fun _ => cv) fun _ => Library.Numerics.Poisson.Network.contains_point hg)

/-- The bounded interval of a cell from a `Small` jet's second derivative. -/
theorem small_d2 {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {k : ℕ} {M : ℝ} (hk : k < 2 ^ 64)
    (h : Small (cellAt vlo vhi d1lo d1hi d2lo d2hi k) M) :
    Bounded (cellI d2lo d2hi (UInt64.ofNat k)) M ∧
      value d2lo[(UInt64.ofNat k).toNat]!.toBits ≤ value d2hi[(UInt64.ofNat k).toNat]!.toBits := by
  have hb := h.bounded.2.2
  have hp := (h (cellAt vlo vhi d1lo d1hi d2lo d2hi k).d2 (by simp)).1
  rw [cellAt_d2 hk] at hb hp
  exact ⟨hb, hp.2.2.2⟩

theorem small_val {vlo vhi d1lo d1hi d2lo d2hi : Array Float} {k : ℕ} {M : ℝ} (hk : k < 2 ^ 64)
    (h : Small (cellAt vlo vhi d1lo d1hi d2lo d2hi k) M) :
    Bounded (cellI vlo vhi (UInt64.ofNat k)) M ∧
      value vlo[(UInt64.ofNat k).toNat]!.toBits ≤ value vhi[(UInt64.ofNat k).toNat]!.toBits := by
  have hb := h.bounded.1
  have hp := (h (cellAt vlo vhi d1lo d1hi d2lo d2hi k).val (by simp)).1
  rw [cellAt_val hk] at hb hp
  exact ⟨hb, hp.2.2.2⟩

/-- **The checker against its relation** for arrays of fewer than `2^29` elements. -/
theorem fnoPoissonCheck_spec (xs : Array Float) (L : Float)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (kinds widths modes : Array UInt64)
    (P : Array Float) (g₀ g₁ tol : Float) (h0 : xs.size < 2 ^ 29) (hk : kinds.size < 2 ^ 29)
    (hw : widths.size < 2 ^ 29) (hm : modes.size < 2 ^ 29) (hP : P.size < 2 ^ 29)
    (h1 : vlo.size < 2 ^ 29) (h2 : vhi.size < 2 ^ 29) (h3 : d1lo.size < 2 ^ 29)
    (h4 : d1hi.size < 2 ^ 29) (h5 : d2lo.size < 2 ^ 29) (h6 : d2hi.size < 2 ^ 29) :
    PoissonFnoSpec xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol
      (fnoPoissonCheck xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol) := by
  have hiff := poissonFnoOk_iff (xs := xs) (L := L) (vlo := vlo) (vhi := vhi) (d1lo := d1lo)
    (d1hi := d1hi) (d2lo := d2lo) (d2hi := d2hi) (kinds := kinds) (widths := widths)
    (modes := modes) (P := P) (g₀ := g₀) (g₁ := g₁) (tol := tol) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  by_cases hin : poissonFnoOk xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol = true
  swap
  · unfold fnoPoissonCheck fnoPoissonCheckWith
    rw [ite_eq_right hin]
    have hnv : ¬ValidPoissonFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol :=
      fun h => hin (hiff.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h hnv⟩
  have hV := hiff.mp hin
  obtain ⟨hF, w0, wN, f0, f1, ft⟩ := hV
  have hF' := hF
  obtain ⟨hs2, hs20, pL, hN, -, -, -, -, -, -, -, -, hJ⟩ := hF'
  have fL : Finite L.toBits := hN.2.2.1
  have hS := fno_sound_spec xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P h0 hk hw hm hP
    h1 h2 h3 h4 h5 h6
  have hA : ∀ B M₀, PoissonFnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁
      B M₀ → (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).status = 0 ∧
      ∀ k < widths[kinds.size]!.toNat * (xs.size - 1),
        Small (cellAt (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).vlo
          (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).vhi
          (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).d1lo
          (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).d1hi
          (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).d2lo
          (fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P).d2hi k)
          (budget kinds widths modes (value L.toBits) B M₀ kinds.size) :=
    fun B M₀ hl => fno_accepts xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P h0 hk hw hm
      hP h1 h2 h3 h4 h5 h6 hF hl.1
  rw [wN, one_mul] at hA
  unfold fnoPoissonCheck fnoPoissonCheckWith
  rw [ite_eq_left hin]
  dsimp only
  rw [show Library.Numerics.Fourier.Fno.fnoWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P =
    fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P from rfl]
  generalize fno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P = r at hS hA ⊢
  -- The mesh's cells and the words of their indices.
  have hsz : xs.size = (xs.size - 1) + 1 := by omega
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_toUInt64 (by omega)]; simp; omega),
      toNat_toUInt64 (by omega)]; rfl
  have hlast : xs.size.toUInt64 - 1 - 1 = UInt64.ofNat (xs.size - 1 - 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; simp; omega), hn,
      Library.Numerics.LinearAlgebra.Interval.ofNat_toNat (by omega)]; rfl
  have hzero : (0 : UInt64) = UInt64.ofNat 0 := rfl
  by_cases hst : r.status = 0
  swap
  · rw [ite_eq_right fun h => hst (beq_iff_eq.mp h)]
    exact ⟨Or.inr (Or.inr (Or.inr rfl)),
      ⟨fun h => absurd h (by decide), fun h => absurd ⟨hF, w0, wN, f0, f1, ft⟩ h⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ B M₀ hl => absurd (hA B M₀ hl).1 hst⟩
  rw [ite_eq_left (beq_iff_eq.mpr hst)]
  obtain ⟨-, hvj, htr⟩ := hS.2.2 hst
  rw [wN, one_mul] at hvj
  rw [wN, w0] at htr
  -- The input's forcing intervals.
  obtain ⟨⟨-, -, hbox⟩, -, -⟩ := hJ
  rw [w0, one_mul] at hbox
  -- Under the stated limits, every flag holds and the words lie within the ceilings.
  have hmod : ∀ B M₀, PoissonFnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁
      B M₀ →
      (residualMax vlo vhi r.d2lo r.d2hi (xs.size.toUInt64 - 1)).1 = true ∧
      Finite (residualMax vlo vhi r.d2lo r.d2hi (xs.size.toUInt64 - 1)).2.toBits ∧
      value (residualMax vlo vhi r.d2lo r.d2hi (xs.size.toUInt64 - 1)).2.toBits ≤
        residualCeiling (budget kinds widths modes (value L.toBits) B M₀ kinds.size) M₀ ∧
      ((0.0 : Float) ≤ endGap r.vlo r.vhi 0 g₀ ∧ Finite (endGap r.vlo r.vhi 0 g₀).toBits ∧
        value (endGap r.vlo r.vhi 0 g₀).toBits ≤
          2 * (budget kinds widths modes (value L.toBits) B M₀ kinds.size +
            |value g₀.toBits|) + 1) ∧
      ((0.0 : Float) ≤ endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁ ∧
        Finite (endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁).toBits ∧
        value (endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁).toBits ≤
          2 * (budget kinds widths modes (value L.toBits) B M₀ kinds.size +
            |value g₁.toBits|) + 1) := by
    intro B M₀ hl
    have hsm := (hA B M₀ hl).2
    obtain ⟨⟨-, -, hB1, -, -, hM1, hin0, -⟩, hbN, hM0, hg0, hg1⟩ := hl
    have hM : 1 ≤ budget kinds widths modes (value L.toBits) B M₀ kinds.size :=
      budget_ge_one pL hB1 hM1 _
    have h890 : (2 : ℝ) ^ 590 + 2 ^ 590 ≤ 2 ^ 890 := by norm_num
    have h890' : (2 : ℝ) ^ 590 + 2 ^ 800 ≤ 2 ^ 890 := by norm_num
    have rc : 0 ≤ residualCeiling (budget kinds widths modes (value L.toBits) B M₀ kinds.size) M₀ := by
      unfold residualCeiling; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    rotate_right 2
    · rw [hzero]
      obtain ⟨hv, ho⟩ := small_val (k := 0) (by norm_num) (hsm 0 (by omega))
      exact endGap_accepts hv ho f0 (by linarith)
    · rw [hlast]
      obtain ⟨hv, ho⟩ := small_val (k := xs.size - 1 - 1) (by omega) (hsm _ (by omega))
      exact endGap_accepts hv ho f1 (by linarith)
    all_goals
      have key := maxLoop_accepts (n := xs.size.toUInt64 - 1) (p := (true, 0.0))
        (ok := fun i => decide ((0.0 : Float) ≤ cellResidual vlo vhi r.d2lo r.d2hi i))
        (w := fun i => cellResidual vlo vhi r.d2lo r.d2hi i)
        (M := residualCeiling (budget kinds widths modes (value L.toBits) B M₀ kinds.size) M₀)
        (fun k hk => by
          rw [hn] at hk
          obtain ⟨hdB, hdo⟩ := small_d2 (k := k) (by omega) (hsm k hk)
          have ik : (UInt64.ofNat k).toNat = k :=
            Library.Numerics.LinearAlgebra.Interval.ofNat_toNat (by omega)
          obtain ⟨fl, fh, o⟩ := hbox k hk
          have ml := hin0 vlo (by simp) k (by rw [w0, one_mul]; exact hk)
          have mh := hin0 vhi (by simp) k (by rw [w0, one_mul]; exact hk)
          have hAb : Bounded (cellI vlo vhi (UInt64.ofNat k)) M₀ := by
            refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [cellI, ik] <;> assumption
          obtain ⟨o', f', v'⟩ := cellResidual_accepts hdB hdo hAb (by rw [ik]; exact o)
            (by linarith)
          exact ⟨decide_eq_true o', f', v'⟩)
        rfl zero_lit_value.1 (by rw [zero_lit_value.2]; exact rc)
      unfold residualMax
    · exact key.1
    · exact key.2.1
    · exact key.2.2
  -- The prediction's enclosures on every cell, for every family.
  have hcell : ∀ z, FieldJets xs (xs.size - 1) 1 vlo vhi d1lo d1hi d2lo d2hi z →
      ∀ i < xs.size - 1, ∀ t ∈ Icc (node xs i) (node xs (i + 1)),
        Contains (cellI r.vlo r.vhi (UInt64.ofNat i)) (prediction P kinds widths modes L z t) ∧
        Contains (cellI r.d2lo r.d2hi (UInt64.ofNat i))
          (deriv (deriv (prediction P kinds widths modes L z)) t) ∧
        Contains (cellI vlo vhi (UInt64.ofNat i)) (z 0 t) := by
    intro z hz i hi t ht
    have ho := htr z hz 0 (by omega) i hi
    have hi' := hz 0 (by omega) i hi
    rw [zero_mul, zero_add] at ho hi'
    refine ⟨?_, ?_, ?_⟩
    · rw [← cellAt_val (by omega)]
      obtain ⟨f₁, f₂, hf⟩ := ho
      exact (hf t ht).2.2.1
    · rw [← cellAt_d2 (by omega)]
      exact ho.deriv2_mem ht
    · rw [← cellAt_val (by omega)]
      obtain ⟨f₁, f₂, hf⟩ := hi'
      exact (hf t ht).2.2.1
  have hreg : ∀ z, FieldJets xs (xs.size - 1) 1 vlo vhi d1lo d1hi d2lo d2hi z →
      Regular (value L.toBits) (prediction P kinds widths modes L z) := fun z hz =>
    regular_of_jetOn (cell_of_point hF) fun i hi => htr z hz 0 (by omega) i hi
  have hmono := nodes_mono hN hsz
  have hn0 := node_zero hN
  have hnL := node_last hN hsz
  by_cases hok : ((residualMax vlo vhi r.d2lo r.d2hi (xs.size.toUInt64 - 1)).1 &&
      decide ((0.0 : Float) ≤ endGap r.vlo r.vhi 0 g₀) &&
      decide ((0.0 : Float) ≤ endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁)) = true
  swap
  · rw [ite_eq_right hok]
    have hno : ∀ B M₀, ¬PoissonFnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁
        B M₀ := fun B M₀ hl => by
      apply hok
      obtain ⟨f1', -, -, ⟨o0, -, -⟩, ⟨o1, -, -⟩⟩ := hmod B M₀ hl
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨f1', o0⟩, o1⟩
    exact ⟨Or.inr (Or.inr (Or.inr rfl)),
      ⟨fun h => absurd h (by decide), fun h => absurd ⟨hF, w0, wN, f0, f1, ft⟩ h⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ B M₀ hl => absurd hl (hno B M₀)⟩
  rw [ite_eq_left hok]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨he, hb0⟩, hb1⟩ := hok
  obtain ⟨fe, e0, hres⟩ := residualMax_sound he
  obtain ⟨fd0, d00, hd0⟩ := endGap_sound f0 hb0
  obtain ⟨fd1, d10, hd1⟩ := endGap_sound f1 hb1
  obtain ⟨fdm, vdm⟩ := fmax_value fd0 fd1
  have hδ0 : 0 ≤ value (fmax (endGap r.vlo r.vhi 0 g₀)
      (endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁)).toBits := by
    rw [vdm]; exact le_max_of_le_left d00
  -- Every family: regularity, the residual, the boundary errors, and the stability bound.
  have hfam : ∀ z, FieldJets xs (xs.size - 1) 1 vlo vhi d1lo d1hi d2lo d2hi z →
      Regular (value L.toBits) (prediction P kinds widths modes L z) ∧
      (∀ t ∈ Icc 0 (value L.toBits), |-deriv (deriv (prediction P kinds widths modes L z)) t -
        z 0 t| ≤ value (residualMax vlo vhi r.d2lo r.d2hi (xs.size.toUInt64 - 1)).2.toBits) ∧
      |prediction P kinds widths modes L z 0 - value g₀.toBits| ≤
        value (fmax (endGap r.vlo r.vhi 0 g₀)
          (endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁)).toBits ∧
      |prediction P kinds widths modes L z (value L.toBits) - value g₁.toBits| ≤
        value (fmax (endGap r.vlo r.vhi 0 g₀)
          (endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁)).toBits := by
    intro z hz
    refine ⟨hreg z hz, fun t ht => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, hti⟩ := cell_of_point hF t ht
      obtain ⟨ok, le⟩ := hres i (by rw [hn]; exact hi)
      obtain ⟨-, hv2, ha⟩ := hcell z hz i hi t hti
      exact ((cellResidual_sound ok).2.2 _ _ hv2 ha).trans le
    · have h0c := (hcell z hz 0 (by omega) (node xs 0) ⟨le_rfl, hmono 0 (by omega)⟩).1
      rw [hn0, ← hzero] at h0c
      rw [vdm]
      exact (hd0 _ h0c).trans (le_max_left _ _)
    · have e : xs.size - 1 - 1 + 1 = xs.size - 1 := by omega
      have m1 : node xs (xs.size - 1 - 1) ≤ node xs (xs.size - 1) := by
        have := hmono (xs.size - 1 - 1) (by omega)
        rwa [e] at this
      have hlc := (hcell z hz (xs.size - 1 - 1) (by omega) (node xs (xs.size - 1))
        ⟨m1, le_of_eq (congrArg (node xs) e.symm)⟩).1
      rw [hnL, ← hlast] at hlc
      rw [vdm]
      exact (hd1 _ hlc).trans (le_max_right _ _)
  have stab : ∀ B : Float, value (fmax (endGap r.vlo r.vhi 0 g₀)
      (endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁)).toBits + value L.toBits ^ 2 / 8 *
        value (residualMax vlo vhi r.d2lo r.d2hi (xs.size.toUInt64 - 1)).2.toBits ≤
        value B.toBits →
      ∀ z, FieldJets xs (xs.size - 1) 1 vlo vhi d1lo d1hi d2lo d2hi z →
      ∀ u, Solves (value L.toBits) (z 0) (value g₀.toBits) (value g₁.toBits) u →
        ∀ t ∈ Icc 0 (value L.toBits), |prediction P kinds widths modes L z t - u t| ≤
          value B.toBits := fun B hB z hz u hu t ht => by
    obtain ⟨hr, hres', hb0', hb1'⟩ := hfam z hz
    exact (poisson_stability hu hr (fun s hs => hres' s (Ioo_subset_Icc_self hs)) hb0' hb1' t
      ht).trans hB
  have hwords : ∀ B M₀, PoissonFnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀
      g₁ B M₀ →
      value (residualMax vlo vhi r.d2lo r.d2hi (xs.size.toUInt64 - 1)).2.toBits ≤
        residualCeiling (budget kinds widths modes (value L.toBits) B M₀ kinds.size) M₀ ∧
      value (fmax (endGap r.vlo r.vhi 0 g₀)
        (endGap r.vlo r.vhi (xs.size.toUInt64 - 1 - 1) g₁)).toBits ≤
        boundaryCeiling (budget kinds widths modes (value L.toBits) B M₀ kinds.size) g₀ g₁ :=
    fun B M₀ hl => by
      obtain ⟨-, -, e3, ⟨-, -, v0⟩, ⟨-, -, v1⟩⟩ := hmod B M₀ hl
      have m0 := le_max_left |value g₀.toBits| |value g₁.toBits|
      have m1 := le_max_right |value g₀.toBits| |value g₁.toBits|
      refine ⟨e3, ?_⟩
      rw [vdm]
      unfold boundaryCeiling
      exact max_le (v0.trans (by linarith)) (v1.trans (by linarith))
  unfold finish
  dsimp only
  split_ifs with hfin hle
  · obtain ⟨fb, lo, hi⟩ := finish_bounds pL.le e0 hδ0 hfin
    exact ⟨Or.inl rfl, ⟨fun h => absurd (show (0 : UInt64) = 1 from h) (by decide),
      fun h => absurd ⟨hF, w0, wN, f0, f1, ft⟩ h⟩,
      fun _ => ⟨fb, fe, fdm, lo, hi, fun z hz => ⟨(hfam z hz).1, (hfam z hz).2.1,
        (hfam z hz).2.2.1, (hfam z hz).2.2.2, stab _ lo z hz⟩⟩,
      fun _ => (le_iff_value fb ft).mp hle,
      fun h => absurd (show (0 : UInt64) = 2 from h) (by decide),
      fun _ B M₀ hl => ⟨Or.inl rfl, hwords B M₀ hl⟩⟩
  · obtain ⟨fb, lo, hi⟩ := finish_bounds pL.le e0 hδ0 hfin
    exact ⟨Or.inr (Or.inr (Or.inl rfl)),
      ⟨fun h => absurd (show (2 : UInt64) = 1 from h) (by decide),
        fun h => absurd ⟨hF, w0, wN, f0, f1, ft⟩ h⟩,
      fun _ => ⟨fb, fe, fdm, lo, hi, fun z hz => ⟨(hfam z hz).1, (hfam z hz).2.1,
        (hfam z hz).2.2.1, (hfam z hz).2.2.2, stab _ lo z hz⟩⟩,
      fun h => absurd (show (2 : UInt64) = 0 from h) (by decide),
      fun _ => lt_of_not_ge fun h => hle ((le_iff_value fb ft).mpr h),
      fun _ B M₀ hl => ⟨Or.inr rfl, hwords B M₀ hl⟩⟩
  · have hno : ∀ B M₀, ¬PoissonFnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀
        g₁ B M₀ := fun B M₀ hl => by
      apply hfin
      obtain ⟨he3, hd3⟩ := hwords B M₀ hl
      obtain ⟨⟨-, hLu, hB1, -, -, hM1, -, -⟩, hbN, hM0, hg0, hg1⟩ := hl
      have hM := budget_ge_one (kinds := kinds) (widths := widths) (modes := modes) pL hB1 hM1
        kinds.size
      have mg := max_le hg0 hg1
      refine finish_accepts fL pL (hLu.trans (by norm_num)) fe e0 (he3.trans ?_) fdm hδ0
        (hd3.trans ?_)
      · unfold residualCeiling
        have : (2 : ℝ) * (2 ^ 590 + 2 ^ 590) + 1 ≤ 2 ^ 600 := by norm_num
        linarith
      · unfold boundaryCeiling
        have : (2 : ℝ) * (2 ^ 590 + 2 ^ 800) + 1 ≤ 2 ^ 850 := by norm_num
        linarith
    exact ⟨Or.inr (Or.inr (Or.inr rfl)),
      ⟨fun h => absurd h (by decide), fun h => absurd ⟨hF, w0, wN, f0, f1, ft⟩ h⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ B M₀ hl => absurd hl (hno B M₀)⟩

end Library.Numerics.Poisson.Fno
