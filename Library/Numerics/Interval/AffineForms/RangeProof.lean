module

public import Library.Numerics.Interval.AffineForms.Proof

@[expose] public section

/-!
The soundness, distance, and acceptance of `formRange`.  Row `j` of the radius map sums
`|gⱼᵢ| hᵢ` and `rⱼ` (`range_sum`); the interval matrix-vector map rounds the sum upward to `Rⱼ`, and
the interval of form `j` is `cⱼ - Rⱼ` rounded down and `cⱼ + Rⱼ` rounded up, which contains the
range of every represented function by `represents_range`.
-/

namespace Library.Numerics.Interval.AffineForms

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-- Row `j` of the radius map at the values, through a function `φ` of each weight and value. -/
theorem range_sum (φ : ℝ → ℝ) {g r h : Array Float} {m p : UInt64} (hm : m.toNat < 2 ^ 29)
    (hp : p.toNat < 2 ^ 29) (hfg : ∀ e < p.toNat * m.toNat, Finite g[e]!.toBits)
    (j : Fin m.toNat) :
    ∑ q ∈ Finset.range (p.toNat + 1),
        φ (value (rangeWeights g r m p)[j.val * (p.toNat + 1) + q]!.toBits) *
          φ (value (rangeValues h p)[q]!.toBits) =
      ∑ i : Fin p.toNat, φ |coef m.toNat p.toNat g j i| * φ (vec p.toNat h i) +
        φ (vec m.toNat r j) * φ 1 := by
  rw [Finset.sum_range_succ]
  have hj := j.isLt
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    rw [rangeWeights_get hm hp hj (by omega), rangeValues_get hp (by omega), ite_eq_left hi,
      ite_eq_left hi]
    have hidx : i.val * m.toNat + j.val < p.toNat * m.toNat := by nlinarith
    rw [(absF_value (hfg _ hidx)).2]
    rfl
  · rw [rangeWeights_get hm hp hj (by omega), rangeValues_get hp (by omega),
      ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), one_value.2]
    rfl

/-- The statuses of `formRange`: 0, 1, or 3, with 3 exactly for forms that fail the check and
empty arrays unless 0. -/
theorem formRange_status (c g r h : Array Float) (m p : UInt64) :
    ((formRange c g r h m p).status = 0 ∨ (formRange c g r h m p).status = 1 ∨
        (formRange c g r h m p).status = 3) ∧
      ((formRange c g r h m p).status = 3 ↔ validForms c g r h m p = false) ∧
      ((formRange c g r h m p).status ≠ 0 →
        (formRange c g r h m p).lo = #[] ∧ (formRange c g r h m p).hi = #[]) := by
  unfold formRange
  by_cases hv : validForms c g r h m p = true
  · rw [ite_eq_left hv, hv]
    dsimp only
    split_ifs with hR
    · obtain ⟨-, h01, -, hne⟩ := collect_spec (LeanExe.build m fun j =>
        widen c[j.toNat]! (intervalMatVec (rangeWeights g r m p) (rangeValues h p)
          (rangeValues h p) m (p + 1)).hi[j.toNat]!) m
      refine ⟨?_, ?_, hne⟩ <;> rcases h01 with h | h <;> simp [h]
    · simp
  · rw [ite_eq_right hv]
    simp only [Bool.not_eq_true] at hv
    simp [hv]

theorem widen_facts {x R : Float} (hs : (widen x R).status = 0) :
    Finite (widen x R).lo.toBits ∧ Finite (widen x R).hi.toBits ∧
      value (widen x R).lo.toBits ≤ value x.toBits - value R.toBits ∧
      value x.toBits + value R.toBits ≤ value (widen x R).hi.toBits ∧
      |value (widen x R).lo.toBits - (value x.toBits - value R.toBits)| ≤
        |value x.toBits - value R.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 ∧
      |value (widen x R).hi.toBits - (value x.toBits + value R.toBits)| ≤
        |value x.toBits + value R.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  unfold widen at hs ⊢
  obtain ⟨-, sl, sh, ev⟩ := join_accepted hs
  rw [ev]
  have fl : Finite (outSub false x R).value.toBits := by
    obtain ⟨e, -⟩ := (outSub_outward false x R).2 sl
    rw [e]; exact ((outSub_outward false x R).1.mp sl).2.2
  have fh : Finite (outAdd true x R).value.toBits := by
    obtain ⟨e, -⟩ := (outAdd_outward true x R).2 sh
    rw [e]; exact ((outAdd_outward true x R).1.mp sh).2.2
  exact ⟨fl, fh, (outSub_outward false x R).lower.2 sl, (outAdd_outward true x R).upper.2 sh,
    outSub_near sl, outAdd_near sh⟩

/-- The ends `c - R` and `c + R`, rounded outward, of a radius `R` within the distance of the
interval matrix-vector map from the exact radius `ρ`, lie within `rangeDist` of `c - ρ` and
`c + ρ`. -/
theorem range_end_near {ρ R c v : ℝ} {p : ℕ} {N : UInt64} (hρ : 0 ≤ ρ) (hN : N.toNat = p + 1)
    (hp : p + 1 < 2 ^ 29) (dR : |R - ρ| ≤ N.toNat * (ρ / 2 ^ 49 + 1 / 2 ^ 1071)) :
    (|v - (-R + c)| ≤ |-R + c| / 2 ^ 51 + 1 / 2 ^ 1074 →
      |v - (c - ρ)| ≤ (p + 2) * ((|c| + ρ) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
    (|v - (R + c)| ≤ |R + c| / 2 ^ 51 + 1 / 2 ^ 1074 →
      |v - (c + ρ)| ≤ (p + 2) * ((|c| + ρ) / 2 ^ 49 + 1 / 2 ^ 1071)) := by
  have hk : N.toNat < 2 ^ 29 := by omega
  have hy : |c - c| ≤ |c| / 2 ^ 51 + 1 / 2 ^ 1073 := by rw [sub_self, abs_zero]; positivity
  have hcast : ((N.toNat : ℕ) : ℝ) + 1 = (p : ℝ) + 2 := by rw [hN]; push_cast; ring
  constructor
  · intro hv
    have hx : |-R - -ρ| ≤ N.toNat * (ρ / 2 ^ 49 + 1 / 2 ^ 1071) := by
      rw [show -R - -ρ = -(R - ρ) by ring, abs_neg]; exact dR
    have := step_dist hk hρ (by rw [abs_neg, abs_of_nonneg hρ]) le_rfl hx hy hv
    rw [hcast, show -ρ + c = c - ρ by ring, add_comm ρ |c|] at this
    exact this
  · intro hv
    have := step_dist hk hρ (by rw [abs_of_nonneg hρ]) le_rfl dR hy hv
    rw [hcast, show ρ + c = c + ρ by ring, add_comm ρ |c|] at this
    exact this

/-- **Soundness and distance of `formRange`.**  An accepted result comes from valid forms, has `m`
finite ends in order in each array, contains `F j t` in interval `j` at every point `t` of the box
whenever the forms represent `F`, and has ends within `rangeDist` of `cⱼ - ρⱼ` and `cⱼ + ρⱼ`. -/
theorem formRange_sound {c g r h : Array Float} {m p : UInt64} (hc : c.size < 2 ^ 64)
    (hg : g.size < 2 ^ 64) (hr : r.size < 2 ^ 64) (hh : h.size < 2 ^ 64)
    (hs : (formRange c g r h m p).status = 0) :
    let out := formRange c g r h m p
    ValidForms c g r h m.toNat p.toNat ∧ out.lo.size = m.toNat ∧ out.hi.size = m.toNat ∧
      (∀ j < m.toNat, Finite out.lo[j]!.toBits ∧ Finite out.hi[j]!.toBits) ∧
      (∀ F, RepresentsVec c g r h m.toNat p.toNat F → ∀ t : Fin p.toNat → ℝ,
        (∀ i, |t i| ≤ vec p.toNat h i) →
        ∀ j, vec m.toNat out.lo j ≤ F j t ∧ F j t ≤ vec m.toNat out.hi j) ∧
      ∀ j : Fin m.toNat, vec m.toNat out.lo j ≤ vec m.toNat out.hi j ∧
        |vec m.toNat out.lo j - (vec m.toNat c j - radius g r h m.toNat p.toNat j)| ≤
          rangeDist c g r h m.toNat p.toNat j ∧
        |vec m.toNat out.hi j - (vec m.toNat c j + radius g r h m.toNat p.toNat j)| ≤
          rangeDist c g r h m.toNat p.toNat j := by
  intro out
  have hv : validForms c g r h m p = true := by
    by_contra hv
    have h3 := (formRange_status c g r h m p).2.1.mpr (by simpa using hv)
    rw [hs] at h3
    exact absurd h3 (by decide)
  have hV := (validForms_iff hc hg hr hh).mp hv
  obtain ⟨hmp, hcs, hgs, hrs, hhs, hcr, hfg, hfh⟩ := hV
  have hm : m.toNat < 2 ^ 29 := by omega
  have hp : p.toNat < 2 ^ 29 := by omega
  have hN : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  set v := rangeValues h p with hvdef
  set A := rangeWeights g r m p with hAdef
  set R := intervalMatVec A v v m (p + 1) with hRdef
  set rows := LeanExe.build m fun j => widen c[j.toNat]! R.hi[j.toNat]! with hrows
  have hR : R.status = 0 ∧ out = collect rows m := by
    by_contra hne
    have e : formRange c g r h m p = ⟨1, #[], #[]⟩ := by
      unfold formRange
      rw [ite_eq_left hv]
      dsimp only
      rw [ite_eq_right]
      intro hR'
      apply hne
      refine ⟨beq_iff_eq.mp hR', ?_⟩
      show formRange c g r h m p = _
      unfold formRange
      rw [ite_eq_left hv]
      dsimp only
      rw [ite_eq_left hR']
    rw [e] at hs
    exact absurd hs (by decide)
  obtain ⟨hR, hout⟩ := hR
  have hs' : (collect rows m).status = 0 := by rw [← hout]; exact hs
  rw [hout]
  have hmN : (m * (p + 1)).toNat = m.toNat * (p.toNat + 1) := by
    rw [UInt64.toNat_mul, hN]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hAs : A.size < 2 ^ 64 := by
    rw [hAdef, rangeWeights, LeanExe.Dialect.build_size, hmN]; nlinarith
  have hvs : v.size < 2 ^ 64 := by
    rw [hvdef, rangeValues, LeanExe.Dialect.build_size, hN]; omega
  obtain ⟨-, -, Rhs, Rf, Rbox⟩ := intervalMatVec_sound hAs hvs hvs hR
  have hRb := Rbox _ ⟨le_rfl, le_rfl⟩
  have hNle : (p + 1).toNat ≤ 2 ^ 29 := by rw [hN]; omega
  have hsum : ∀ j, (mat m.toNat (p + 1).toNat A *ᵥ vec (p + 1).toNat v) j =
      radius g r h m.toNat p.toNat j := fun j => by
    rw [mulVec_range, hN, range_sum (fun x => x) hm hp hfg j]
    simp only [mul_one, radius]
  have hmag : ∀ j, magnitude (mat m.toNat (p + 1).toNat A j) (vec (p + 1).toNat v)
      (vec (p + 1).toNat v) = radius g r h m.toNat p.toNat j := fun j => by
    rw [magnitude_range, hN, range_sum (fun x => |x|) hm hp hfg j]
    simp only [abs_abs, abs_one, mul_one, radius]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [vec]
      rw [abs_of_nonneg (hfh i i.isLt).2]
    · simp only [vec]
      rw [abs_of_nonneg (hcr j j.isLt).2.2]
  have hrad0 : ∀ j, 0 ≤ radius g r h m.toNat p.toNat j := fun j => by
    unfold radius
    have := Finset.sum_nonneg fun (i : Fin p.toNat) (_ : i ∈ Finset.univ) =>
      mul_nonneg (abs_nonneg (coef m.toNat p.toNat g j i)) (hfh i i.isLt).2
    have := (hcr j j.isLt).2.2
    simp only [vec] at *
    linarith
  have hradR : ∀ j, radius g r h m.toNat p.toNat j ≤ vec m.toNat R.hi j := fun j => by
    rw [← hsum j]; exact hRb.2 j
  obtain ⟨hacc, -, hshape, -⟩ := collect_spec rows m
  have hrow := hacc.mp hs'
  obtain ⟨s1, s2, hget⟩ := hshape hs'
  have rowj : ∀ j < m.toNat, rows[j]! = widen c[j]! R.hi[j]! := fun j hj => by
    rw [hrows, LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)]
  have wf : ∀ j : Fin m.toNat, (widen c[j.val]! R.hi[j.val]!).status = 0 := fun j => by
    rw [← rowj j j.isLt]; exact hrow j j.isLt
  have lo_eq : ∀ j : Fin m.toNat, vec m.toNat (collect rows m).lo j =
      value (widen c[j.val]! R.hi[j.val]!).lo.toBits := fun j => by
    simp only [vec, (hget j j.isLt).1, rowj j j.isLt]
  have hi_eq : ∀ j : Fin m.toNat, vec m.toNat (collect rows m).hi j =
      value (widen c[j.val]! R.hi[j.val]!).hi.toBits := fun j => by
    simp only [vec, (hget j j.isLt).2, rowj j j.isLt]
  refine ⟨⟨hmp, hcs, hgs, hrs, hhs, hcr, hfg, hfh⟩, s1, s2, fun j hj => ?_,
    fun F hF t ht j => ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · rw [(hget j hj).1, (hget j hj).2, rowj j hj]
    exact ⟨(widen_facts (wf ⟨j, hj⟩)).1, (widen_facts (wf ⟨j, hj⟩)).2.1⟩
  · obtain ⟨-, -, wl, wh, -, -⟩ := widen_facts (wf j)
    obtain ⟨r1, r2⟩ := represents_range (hF j) ht
    have hR' := hradR j
    simp only [vec] at hR'
    rw [lo_eq, hi_eq]
    have r1' : value c[j.val]!.toBits - radius g r h m.toNat p.toNat j ≤ F j t := r1
    have r2' : F j t ≤ value c[j.val]!.toBits + radius g r h m.toNat p.toNat j := r2
    constructor <;> linarith
  · obtain ⟨-, -, wl, wh, -, -⟩ := widen_facts (wf j)
    have hR' := hradR j
    have h0 := hrad0 j
    simp only [vec] at hR'
    rw [lo_eq, hi_eq]
    linarith
  · obtain ⟨-, -, -, -, dl, -⟩ := widen_facts (wf j)
    obtain ⟨-, dR⟩ := intervalMatVec_near hAs hvs hvs hNle hR j
    rw [affUpper_apply, upperEnd_self, Pi.zero_apply, add_zero, hmag j] at dR
    have e1 : ∑ k, mat m.toNat (p + 1).toNat A j k * vec (p + 1).toNat v k =
        radius g r h m.toNat p.toNat j := hsum j
    rw [e1] at dR
    rw [lo_eq]
    exact (range_end_near (hrad0 j) hN (by have := j.isLt; omega) dR).1 (by
      rw [show value c[j.val]!.toBits - value R.hi[j.val]!.toBits =
        -value R.hi[j.val]!.toBits + value c[j.val]!.toBits by ring] at dl
      exact dl)
  · obtain ⟨-, -, -, -, -, dh⟩ := widen_facts (wf j)
    obtain ⟨-, dR⟩ := intervalMatVec_near hAs hvs hvs hNle hR j
    rw [affUpper_apply, upperEnd_self, Pi.zero_apply, add_zero, hmag j] at dR
    have e1 : ∑ k, mat m.toNat (p + 1).toNat A j k * vec (p + 1).toNat v k =
        radius g r h m.toNat p.toNat j := hsum j
    rw [e1] at dR
    rw [hi_eq]
    exact (range_end_near (hrad0 j) hN (by have := j.isLt; omega) dR).2 (by
      rw [show value c[j.val]!.toBits + value R.hi[j.val]!.toBits =
        value R.hi[j.val]!.toBits + value c[j.val]!.toBits by ring] at dh
      exact dh)

/-- **Acceptance of `formRange`.**  Valid forms with `|cⱼ| + ρⱼ ≤ 2^897` for every `j` are
accepted. -/
theorem formRange_accepts {c g r h : Array Float} {m p : UInt64}
    (hV : ValidForms c g r h m.toNat p.toNat)
    (hmag : ∀ j : Fin m.toNat, |vec m.toNat c j| + radius g r h m.toNat p.toNat j ≤ 2 ^ 897) :
    (formRange c g r h m p).status = 0 := by
  have hV' := hV
  obtain ⟨hmp, hcs, hgs, hrs, hhs, hcr, hfg, hfh⟩ := hV'
  have hm : m.toNat < 2 ^ 29 := by omega
  have hp : p.toNat < 2 ^ 29 := by omega
  have hv : validForms c g r h m p = true :=
    (validForms_iff (by omega) (by rw [hgs]; nlinarith) (by omega) (by omega)).mpr hV
  have hN : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  set v := rangeValues h p with hvdef
  set A := rangeWeights g r m p with hAdef
  have hmN : (m * (p + 1)).toNat = m.toNat * (p.toNat + 1) := by
    rw [UInt64.toNat_mul, hN]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hAs : A.size < 2 ^ 64 := by
    rw [hAdef, rangeWeights, LeanExe.Dialect.build_size, hmN]; nlinarith
  have hvs : v.size < 2 ^ 64 := by
    rw [hvdef, rangeValues, LeanExe.Dialect.build_size, hN]; omega
  have hNle : (p + 1).toNat ≤ 2 ^ 29 := by rw [hN]; omega
  have hmag' : ∀ j, magnitude (mat m.toNat (p + 1).toNat A j) (vec (p + 1).toNat v)
      (vec (p + 1).toNat v) = radius g r h m.toNat p.toNat j := fun j => by
    rw [magnitude_range, hN, range_sum (fun x => |x|) hm hp hfg j]
    simp only [abs_abs, abs_one, mul_one, radius]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [vec]
      rw [abs_of_nonneg (hfh i i.isLt).2]
    · simp only [vec]
      rw [abs_of_nonneg (hcr j j.isLt).2.2]
  have hVM : ValidMatVec A v v m.toNat (p + 1).toNat := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, fun k hk => ?_, fun q hq => ?_⟩
    · rw [hAdef, rangeWeights, LeanExe.Dialect.build_size, hmN, hN]
    · rw [hvdef, rangeValues, LeanExe.Dialect.build_size]
    · rw [hvdef, rangeValues, LeanExe.Dialect.build_size]
    · rw [hN] at hk
      have hN0 : 0 < p.toNat + 1 := by omega
      have hj : k / (p.toNat + 1) < m.toNat := (Nat.div_lt_iff_lt_mul hN0).mpr hk
      have hq : k % (p.toNat + 1) < p.toNat + 1 := Nat.mod_lt _ hN0
      have hk' : k = k / (p.toNat + 1) * (p.toNat + 1) + k % (p.toNat + 1) :=
        (Nat.div_add_mod' k _).symm
      rw [hk', hAdef, rangeWeights_get hm hp hj hq]
      split_ifs with h1
      · exact (absF_value (hfg _ (by nlinarith))).1
      · exact (hcr _ hj).2.1
    · rw [hN] at hq
      have hf : Finite v[q]!.toBits := by
        rw [hvdef, rangeValues_get hp hq]
        split_ifs with h1
        · exact (hfh q h1).1
        · exact one_value.1
      exact ⟨hf, hf, le_rfl⟩
  set R := intervalMatVec A v v m (p + 1) with hRdef
  have hR : R.status = 0 :=
    intervalMatVec_accepts hNle hVM fun j => by
      rw [hmag' j]; linarith [hmag j, abs_nonneg (vec m.toNat c j)]
  obtain ⟨-, -, Rhs, Rf, -⟩ := intervalMatVec_sound hAs hvs hvs hR
  unfold formRange
  rw [ite_eq_left hv]
  dsimp only
  rw [ite_eq_left (by rw [beq_iff_eq]; exact hR)]
  refine (collect_spec _ m).1.mpr fun j hj => ?_
  rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)]
  obtain ⟨-, dR⟩ := intervalMatVec_near hAs hvs hvs hNle hR ⟨j, hj⟩
  rw [affUpper_apply, upperEnd_self, Pi.zero_apply, add_zero, hmag' ⟨j, hj⟩] at dR
  have e1 : ∑ k, mat m.toNat (p + 1).toNat A ⟨j, hj⟩ k * vec (p + 1).toNat v k =
      radius g r h m.toNat p.toNat ⟨j, hj⟩ := by
    show (mat m.toNat (p + 1).toNat A *ᵥ vec (p + 1).toNat v) ⟨j, hj⟩ = _
    rw [mulVec_range, hN, range_sum (fun x => x) hm hp hfg ⟨j, hj⟩]
    simp only [mul_one, radius]
  rw [e1] at dR
  have hρ := hmag ⟨j, hj⟩
  have hc0 := abs_nonneg (vec m.toNat c ⟨j, hj⟩)
  have hρ0 : 0 ≤ radius g r h m.toNat p.toNat ⟨j, hj⟩ := by
    unfold radius
    have := Finset.sum_nonneg fun (i : Fin p.toNat) (_ : i ∈ Finset.univ) =>
      mul_nonneg (abs_nonneg (coef m.toNat p.toNat g ⟨j, hj⟩ i)) (hfh i i.isLt).2
    have := (hcr j hj).2.2
    simp only [vec] at *
    linarith
  have hNr : (((p + 1).toNat : ℕ) : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hNle
  have hd : (((p + 1).toNat : ℕ) : ℝ) * (radius g r h m.toNat p.toNat ⟨j, hj⟩ / 2 ^ 49 +
      1 / 2 ^ 1071) ≤ 2 ^ 29 * (2 ^ 897 / 2 ^ 49 + 1) := by
    apply mul_le_mul hNr _ (by positivity) (by norm_num)
    have : radius g r h m.toNat p.toNat ⟨j, hj⟩ / 2 ^ 49 ≤ 2 ^ 897 / 2 ^ 49 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
    linarith
  rw [abs_le] at dR
  have fRh := (Rf j hj).2
  have fc := (hcr j hj).1
  have e2 : (2 : ℝ) ^ 29 * (2 ^ 897 / 2 ^ 49 + 1) ≤ 2 ^ 897 := by norm_num
  have hRh : |value R.hi[j]!.toBits| ≤ 2 * 2 ^ 897 - |value c[j]!.toBits| := by
    have hcv : vec m.toNat c ⟨j, hj⟩ = value c[j]!.toBits := rfl
    have hRv : vec m.toNat R.hi ⟨j, hj⟩ = value R.hi[j]!.toBits := rfl
    rw [hcv] at hρ
    rw [hRv] at dR
    rw [abs_le]
    constructor <;> linarith
  have hsub : |value c[j]!.toBits - value R.hi[j]!.toBits| ≤ 2 ^ 899 := by
    have := abs_sub (value c[j]!.toBits) (value R.hi[j]!.toBits)
    linarith
  have hadd : |value c[j]!.toBits + value R.hi[j]!.toBits| ≤ 2 ^ 899 := by
    have := abs_add_le (value c[j]!.toBits) (value R.hi[j]!.toBits)
    linarith
  unfold widen
  rw [join_status]
  exact ⟨rfl, (outSub_close false fc fRh hsub).1, (outAdd_close true fc fRh hadd).1⟩

end Library.Numerics.Interval.AffineForms
