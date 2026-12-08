module

public import Library.Numerics.Interval.Crown.ExactLoop

@[expose] public section

/-!
The precision of `crownBound` against the exact backward substitution and concretization.  After
`r` steps on moderate input, each held coefficient lies within `κc r · μᵢ + τP r` of the exact one
and the constant within `κc r · ν + τD r`, where `(ν, μ)` is the magnitude pass, `κc r` grows by
`(7 N + 6) 2^-48` per step, and the floors `τP` and `τD` stay below `2^-170` for 16 maps
(`ExInv`, `exStep`).  The concretization adds `(2 N + 4) 2^-49` (`upper_exact`), and the two
passes of `crownBound` give the clause of `CrownSpec` (`crownBound_exact`).
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Finset

set_option exponentiation.threshold 4096

/-! ### The rates -/

/-- The relative rate after `r` steps. -/
noncomputable def κc (ns : Array UInt64) (r : ℕ) : ℝ := r * (7 * neurons ns + 6) / 2 ^ 48

/-- The coefficients' floor after `r` steps. -/
noncomputable def τP (r : ℕ) : ℝ := 2 ^ (20 * r) / 2 ^ 1040

/-- The constant's floor after `r` steps. -/
noncomputable def τD (r : ℕ) : ℝ := (r + 1) * 2 ^ (20 * r) / 2 ^ 500

theorem neurons_le {W b : Array Float} {ns : Array UInt64} (hN : NetOk W b ns)
    (hdep : depth ns ≤ 16) : (neurons ns : ℝ) ≤ 2 ^ 13 := by
  have hs : ns.size ≤ 17 := by unfold depth at hdep; omega
  have : neurons ns ≤ 17 * 256 := by
    unfold neurons
    calc ∑ k ∈ range ns.size, dim ns k ≤ ∑ _k ∈ range ns.size, 256 :=
          sum_le_sum fun k _ => hN.small k
      _ = ns.size * 256 := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ 17 * 256 := by omega
  have h' : (neurons ns : ℝ) ≤ 17 * 256 := by exact_mod_cast this
  linarith

theorem κc_nonneg (ns : Array UInt64) (r : ℕ) : 0 ≤ κc ns r := by unfold κc; positivity

theorem κc_le {ns : Array UInt64} {r : ℕ} (hNe : (neurons ns : ℝ) ≤ 2 ^ 13) (hr : r ≤ 16) :
    κc ns r ≤ 1 / 2 ^ 20 := by
  unfold κc
  have h1 : (r : ℝ) ≤ 16 := by exact_mod_cast hr
  have h2 : (0 : ℝ) ≤ neurons ns := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

theorem κc_step (ns : Array UInt64) (r : ℕ) :
    κc ns r + (2 * neurons ns + 8) / 2 ^ 49 + (12 * neurons ns + 4) / 2 ^ 49 = κc ns (r + 1) := by
  unfold κc; push_cast; ring

theorem κc_step0 (ns : Array UInt64) :
    κc ns 0 + (12 * neurons ns + 4) / 2 ^ 49 ≤ κc ns 1 := by
  unfold κc
  have : (0 : ℝ) ≤ neurons ns := by positivity
  push_cast
  rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem pow20 (r : ℕ) : (2 : ℝ) ^ (20 * (r + 1)) = 2 ^ 20 * 2 ^ (20 * r) := by
  rw [show 20 * (r + 1) = 20 + 20 * r by ring, pow_add]

theorem τP_nonneg (r : ℕ) : 0 ≤ τP r := by unfold τP; positivity

theorem τD_nonneg (r : ℕ) : 0 ≤ τD r := by unfold τD; positivity

theorem τP_step (r : ℕ) : 2 ^ 13 * (33 * τP r + 1 / 2 ^ 1073) + 1 / 2 ^ 1063 ≤ τP (r + 1) := by
  unfold τP
  rw [pow20]
  have hX : (1 : ℝ) ≤ 2 ^ (20 * r) := one_le_pow₀ (by norm_num)
  have ha : (1 : ℝ) / 2 ^ 1040 ≤ 2 ^ (20 * r) / 2 ^ 1040 :=
    div_le_div_of_nonneg_right hX (by norm_num)
  have e : (2 : ℝ) ^ 20 * 2 ^ (20 * r) / 2 ^ 1040 = 2 ^ 20 * (2 ^ (20 * r) / 2 ^ 1040) := by ring
  rw [e]
  set a : ℝ := 2 ^ (20 * r) / 2 ^ 1040
  have : (2 : ℝ) ^ 13 / 2 ^ 1073 + 1 / 2 ^ 1063 ≤ (2 ^ 20 - 2 ^ 13 * 33) * (1 / 2 ^ 1040) := by
    norm_num
  nlinarith

theorem τP_step0 : 2 ^ 13 * τP 0 + 1 / 2 ^ 1063 ≤ τP 1 := by unfold τP; norm_num

theorem τD_step0 : τD 0 * (1 + 1 / 2 ^ 49) + 2 ^ 514 * τP 0 + 1 / 2 ^ 1040 ≤ τD 1 := by
  unfold τD τP; norm_num

theorem τD_step (r : ℕ) :
    (τD r * (1 + 1 / 2 ^ 49) + 2 ^ 514 * τP r + 1 / 2 ^ 1040) * (1 + 1 / 2 ^ 49) +
      2 ^ 514 * (33 * τP r + 1 / 2 ^ 1073) + 1 / 2 ^ 1040 ≤ τD (r + 1) := by
  unfold τD τP
  rw [pow20]
  have hX : (1 : ℝ) ≤ 2 ^ (20 * r) := one_le_pow₀ (by norm_num)
  set X : ℝ := 2 ^ (20 * r)
  have hr : (0 : ℝ) ≤ r := by positivity
  push_cast
  have e1 : ((r : ℝ) + 1) * X / 2 ^ 500 * (1 + 1 / 2 ^ 49) ≤ 2 * (((r : ℝ) + 1) * X / 2 ^ 500) := by
    have : 0 ≤ ((r : ℝ) + 1) * X / 2 ^ 500 := by positivity
    nlinarith
  have e2 : (2 : ℝ) ^ 514 * (X / 2 ^ 1040) = X / 2 ^ 526 := by
    rw [mul_div_assoc']; rw [div_eq_div_iff (by norm_num) (by norm_num)]; ring
  have e3 : (2 : ℝ) ^ 514 * (33 * (X / 2 ^ 1040) + 1 / 2 ^ 1073) = 33 * X / 2 ^ 526 + 1 / 2 ^ 559 := by
    rw [mul_add]; field_simp
  rw [e2, e3]
  have e4 : ((r : ℝ) + 1 + 1) * (2 ^ 20 * X) / 2 ^ 500 =
      2 ^ 20 * (((r : ℝ) + 1) * X / 2 ^ 500) + 2 ^ 20 * X / 2 ^ 500 := by ring
  rw [e4]
  have hA : 0 ≤ ((r : ℝ) + 1) * X / 2 ^ 500 := by positivity
  have hB : (X / 2 ^ 526 + 1 / 2 ^ 1040) * (1 + 1 / 2 ^ 49) ≤ 2 * X / 2 ^ 526 := by
    rw [div_add_div _ _ (by norm_num) (by norm_num), div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hC : 33 * X / 2 ^ 526 + 1 / 2 ^ 559 + 1 / 2 ^ 1040 ≤ 34 * X / 2 ^ 526 := by
    rw [div_add_div _ _ (by norm_num) (by norm_num), div_add_div _ _ (by positivity) (by norm_num),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hD : 36 * X / 2 ^ 526 ≤ 2 ^ 20 * X / 2 ^ 500 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  nlinarith

theorem τ_final {L : ℕ} (hL : L ≤ 16) :
    τD L * (1 + 1 / 2 ^ 49) + 2 ^ 20 * τP L + 1 / 2 ^ 1050 ≤ 1 / 2 ^ 100 := by
  unfold τD τP
  have hX : (2 : ℝ) ^ (20 * L) ≤ 2 ^ 320 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hX0 : (0 : ℝ) ≤ 2 ^ (20 * L) := by positivity
  have hr : (L : ℝ) ≤ 16 := by exact_mod_cast hL
  set X : ℝ := 2 ^ (20 * L)
  have e1 : ((L : ℝ) + 1) * X / 2 ^ 500 ≤ 17 * 2 ^ 320 / 2 ^ 500 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have e2 : (2 : ℝ) ^ 20 * (X / 2 ^ 1040) ≤ 2 ^ 20 * (2 ^ 320 / 2 ^ 1040) := by
    gcongr
  have e3 : ((L : ℝ) + 1) * X / 2 ^ 500 * (1 + 1 / 2 ^ 49) ≤
      17 * 2 ^ 320 / 2 ^ 500 * (1 + 1 / 2 ^ 49) := by gcongr
  have e4 : (17 * 2 ^ 320 / 2 ^ 500 * (1 + 1 / 2 ^ 49) + 2 ^ 20 * (2 ^ 320 / 2 ^ 1040) +
      1 / 2 ^ 1050 : ℝ) ≤ 1 / 2 ^ 100 := by norm_num
  linarith

/-! ### The invariant -/

/-- The magnitude step through tanh bounds the exact step. -/
theorem abs_tanh_facts (ns : Array UInt64) (Ln : Lines) (hM : ∀ k i, 0 ≤ Ln.M k i) (k : ℕ)
    {s a : ℝ × (ℕ → ℝ)} (h1 : |s.1| ≤ a.1) (h2 : ∀ i, |s.2 i| ≤ a.2 i) :
    |(exactTanh ns Ln k s).1| ≤ (absTanh ns Ln k a).1 ∧
      ∀ i, |(exactTanh ns Ln k s).2 i| ≤ (absTanh ns Ln k a).2 i := by
  refine ⟨?_, fun i => ?_⟩
  · unfold exactTanh absTanh
    dsimp only
    refine (abs_add_le _ _).trans (add_le_add h1 ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => ?_)))
    rw [abs_mul]
    have e1 := mul_le_mul (h2 i) (sel_abs (s.2 i) (Ln.bL k i) (Ln.bU k i)) (abs_nonneg _)
      ((abs_nonneg _).trans (h2 i))
    have e2 : 0 ≤ a.2 i * max |Ln.aL k i| |Ln.aU k i| * Ln.M k i :=
      mul_nonneg (mul_nonneg ((abs_nonneg _).trans (h2 i)) (by positivity)) (hM k i)
    linarith
  · unfold exactTanh absTanh
    dsimp only
    rw [abs_mul]
    exact mul_le_mul (h2 i) (sel_abs _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (h2 i))

theorem progLines_M (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float) (K : UInt64) :
    ∀ k i, 0 ≤ (progLines W b ns lo hi P K).M k i := fun _ _ => le_max_of_le_left (abs_nonneg _)

/-- The held functional after `r` steps against the exact one: each coefficient within
`κc r · μᵢ + τP r` and the constant within `κc r · ν + τD r` of the magnitude pass `(ν, μ)`. -/
def ExInv (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float) (K : UInt64)
    (d : Float) (p : Array Float) (r : ℕ) (S : Back) : Prop :=
  S.status = 0 →
    |value S.d.toBits -
        (exactState W b ns (progLines W b ns lo hi P K) (value d.toBits) (val p) r).1| ≤
      κc ns r * (absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p) r).1 +
        τD r ∧
    ∀ i < dim ns (depth ns - r),
      |val S.p i - (exactState W b ns (progLines W b ns lo hi P K) (value d.toBits) (val p) r).2 i| ≤
        κc ns r *
          (absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p) r).2 i +
          τP r

/-- **One backward step against the exact one.** -/
theorem exStep {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float} {K : UInt64}
    {d : Float} {p : Array Float} (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16)
    (hdep : depth ns ≤ 16)
    (hPs : P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16))
    {L : UInt64} (hL : L.toNat = depth ns) {r : ℕ} (hr : r < depth ns) {S : Back}
    (hA : AccInv ns P r S) (hE : ExInv W b ns lo hi P K d p r S) :
    ExInv W b ns lo hi P K d p (r + 1) (backStep W b ns lo hi P K L (UInt64.ofNat r) S) := by
  intro h0
  have hNe := neurons_le hN hdep
  have hM := progLines_M W b ns lo hi P K
  have AF1 := abs_facts W b ns lo hi (progLines W b ns lo hi P K) hM (value d.toBits) (val p)
    (r + 1)
  have nn1 : 0 ≤ (absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p)
      (r + 1)).1 := (abs_nonneg _).trans AF1.1
  have nn2 : ∀ j, 0 ≤ (absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p)
      (r + 1)).2 j := fun j => (abs_nonneg _).trans (AF1.2 j)
  have AF := abs_facts W b ns lo hi (progLines W b ns lo hi P K) hM (value d.toBits) (val p) r
  unfold backStep at h0 ⊢
  by_cases hs : S.status = 0
  swap
  · rw [ite_eq_right (by simpa using hs)] at h0
    exact absurd h0 hs
  rw [ite_eq_left (by simpa using hs)] at h0 ⊢
  dsimp only at h0 ⊢
  obtain ⟨psz, fd, fpb, -⟩ := hA.2.2 hs
  obtain ⟨ed, ep⟩ := hE hs
  set kk := depth ns - 1 - r with hkk
  have hk : L - 1 - UInt64.ofNat r = UInt64.ofNat kk := by
    apply UInt64.toNat_inj.mp
    have h1 : (1 : UInt64) ≤ L := by rw [UInt64.le_iff_toNat_le, hL]; simp; omega
    have h2 : UInt64.ofNat r ≤ L - 1 := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h1, hL, ofNat_toNat (by omega)]
      simp; omega
    rw [UInt64.toNat_sub_of_le _ _ h2, UInt64.toNat_sub_of_le _ _ h1, hL, ofNat_toNat (by omega),
      ofNat_toNat (by omega)]
    simp; omega
  rw [hk] at h0 ⊢
  have e0 : depth ns - r = kk + 1 := by omega
  have e1 : depth ns - (r + 1) = kk := by omega
  rw [e0] at psz fpb ep
  rw [e1]
  have hr16 : r ≤ 16 := by omega
  have hκ0 := κc_nonneg ns r
  have hκ1 : κc ns r ≤ 1 := (κc_le hNe hr16).trans (by norm_num)
  have es : exactState W b ns (progLines W b ns lo hi P K) (value d.toBits) (val p) (r + 1) =
      exactAffine W b ns kk (if r = 0 then
        exactState W b ns (progLines W b ns lo hi P K) (value d.toBits) (val p) r
        else exactTanh ns (progLines W b ns lo hi P K) kk
          (exactState W b ns (progLines W b ns lo hi P K) (value d.toBits) (val p) r)) := rfl
  have ea : absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p) (r + 1) =
      absAffine W b ns lo hi kk (if r = 0 then
        absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p) r
        else absTanh ns (progLines W b ns lo hi P K) kk
          (absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p) r)) := rfl
  rw [ea] at nn1 nn2
  rw [es, ea]
  have hκN : (0 : ℝ) ≤ neurons ns := by positivity
  by_cases r0 : r = 0
  · rw [ite_eq_left r0] at nn1 nn2
    rw [ite_eq_left r0, ite_eq_left r0]
    rw [ite_eq_left (by simp [r0])] at h0 ⊢
    have key := affine_inv hN hbox (k := kk) (by omega) psz h0 hκ0 hκ1 (τP_nonneg r)
      ed (fun i hi => ep i hi) AF.1 AF.2
    have k1 : κc ns r + (12 * neurons ns + 4) / 2 ^ 49 ≤ κc ns (r + 1) := by
      rw [r0]; exact κc_step0 ns
    have t1 : 2 ^ 13 * τP r + 1 / 2 ^ 1063 ≤ τP (r + 1) := by rw [r0]; exact τP_step0
    have t2 : τD r * (1 + 1 / 2 ^ 49) + 2 ^ 514 * τP r + 1 / 2 ^ 1040 ≤ τD (r + 1) := by
      rw [r0]; exact τD_step0
    refine ⟨key.1.trans ?_, fun j hj => (key.2 j hj).trans ?_⟩
    · exact add_le_add (mul_le_mul_of_nonneg_right k1 nn1) t2
    · exact add_le_add (mul_le_mul_of_nonneg_right k1 (nn2 j)) t1
  · rw [ite_eq_right r0] at nn1 nn2
    rw [ite_eq_right r0, ite_eq_right r0]
    have r0' : UInt64.ofNat r ≠ 0 := fun h => r0 (by
      have := congrArg UInt64.toNat h; rwa [ofNat_toNat (by omega)] at this)
    rw [ite_eq_right (by simpa using r0')] at h0 ⊢
    have hkd : kk + 1 < depth ns := by omega
    by_cases hst0 : relaxStatus (relaxAt W b ns lo hi P K (UInt64.ofNat kk))
        ns[(UInt64.ofNat kk + 1).toNat]! = 0
    swap
    · rw [ite_eq_right (by simpa using hst0)] at h0
      exact absurd h0 hst0
    rw [ite_eq_left (by simpa using hst0)] at h0 ⊢
    by_cases h1 : (backTanh (relaxAt W b ns lo hi P K (UInt64.ofNat kk))
        (preBox W b ns lo hi (UInt64.ofNat kk)) ns[(UInt64.ofNat kk + 1).toNat]! S).status = 0
    swap
    · rw [ite_eq_right (by simpa using h1)] at h0
      exact absurd h0 h1
    rw [ite_eq_left (by simpa using h1)] at h0 ⊢
    have hpf : ∀ i < dim ns (kk + 1), Finite S.p[i]!.toBits ∧ |val S.p i| ≤ 2 ^ 400 :=
      fun i hi => ⟨(fpb i hi).1, (fpb i hi).2.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))⟩
    have T := tanh_inv (K := K) hN hbox hkd hPs psz hpf hst0 h1 hκ0 hκ1 (τP_nonneg r)
      ed ep AF.1 AF.2
    have ATF := abs_tanh_facts ns (progLines W b ns lo hi P K) hM kk AF.1 AF.2
    obtain ⟨psz1, -, -⟩ := backTanh_shape h1
    have hm : (ns[(UInt64.ofNat kk + 1).toNat]!).toNat = dim ns (kk + 1) := by
      rw [ek1_toNat (by omega)]; rfl
    rw [hm] at psz1
    have hκ1' : κc ns r + (2 * neurons ns + 8) / 2 ^ 49 ≤ 1 := by
      have := κc_le hNe hr16
      have : (2 * (neurons ns : ℝ) + 8) / 2 ^ 49 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      linarith
    have key := affine_inv hN hbox (k := kk) (by omega) psz1 h0
      (add_nonneg hκ0 (by positivity)) hκ1'
      (by have := τP_nonneg r; positivity) T.1 T.2 ATF.1 ATF.2
    have k1 := κc_step ns r
    have t1 := τP_step r
    have t2 := τD_step r
    refine ⟨key.1.trans ?_, fun j hj => (key.2 j hj).trans ?_⟩
    · exact add_le_add (mul_le_mul_of_nonneg_right k1.le nn1) t2
    · exact add_le_add (mul_le_mul_of_nonneg_right k1.le (nn2 j)) t1

/-! ### The upper bound -/

theorem sel_eq_max {x l u : ℝ} (h : l ≤ u) : x * (if 0 ≤ x then u else l) = max (x * l) (x * u) := by
  split
  · rename_i hx; exact (max_eq_right (mul_le_mul_of_nonneg_left h hx)).symm
  · rename_i hx
    exact (max_eq_left (mul_le_mul_of_nonpos_left h (le_of_lt (lt_of_not_ge hx)))).symm

theorem abs_max_mul_le (x l u : ℝ) : |max (x * l) (x * u)| ≤ |x| * max |l| |u| := by
  rcases max_choice (x * l) (x * u) with h | h <;> rw [h, abs_mul]
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

/-- **The upper bound against the exact one.**  On moderate input an accepted `upper` lies within
`crownErr` of `exactUpper` with the program's lines. -/
theorem upper_exact {W b : Array Float} {ns : Array UInt64} {lo hi P : Array Float} {K : UInt64}
    {d : Float} {p : Array Float} (hN : NetOk W b ns) (hbox : BoxB ⟨0, lo, hi⟩ (dim ns 0) 16)
    (h2 : 2 ≤ ns.size) (hdep : depth ns ≤ 16)
    (hPs : P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16))
    (hp : p.size = dim ns (depth ns))
    (hpf : ∀ i < dim ns (depth ns), Finite p[i]!.toBits ∧ |val p i| ≤ 16) (fd : Finite d.toBits)
    (hd : |value d.toBits| ≤ 16) (h : (upper W b ns lo hi P K d p).status = 0) :
    |value (upper W b ns lo hi P K d p).value.toBits -
        exactUpper W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p)| ≤
      crownErr W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p) := by
  have hD := hN.dims
  have hNe := neurons_le hN hdep
  have hL : (ns.size.toUInt64 - 1).toNat = depth ns := by
    have hs : ns.size < 2 ^ 64 := by have := hD.1; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_toUInt64 hs]; simp; omega),
      toNat_toUInt64 hs]
    simp [depth]
  have key := LeanExe.Dialect.loop_induction (n := ns.size.toUInt64 - 1)
    (init := (⟨0, d, p⟩ : Back)) (f := backStep W b ns lo hi P K (ns.size.toUInt64 - 1))
    (fun r S => AccInv ns P r S ∧ ExInv W b ns lo hi P K d p r S)
    ⟨⟨Or.inl rfl, fun _ => rfl, fun _ => ⟨by simpa using hp, fd,
      fun i hi => ⟨(hpf i (by simpa using hi)).1, (hpf i (by simpa using hi)).2.trans
        (by norm_num)⟩, by simpa using hd⟩⟩,
      fun _ => ⟨by simp [exactState, absState, κc, τD],
        fun i _ => by simp [exactState, absState, κc, τP]⟩⟩
    (fun r S hr ih => ⟨backStep_accepts hN hbox hdep hPs hL (by rw [hL] at hr; exact hr) ih.1,
      exStep hN hbox hdep hPs hL (by rw [hL] at hr; exact hr) ih.1 ih.2⟩)
  rw [hL] at key
  set S := LeanExe.loop (ns.size.toUInt64 - 1) (⟨0, d, p⟩ : Back)
    (backStep W b ns lo hi P K (ns.size.toUInt64 - 1)) with hS
  have hU : upper W b ns lo hi P K d p = if S.status == 0 then
      (if (intervalDot S.p lo hi).status == 0 && (outAdd true S.d (intervalDot S.p lo hi).hi).status == 0
        then ⟨0, (outAdd true S.d (intervalDot S.p lo hi).hi).value⟩ else ⟨1, 0.0⟩)
      else ⟨S.status, 0.0⟩ := rfl
  have hs0 : S.status = 0 := by
    by_contra hne
    rw [hU, ite_eq_right (by simpa using hne)] at h
    exact hne h
  rw [hU, ite_eq_left (by simpa using hs0)] at h ⊢
  have hc : ((intervalDot S.p lo hi).status == 0 &&
      (outAdd true S.d (intervalDot S.p lo hi).hi).status == 0) = true := by
    by_contra hne
    rw [ite_eq_right hne] at h
    exact absurd h (by decide)
  rw [ite_eq_left hc]
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  show |value (outAdd true S.d (intervalDot S.p lo hi).hi).value.toBits - _| ≤ _
  obtain ⟨psz, -, fpb, -⟩ := key.1.2.2 hs0
  obtain ⟨ed, ep⟩ := key.2 hs0
  rw [Nat.sub_self] at psz fpb ep
  have hM := progLines_M W b ns lo hi P K
  have AF := abs_facts W b ns lo hi (progLines W b ns lo hi P K) hM (value d.toBits) (val p)
    (depth ns)
  set e := exactState W b ns (progLines W b ns lo hi P K) (value d.toBits) (val p) (depth ns)
    with he
  set a := absState W b ns lo hi (progLines W b ns lo hi P K) (value d.toBits) (val p) (depth ns)
    with ha
  have hκ0 := κc_nonneg ns (depth ns)
  have hκ1 : κc ns (depth ns) ≤ 1 := (κc_le hNe hdep).trans (by norm_num)
  have hμ : ∀ j, 0 ≤ a.2 j := fun j => (abs_nonneg _).trans (AF.2 j)
  obtain ⟨hls, hhs, hbx⟩ := hbox
  have n256 : ((dim ns 0 : ℕ) : ℝ) ≤ 256 := by exact_mod_cast hN.small 0
  have nN : ((dim ns 0 : ℕ) : ℝ) ≤ (neurons ns : ℝ) := by
    exact_mod_cast dim_le_neurons (by omega : 0 < ns.size)
  have pvb : ∀ j < dim ns 0, |val S.p j| ≤ 2 * a.2 j + τP (depth ns) := fun j hj => by
    have h1 := abs_sub_abs_le_abs_sub (val S.p j) (e.2 j)
    have h2 := ep j hj
    have h3 := AF.2 j
    have h4 : κc ns (depth ns) * a.2 j ≤ a.2 j := by nlinarith [hμ j]
    linarith
  have mm : ∀ j, 0 ≤ max |val lo j| |val hi j| := fun j => le_max_of_le_left (abs_nonneg _)
  have Cd := (intervalDot_near (w := S.p) (lo := lo) (hi := hi)
    (by rw [psz]; have := hN.small 0; omega) hc.1).2
  have Cend : upperEnd (vec S.p.size S.p) (vec S.p.size lo) (vec S.p.size hi) =
      ∑ j ∈ range (dim ns 0), max (val S.p j * val lo j) (val S.p j * val hi j) := by
    refine (fsum psz (fun j => val S.p j * (if 0 ≤ val S.p j then val hi j else val lo j))).trans
      (sum_congr rfl fun j hj => ?_)
    exact sel_eq_max (hbx j (mem_range.mp hj)).2.2.1
  have Cmag : magnitude (vec S.p.size S.p) (vec S.p.size lo) (vec S.p.size hi) =
      ∑ j ∈ range (dim ns 0), |val S.p j| * max |val lo j| |val hi j| :=
    fsum psz (fun j => |val S.p j| * max |val lo j| |val hi j|)
  rw [Cend, Cmag, psz] at Cd
  obtain ⟨-, -, -, -, dU⟩ := Cells.add_step hc.2
  have h1 : ∑ j ∈ range (dim ns 0), |val S.p j| * max |val lo j| |val hi j| ≤
      2 * ∑ j ∈ range (dim ns 0), a.2 j * max |val lo j| |val hi j| +
        τP (depth ns) * ∑ j ∈ range (dim ns 0), max |val lo j| |val hi j| := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_right (pvb j (mem_range.mp hj)) (mm j)
    linarith
  have h2' : |∑ j ∈ range (dim ns 0), max (val S.p j * val lo j) (val S.p j * val hi j)| ≤
      ∑ j ∈ range (dim ns 0), |val S.p j| * max |val lo j| |val hi j| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => abs_max_mul_le _ _ _)
  have h23 : |∑ j ∈ range (dim ns 0), max (val S.p j * val lo j) (val S.p j * val hi j) -
      ∑ j ∈ range (dim ns 0), max (e.2 j * val lo j) (e.2 j * val hi j)| ≤
      κc ns (depth ns) * ∑ j ∈ range (dim ns 0), a.2 j * max |val lo j| |val hi j| +
        τP (depth ns) * ∑ j ∈ range (dim ns 0), max |val lo j| |val hi j| := by
    refine (sum_sub_abs _ _ _).trans ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have x1 := max_mul_diff (val S.p j) (e.2 j) (val lo j) (val hi j)
    have x2 := mul_le_mul_of_nonneg_right (ep j (mem_range.mp hj)) (mm j)
    nlinarith
  have hMs : ∑ j ∈ range (dim ns 0), max |val lo j| |val hi j| ≤ 2 ^ 12 := by
    calc _ ≤ ∑ _j ∈ range (dim ns 0), (16 : ℝ) := sum_le_sum fun j hj =>
          max_le (hbx j (mem_range.mp hj)).2.2.2.1 (hbx j (mem_range.mp hj)).2.2.2.2
      _ ≤ 2 ^ 12 := by rw [sum_const, card_range, nsmul_eq_mul]; nlinarith
  have hSm : 0 ≤ ∑ j ∈ range (dim ns 0), a.2 j * max |val lo j| |val hi j| :=
    sum_nonneg fun j _ => mul_nonneg (hμ j) (mm j)
  have r := concrete_alg (by positivity) nN n256 hκ1 (τP_nonneg _) (τD_nonneg _) hSm
    (sum_nonneg fun j _ => mm j) hMs ed AF.1 h1 h2' h23 Cd dU
  unfold exactUpper crownErr absTotal
  rw [← he, ← ha]
  refine r.trans ?_
  have hT : 0 ≤ a.1 + ∑ j ∈ range (dim ns 0), a.2 j * max |val lo j| |val hi j| :=
    add_nonneg ((abs_nonneg _).trans AF.1) hSm
  have hk : κc ns (depth ns) + (2 * neurons ns + 4) / 2 ^ 49 ≤
      (depth ns + 1) * (7 * neurons ns + 6) / 2 ^ 48 := by
    unfold κc
    have : (0 : ℝ) ≤ neurons ns := by positivity
    rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ht := τ_final hdep
  have := mul_le_mul_of_nonneg_right hk hT
  rw [div_mul_eq_mul_div] at this
  linarith

/-! ### The two ends of `crownBound` -/

theorem exactAffine_congr {W b : Array Float} {ns : Array UInt64} {k : ℕ} {s s' : ℝ × (ℕ → ℝ)}
    (h1 : s.1 = s'.1) (h2 : ∀ i < dim ns (k + 1), s.2 i = s'.2 i) :
    exactAffine W b ns k s = exactAffine W b ns k s' := by
  unfold exactAffine
  rw [h1, sum_congr rfl fun i hi => by rw [h2 i (mem_range.mp hi)]]
  congr 1
  funext j
  exact sum_congr rfl fun i hi => by rw [h2 i (mem_range.mp hi)]

theorem absAffine_congr {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} {k : ℕ}
    {s s' : ℝ × (ℕ → ℝ)} (h1 : s.1 = s'.1) (h2 : ∀ i < dim ns (k + 1), s.2 i = s'.2 i) :
    absAffine W b ns lo hi k s = absAffine W b ns lo hi k s' := by
  unfold absAffine
  have e : ∀ j, ∑ i ∈ range (dim ns (k + 1)), s.2 i * |wt W ns k i j| =
      ∑ i ∈ range (dim ns (k + 1)), s'.2 i * |wt W ns k i j| := fun j =>
    sum_congr rfl fun i hi => by rw [h2 i (mem_range.mp hi)]
  rw [h1, sum_congr rfl fun i hi => by rw [h2 i (mem_range.mp hi)]]
  simp only [e]

/-- The exact pass reads the coefficients only below the output's size. -/
theorem exactState_congr {W b : Array Float} {ns : Array UInt64} {Ln : Lines} {d : ℝ}
    {p p' : ℕ → ℝ} (hdep : 1 ≤ depth ns) (h : ∀ i < dim ns (depth ns), p i = p' i) :
    ∀ r, exactState W b ns Ln d p (r + 1) = exactState W b ns Ln d p' (r + 1)
  | 0 => by
    show exactAffine W b ns (depth ns - 1 - 0) (if 0 = 0 then (d, p) else _) =
      exactAffine W b ns (depth ns - 1 - 0) (if 0 = 0 then (d, p') else _)
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact exactAffine_congr rfl fun i hi => h i (by
      have e : depth ns - 1 - 0 + 1 = depth ns := by omega
      rw [e] at hi; exact hi)
  | r + 1 => by
    show exactAffine W b ns (depth ns - 1 - (r + 1)) (if r + 1 = 0 then _ else exactTanh ns Ln
        (depth ns - 1 - (r + 1)) (exactState W b ns Ln d p (r + 1))) =
      exactAffine W b ns (depth ns - 1 - (r + 1)) (if r + 1 = 0 then _ else exactTanh ns Ln
        (depth ns - 1 - (r + 1)) (exactState W b ns Ln d p' (r + 1)))
    rw [exactState_congr hdep h r]

/-- The magnitude pass reads the coefficients' magnitudes only below the output's size. -/
theorem absState_congr {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float} {Ln : Lines}
    {d d' : ℝ} {p p' : ℕ → ℝ} (hdep : 1 ≤ depth ns) (hd : |d| = |d'|)
    (h : ∀ i < dim ns (depth ns), |p i| = |p' i|) :
    ∀ r, absState W b ns lo hi Ln d p (r + 1) = absState W b ns lo hi Ln d' p' (r + 1)
  | 0 => by
    show absAffine W b ns lo hi (depth ns - 1 - 0) (if 0 = 0 then (|d|, fun i => |p i|) else _) =
      absAffine W b ns lo hi (depth ns - 1 - 0) (if 0 = 0 then (|d'|, fun i => |p' i|) else _)
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact absAffine_congr hd fun i hi => h i (by
      have e : depth ns - 1 - 0 + 1 = depth ns := by omega
      rw [e] at hi; exact hi)
  | r + 1 => by
    show absAffine W b ns lo hi (depth ns - 1 - (r + 1)) (if r + 1 = 0 then _ else absTanh ns Ln
        (depth ns - 1 - (r + 1)) (absState W b ns lo hi Ln d p (r + 1))) =
      absAffine W b ns lo hi (depth ns - 1 - (r + 1)) (if r + 1 = 0 then _ else absTanh ns Ln
        (depth ns - 1 - (r + 1)) (absState W b ns lo hi Ln d' p' (r + 1)))
    rw [absState_congr hdep hd h r]

/-- The precision of `crownBound` against the exact backward substitution with the program's own
lines `progLines`; `crownBound_exact` restates it with the specification's lines. -/
theorem crownBound_exact_prog {W b : Array Float} {ns : Array UInt64} {lo hi : Array Float}
    {d0 : Float} {p0 P : Array Float} {K : UInt64} (hW : W.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (hn : ns.size < 2 ^ 64) (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64)
    (hp : p0.size < 2 ^ 64) (hPs : P.size < 2 ^ 64) (hV : ValidCrown W b ns lo hi d0 p0 P K)
    (hM : Moderate W b ns lo hi d0 p0) (hPb : ∀ i < P.size, |val P i| ≤ 16)
    (h0 : (crownBound W b ns lo hi d0 p0 P K).status = 0) :
    |value (crownBound W b ns lo hi d0 p0 P K).hi.toBits -
        exactUpper W b ns lo hi (progLines W b ns lo hi P K) (value d0.toBits) (val p0)| ≤
      crownErr W b ns lo hi (progLines W b ns lo hi P K) (value d0.toBits) (val p0) ∧
    |value (crownBound W b ns lo hi d0 p0 P K).lo.toBits -
        exactLower W b ns lo hi (progLines W b ns lo hi P K) (value d0.toBits) (val p0)| ≤
      crownErr W b ns lo hi (progLines W b ns lo hi P K) (value d0.toBits) (val p0) := by
  obtain ⟨hN, hbox⟩ := moderate_facts hV hM
  have hv := (validCrown_iff hW hb hn hl hh hp hPs).mpr hV
  obtain ⟨c1, -, -, -, -, hps, hls, hhs, -, -, hpf, fd, hbx, hPc⟩ := hV
  obtain ⟨-, -, mp, md, -, -, mdep⟩ := hM
  have hdep1 : 1 ≤ depth ns := by unfold depth; omega
  have hP' : P.size = 0 ∨
      (P.size = 4 * bOff ns (depth ns - 1) ∧ ∀ i < P.size, |val P i| ≤ 16) := by
    rcases hPc with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hPb⟩
  obtain ⟨nsz, nf⟩ := negs_facts hp
  obtain ⟨fnd, vnd⟩ := neg_value fd
  have nval : ∀ i < dim ns (depth ns), val (negs p0) i = -val p0 i := fun i hi =>
    (nf i (by omega) (hpf i (by omega))).2
  unfold crownBound at h0 ⊢
  rw [ite_eq_left hv] at h0 ⊢
  dsimp only at h0 ⊢
  set U := upper W b ns lo hi P K d0 p0 with hU
  set V := upper W b ns lo hi P K (-d0) (negs p0) with hVd
  have h00 : (U.status == 0 && V.status == 0) = true := by
    by_contra hne
    rw [ite_eq_right hne] at h0
    split_ifs at h0 <;> simp at h0
  rw [ite_eq_left h00]
  simp only [Bool.and_eq_true, beq_iff_eq] at h00
  have eU := upper_exact (K := K) hN hbox c1 mdep hP' hps
    (fun i hi => ⟨hpf i (by omega), mp i (by omega)⟩) fd md h00.1
  have eV := upper_exact (K := K) (d := -d0) (p := negs p0) hN hbox c1 mdep hP' (by rw [nsz, hps])
    (fun i hi => ⟨(nf i (by omega) (hpf i (by omega))).1,
      by rw [nval i hi, abs_neg]; exact mp i (by omega)⟩) fnd (by rw [vnd, abs_neg]; exact md)
    h00.2
  obtain ⟨-, -, vfin⟩ := upper_sound (W := W) (b := b) (P := P) (K := K) (d := -d0) (p := negs p0)
    hN.dims c1 hls hhs hbx hPs (by rw [nsz, hps])
    (fun i hi => (nf i (by omega) (hpf i (by omega))).1) fnd
  obtain ⟨fv, -, -⟩ := vfin h00.2
  refine ⟨eU, ?_⟩
  show |value (-V.value).toBits - _| ≤ _
  rw [(neg_value fv).2]
  have eUx : exactUpper W b ns lo hi (progLines W b ns lo hi P K) (value (-d0).toBits)
      (val (negs p0)) = exactUpper W b ns lo hi (progLines W b ns lo hi P K) (-value d0.toBits)
        (fun i => -val p0 i) := by
    unfold exactUpper
    rw [vnd]
    obtain ⟨L', hL'⟩ : ∃ L', depth ns = L' + 1 := ⟨depth ns - 1, by omega⟩
    rw [hL', exactState_congr (Ln := progLines W b ns lo hi P K) (d := -value d0.toBits)
      (p := val (negs p0)) (p' := fun i => -val p0 i) hdep1 nval L']
  have eErr : crownErr W b ns lo hi (progLines W b ns lo hi P K) (value (-d0).toBits)
      (val (negs p0)) = crownErr W b ns lo hi (progLines W b ns lo hi P K) (value d0.toBits)
        (val p0) := by
    unfold crownErr absTotal
    obtain ⟨L', hL'⟩ : ∃ L', depth ns = L' + 1 := ⟨depth ns - 1, by omega⟩
    rw [hL', absState_congr (Ln := progLines W b ns lo hi P K) (d := value (-d0).toBits)
      (d' := value d0.toBits) (p := val (negs p0)) (p' := val p0) hdep1
      (by rw [vnd, abs_neg]) (fun i hi => by rw [nval i hi, abs_neg]) L']
  rw [eUx, eErr] at eV
  unfold exactLower
  rw [show -value V.value.toBits -
      -exactUpper W b ns lo hi (progLines W b ns lo hi P K) (-value d0.toBits)
        (fun i => -val p0 i) =
      -(value V.value.toBits - exactUpper W b ns lo hi (progLines W b ns lo hi P K)
        (-value d0.toBits) (fun i => -val p0 i)) by ring, abs_neg]
  exact eV

end Library.Numerics.Interval.Crown
