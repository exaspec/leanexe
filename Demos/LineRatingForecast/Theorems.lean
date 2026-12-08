module

public import Demos.LineRatingForecast.Proof
public import Demos.LineRating.Theorems
public import Mathlib.Analysis.Calculus.MeanValue
public import Library.Numerics.Trajectory.Gronwall

@[expose] public section

/-!
The composition of the forecast with the line rating demo.  `comparison` bounds a function whose
right derivative is at most `F` of its value by a solution of `u' = F(u)` that starts above it,
through Mathlib's `image_le_of_deriv_right_lt_deriv_boundary'` against the fences
`u + ε exp((K + 1) t)` with `K` a Lipschitz constant of `F` near the solution.  `forecast_le`
applies it to the forecast's premises.  `forecast_rate_sound` composes the gate's claim with the
demo's `rate_sound`: the gate's bound on the solution from the measured bound gives the start
premise `ModelUntil.temp_start`, and for an accepted rating `rate_sound` then bounds the conductor's
temperature by `T_max` over the window.  `forecast_admits` exhibits a trajectory that meets every
premise of the composition together.
-/

namespace Demos.LineRatingForecast

open Set Filter Topology
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)
open Library.Numerics.Trajectory (Valid Solves)
open Demos.LineRating Demos.LineRating.Spec Demos.LineRating.Words Demos.LineRating.Theorems

/-- A valid input has a positive horizon. -/
theorem horizon_pos {f c : Array Float} {n : UInt64} {h lo hi rad : Float}
    (hv : Valid f c n h lo hi rad) : 0 < horizon c n h := by
  obtain ⟨hn, hc0, hdiv, -, -, -, hhpos, -, -, -, -, -⟩ := hv
  have hnc : n.toNat ≤ c.size := Nat.le_of_dvd hc0 (Nat.dvd_of_mod_eq_zero hdiv)
  have hS : (0 : ℝ) < (c.size / n.toNat : ℕ) := by exact_mod_cast Nat.div_pos hnc hn
  exact mul_pos hS hhpos

/-- **Comparison with a solution.**  A continuous function `v` on `[0, L]` whose right
derivative `r` is at most `F(v)` stays at or below every solution `y` of `y' = F(y)` on `[0, L]`
that starts at or above it. -/
theorem comparison {F : Polynomial ℝ} {v r y : ℝ → ℝ} {L : ℝ}
    (hv : ContinuousOn v (Icc 0 L))
    (hv' : ∀ s ∈ Ico 0 L, HasDerivWithinAt v (r s) (Ici s) s)
    (hr : ∀ s ∈ Ico 0 L, r s ≤ F.eval (v s))
    (hy : Solves F y L) (h0 : v 0 ≤ y 0) :
    ∀ s ∈ Icc 0 L, v s ≤ y s := by
  intro s hs
  have hL : 0 ≤ L := hs.1.trans hs.2
  have hyc : ContinuousOn y (Icc 0 L) := fun t ht => (hy t ht).continuousWithinAt
  obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (F.derivative.continuousOn (s := Icc (-Y - 1) (Y + 1)))
  set K := max C0 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hlip := Library.Numerics.Trajectory.lipschitz_of_deriv (F := F) (a := -Y - 1) (b := Y + 1)
    hK0 fun z hz => by
      have := hC0 z hz
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  set d := v s - y s with hd
  have hdpos : 0 < d := by linarith
  set M := Real.exp ((K + 1) * L) with hMdef
  have hM : 0 < M := Real.exp_pos _
  set ε := min 1 d / (2 * M) with hεdef
  have hε : 0 < ε := div_pos (lt_min one_pos hdpos) (by positivity)
  have hεM : ε * M < min 1 d := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [lt_min one_pos hdpos]
  have hfence : ∀ t ∈ Icc 0 L, ε * Real.exp ((K + 1) * t) ≤ ε * M := fun t ht =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hε.le
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := L)
    (f := fun t => v t - y t) (f' := fun t => r t - F.eval (y t))
    (B := fun t => ε * Real.exp ((K + 1) * t))
    (B' := fun t => (K + 1) * (ε * Real.exp ((K + 1) * t)))
    (hv.sub hyc)
    (fun t ht => (hv' t ht).sub ((hy t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)))
    (by simp only [mul_zero, Real.exp_zero, mul_one]; linarith)
    (by fun_prop)
    (fun t _ => by
      have := (((hasDerivAt_id' t).const_mul (K + 1)).exp.const_mul ε).hasDerivWithinAt
        (s := Ici t)
      convert this using 1
      ring)
    (fun t ht heq => by
      have hB : 0 < ε * Real.exp ((K + 1) * t) := by positivity
      have hBM := hfence t ⟨ht.1, ht.2.le⟩
      have hyt := hY t ⟨ht.1, ht.2.le⟩
      rw [Real.norm_eq_abs] at hyt
      have hymem : y t ∈ Icc (-Y - 1) (Y + 1) :=
        ⟨by linarith [(abs_le.mp hyt).1], by linarith [(abs_le.mp hyt).2]⟩
      have hvt : v t = y t + ε * Real.exp ((K + 1) * t) := by
        have : v t - y t = ε * Real.exp ((K + 1) * t) := heq
        linarith
      have hvmem : v t ∈ Icc (-Y - 1) (Y + 1) := by
        rw [hvt]
        exact ⟨by linarith [hymem.1], by linarith [(abs_le.mp hyt).2, min_le_left 1 d]⟩
      have hF := hlip.dist_le_mul (v t) hvmem (y t) hymem
      rw [Real.dist_eq, Real.dist_eq] at hF
      have hdiff : |v t - y t| = ε * Real.exp ((K + 1) * t) := by
        rw [heq, abs_of_pos hB]
      rw [hdiff] at hF
      have hr' := hr t ht
      have hF' : F.eval (v t) - F.eval (y t) ≤ K * (ε * Real.exp ((K + 1) * t)) :=
        (abs_le.mp hF).2
      show r t - F.eval (y t) < (K + 1) * (ε * Real.exp ((K + 1) * t))
      linarith)
  have hks : v s - y s ≤ ε * Real.exp ((K + 1) * s) := key hs
  have := hfence s hs
  linarith [min_le_right 1 d]

/-- **The forecast stays below the solution from its measured bound.**  Under the forecast's
premises over `[t0, t1]`, the temperature at every time of the forecast is at most the value at
the same local time of every solution of `u' = F(u)` on `[0, t1 - t0]` that starts at `hi`. -/
theorem forecast_le {x : Trajectory} {f : Array Float} {hi : Float} {t0 t1 : ℝ}
    (hx : ForecastUntil x f hi t0 t1) {y : ℝ → ℝ} (hy : Solves (poly f) y (t1 - t0))
    (hy0 : y 0 = value hi.toBits) :
    ∀ s ∈ Icc 0 (t1 - t0), x.temp (t0 + s) ≤ y s := by
  have hrate : ∀ u ∈ Ico t0 t1, x.rate u ≤ (poly f).eval (x.temp u) := fun u hu => by
    have h1 := hx.balance u hu
    have h2 := hx.heating u hu
    rw [← h1] at h2
    exact le_of_mul_le_mul_left h2 hx.capacity
  have hmap : MapsTo (fun s => t0 + s) (Icc 0 (t1 - t0)) (Icc t0 t1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine comparison (r := fun s => x.rate (t0 + s))
    (hx.continuous.comp (continuousOn_const.add continuousOn_id) hmap) (fun s hs => ?_)
    (fun s hs => hrate _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) hy
    (by simpa [hy0] using hx.start)
  have hu : t0 + s ∈ Ico t0 t1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd := hx.deriv _ hu
  have hsh : HasDerivWithinAt (fun s => t0 + s) 1 (Ici s) s :=
    ((hasDerivAt_id s).const_add t0).hasDerivWithinAt
  have := hd.comp s hsh fun v hv => show t0 + s ≤ t0 + v by linarith [mem_Ici.mp hv]
  rw [mul_one] at this
  exact this

/-- **The start premise of the line rating from the forecast.**  Let the forecast gate return
status 0 on the snapshot's temperature bound word `xs[2]`, and let the rating of `xs` be
accepted.  Every trajectory that meets the forecast's premises over the horizon that ends at the
snapshot's time, with the start bound `hi` of the gate's start interval, meets the premises of
`ModelUntil` other than its start from the snapshot's time to `t`, and carries at most the rating
has a temperature at most the gate's bound `B` at the snapshot's time, and stays at or below `T_max`
at every time from the snapshot's time to `t`. -/
theorem forecast_rate_sound {f c : Array Float} {n : UInt64} {h lo hi rad : Float}
    {g : UInt64 × Float} {xs : Array UInt64}
    (hg : GateClaim f c n h lo hi rad xs[2]! g) (hg0 : g.1 = 0)
    (hr : (rate xs).status = .accepted) {x : Trajectory} {t : ℝ}
    (hf : ForecastUntil x f hi ((snapshotOf xs).time - horizon c n h) (snapshotOf xs).time)
    (hm : ModelAfterStart x (lineProfile (lineOf xs)) (snapshotOf xs) t)
    (hI : x.Carries (snapshotOf xs) (rate xs).rating.toNat t) :
    x.temp (snapshotOf xs).time ≤ value g.2.toBits ∧
      ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (lineProfile (lineOf xs)).tMax := by
  obtain ⟨-, h1iff, h03, h0le, -⟩ := hg
  have hV : Valid f c n h lo hi rad ∧ xs[2]!.toNat ≤ 2 ^ 53 := by
    by_contra hn
    have := h1iff.mpr hn
    rw [hg0] at this
    exact absurd this (by decide)
  obtain ⟨-, hexist, hbound⟩ := h03 (Or.inl hg0)
  have hlohi : value lo.toBits ≤ value hi.toBits := hV.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨y, hy0, hy⟩ := hexist _ ⟨hlohi, le_rfl⟩
  have hL := horizon_pos hV.1
  have hy' : Solves (poly f) y
      ((snapshotOf xs).time - ((snapshotOf xs).time - horizon c n h)) := by
    rw [sub_sub_cancel]; exact hy
  have hle := forecast_le hf hy' hy0
    ((snapshotOf xs).time - ((snapshotOf xs).time - horizon c n h))
    ⟨by rw [sub_sub_cancel]; exact hL.le, le_rfl⟩
  rw [sub_sub_cancel, sub_add_cancel] at hle
  have hT : x.temp (snapshotOf xs).time ≤ value g.2.toBits :=
    hle.trans (hbound y hy (by rw [hy0]; exact ⟨hlohi, le_rfl⟩))
  have hstart : x.temp (snapshotOf xs).time ≤ (snapshotOf xs).tempHigh :=
    hT.trans (h0le hg0)
  exact ⟨hT, rate_sound hr (hm hstart) hI⟩

/-- A conductor that follows the solution `w` of the forecast over `[t1 - L, t1]` with no current
or sun and a cooling of `-F(T)`, and then cools at a constant `2 ^ 46` nW/m with a heat capacity
of 1, in the ambient, wind, and direction of the snapshot's bounds. -/
noncomputable def joined (w : ℝ → ℝ) (F : Polynomial ℝ) (L t1 : ℝ) (p : Profile) (q : Snapshot) :
    Trajectory where
  temp u := if u ≤ t1 then w (u - (t1 - L)) else w L - 2 ^ 46 * (u - t1)
  rate u := if u < t1 then F.eval (w (u - (t1 - L))) else -2 ^ 46
  current _ := 0
  ambient _ := q.ambHigh
  wind _ := q.windLow
  direction _ := q.dirStart
  irradiance _ := 0
  solar _ := 0
  resistance _ := p.resMax
  cooling u T := if u < t1 then -F.eval T else 2 ^ 46
  capacity := 1

/-- **The premises of the composition can hold together.**  For a gate result of status 0 on the
snapshot's bound and an accepted rating, and every time `t`, some trajectory meets the forecast's
premises over the horizon that ends at the snapshot's time, meets `ModelUntil` from the snapshot's
time to `t`, and carries at most the rating, so `forecast_rate_sound` is not vacuous. -/
theorem forecast_admits {f c : Array Float} {n : UInt64} {h lo hi rad : Float}
    {g : UInt64 × Float} {xs : Array UInt64}
    (hg : GateClaim f c n h lo hi rad xs[2]! g) (hg0 : g.1 = 0)
    (hr : (rate xs).status = .accepted) (t : ℝ) :
    ∃ x : Trajectory,
      ForecastUntil x f hi ((snapshotOf xs).time - horizon c n h) (snapshotOf xs).time ∧
      x.ModelUntil (lineProfile (lineOf xs)) (snapshotOf xs) t ∧
      x.Carries (snapshotOf xs) (rate xs).rating.toNat t := by
  obtain ⟨-, h1iff, h03, h0le, -⟩ := hg
  have hV : Valid f c n h lo hi rad ∧ xs[2]!.toNat ≤ 2 ^ 53 := by
    by_contra hn
    have := h1iff.mpr hn
    rw [hg0] at this
    exact absurd this (by decide)
  obtain ⟨-, hexist, hbound⟩ := h03 (Or.inl hg0)
  have hlohi : value lo.toBits ≤ value hi.toBits := hV.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨w, hw0, hw⟩ := hexist _ ⟨hlohi, le_rfl⟩
  have hwL : w (horizon c n h) ≤ (snapshotOf xs).tempHigh :=
    (hbound w hw (by rw [hw0]; exact ⟨hlohi, le_rfl⟩)).trans (h0le hg0)
  have hL := horizon_pos hV.1
  obtain ⟨-, hiv, -, -⟩ := rate_iff.mp hr
  have hamb : (snapshotOf xs).ambLow ≤ (snapshotOf xs).ambHigh := hiv.ambOrder
  set L := horizon c n h with hLdef
  set q := snapshotOf xs with hq
  have hbounds : ∀ (tab : Array UInt64), LineValid tab → ∀ k,
      (∀ j < (profileOf tab k).entries, (profileOf tab k).coeff j ≤ 2 ^ 30) ∧
        (profileOf tab k).tMax ≤ 2 ^ 16 := fun tab ht k => ⟨fun j hj => ht.coeff j hj, ht.tMax⟩
  obtain ⟨hcoeffN, htmaxN⟩ : (∀ j < (lineProfile (lineOf xs)).entries,
      (lineProfile (lineOf xs)).coeff j ≤ 2 ^ 30) ∧ (lineProfile (lineOf xs)).tMax ≤ 2 ^ 16 :=
    hbounds line line_valid (lineOf xs)
  set p := lineProfile (lineOf xs) with hp
  set t1 : ℝ := ((q.time : ℕ) : ℝ) with ht1
  set t0 : ℝ := t1 - L with ht0
  set F := poly f with hF
  clear_value p
  have hcoeff : ∀ j < p.entries, (p.coeff j : ℝ) ≤ 2 ^ 30 := fun j hj => by
    exact_mod_cast hcoeffN j hj
  have htmax : (p.tMax : ℝ) ≤ 2 ^ 16 := by exact_mod_cast htmaxN
  have hwc : ContinuousOn w (Icc 0 L) := fun s hs => (hw s hs).continuousWithinAt
  refine ⟨joined w F L t1 p q, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, ?_⟩
  -- The forecast's premises.
  · show (if t0 ≤ t1 then w (t0 - (t1 - L)) else _) ≤ _
    rw [ite_eq_left (by linarith), ← ht0, sub_self, hw0]
  · refine ContinuousOn.congr (f := fun u => w (u - t0)) ?_ fun u hu => ?_
    · exact hwc.comp (continuousOn_id.sub continuousOn_const) fun u hu =>
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · show (if u ≤ t1 then w (u - (t1 - L)) else _) = _
      rw [ite_eq_left hu.2]
  · intro u hu
    have hs : u - t0 ∈ Icc 0 L := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmap : MapsTo (fun u => u - t0) (Icc t0 t1) (Icc 0 L) := fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hsh : HasDerivWithinAt (fun u => u - t0) 1 (Icc t0 t1) u :=
      ((hasDerivAt_id u).sub_const t0).hasDerivWithinAt
    have hc := (hw (u - t0) hs).comp u hsh hmap
    rw [mul_one] at hc
    show HasDerivWithinAt _ (if u < t1 then F.eval (w (u - (t1 - L))) else -2 ^ 46) _ u
    rw [ite_eq_left hu.2]
    exact (hc.congr_of_mem (fun v hv => by
      show (if v ≤ t1 then w (v - (t1 - L)) else _) = _
      rw [ite_eq_left hv.2]; rfl) ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu)
  · intro u hu
    show (1 : ℝ) * (if u < t1 then F.eval (w (u - (t1 - L))) else -2 ^ 46) =
      (0 : ℝ) ^ 2 * p.resMax + 0 - (if u < t1 then -F.eval
        (if u ≤ t1 then w (u - (t1 - L)) else _) else 2 ^ 46)
    rw [ite_eq_left hu.2, ite_eq_left hu.2, ite_eq_left hu.2.le]
    ring
  · intro u hu
    show (0 : ℝ) ^ 2 * p.resMax + 0 - (if u < t1 then -F.eval
        (if u ≤ t1 then w (u - (t1 - L)) else _) else 2 ^ 46) ≤
      1 * F.eval (if u ≤ t1 then w (u - (t1 - L)) else _)
    rw [ite_eq_left hu.2, ite_eq_left hu.2.le]
    ring_nf
    exact le_rfl
  · show (0 : ℝ) < 1
    norm_num
  -- The premises of `ModelUntil`.
  · show (if t1 ≤ t1 then w (t1 - (t1 - L)) else _) ≤ _
    rw [ite_eq_left le_rfl, sub_sub_cancel]
    exact hwL
  · refine ContinuousOn.congr (f := fun u => w L - 2 ^ 46 * (u - t1)) (by fun_prop)
      fun u hu => ?_
    show (if u ≤ t1 then w (u - (t1 - L)) else _) = _
    by_cases hut : u ≤ t1
    · have : u = t1 := le_antisymm hut hu.1
      rw [ite_eq_left hut, this, sub_sub_cancel]
      ring
    · rw [ite_eq_right hut]
  · intro u hu
    have hlin : HasDerivWithinAt (fun v => w L - 2 ^ 46 * (v - t1)) (-2 ^ 46) (Ici u) u := by
      have := ((hasDerivAt_id u).sub_const t1).const_mul (2 ^ 46 : ℝ) |>.const_sub (w L)
      simpa using this.hasDerivWithinAt
    show HasDerivWithinAt _ (if u < t1 then F.eval (w (u - (t1 - L))) else -2 ^ 46) _ u
    rw [ite_eq_right (not_lt.mpr hu.1)]
    refine hlin.congr_of_mem (fun v hv => ?_) (Set.mem_Ici.mpr le_rfl)
    show (if v ≤ t1 then w (v - (t1 - L)) else _) = _
    by_cases hvt : v ≤ t1
    · have : v = t1 := le_antisymm hvt (hu.1.trans hv)
      rw [ite_eq_left hvt, this, sub_sub_cancel]
      ring
    · rw [ite_eq_right hvt]
  · intro u hu
    show (1 : ℝ) * (if u < t1 then F.eval (w (u - (t1 - L))) else -2 ^ 46) =
      (0 : ℝ) ^ 2 * p.resMax + 0 - (if u < t1 then -F.eval _ else 2 ^ 46)
    rw [ite_eq_right (not_lt.mpr hu.1), ite_eq_right (not_lt.mpr hu.1)]
    ring
  · show (0 : ℝ) < 1
    norm_num
  · intro T _
    exact ⟨Nat.cast_nonneg _, le_rfl⟩
  · intro u _
    show (q.ambLow : ℝ) ≤ q.ambHigh ∧ (q.ambHigh : ℝ) ≤ q.ambHigh
    exact ⟨by exact_mod_cast hamb, le_rfl⟩
  · intro u _
    exact le_rfl
  · intro u _
    show InArc q.dirStart q.dirWidth (q.dirStart : ℝ)
    exact ⟨0, by simp, by simp⟩
  · intro u _
    show (0 : ℝ) ≤ q.irrHigh
    exact Nat.cast_nonneg _
  · intro u _
    show (0 : ℝ) ≤ 1000 * p.absorb * 0
    rw [mul_zero]
  · intro j hj u hu _ _ _ _
    show (p.coeff j : ℝ) * (p.tMax - q.ambHigh) ≤ if u < t1 then -F.eval _ else 2 ^ 46
    rw [ite_eq_right (not_lt.mpr hu.1)]
    have h1 := hcoeff j hj
    have h2 := htmax
    have h0 : (0 : ℝ) ≤ p.coeff j := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ q.ambHigh := Nat.cast_nonneg _
    nlinarith
  -- The current.
  · intro u _
    show |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact Nat.cast_nonneg _

end Demos.LineRatingForecast
