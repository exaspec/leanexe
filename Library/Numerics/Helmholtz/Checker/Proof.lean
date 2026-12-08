module

public import Library.Numerics.Helmholtz.Checker.Residual
public import Library.Numerics.Poisson.Checker.Proof
public import Library.Numerics.Interval.FunctionsProof
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
The Helmholtz checker against `CheckSpecH`.  `sinGap_sound` proves with the interval library's
`encloses_sinI` that a positive `sinGap` bounds `|sin(κ L / 2)|` from below.  `residualBound_sound`
is the cell part of the Poisson checker's proof for any polynomial whose coefficient intervals the
array encloses: the node intervals and slope bounds of `hornerC` are a certificate `Fits` of the
cell family (`fits_polynomial`), and `regionBound_sound` with `slope_sound` bounds the polynomial on
`[0, L]`.  `jumps_sound` bounds the two jumps by `hornerC_encloses`, `finishH_sound` the gain and
the bound from below, and `helmholtzCheck_sound` applies `polynomial_certificate` of the Helmholtz
family to these bounds to bound the distance from the candidate to the exact solution.
-/

namespace Library.Numerics.Helmholtz.Checker

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells
open LeanExe.Dialect
open Library.Numerics.Polynomial (poly encloses_point)
open Library.Numerics.Poisson.Checker (cf hornerC hornerC_encloses nodeI slopeOn slope_bound
  coeffsOk_iff meshOk_iff val_mono)
open Library.Numerics.Float64
open _root_.Polynomial

/-! ### The input check -/

theorem positive_iffH {L : Float} (fL : Finite L.toBits) :
    (0.0 : Float) < L ↔ 0 < value L.toBits := by
  have := lt_iff_value zero_lit_value.1 fL
  rwa [zero_lit_value.2] at this

/-- The program's input check is `ValidH`. -/
theorem inputOkH_iff {a v x : Array Float} {κ L tol : Float} (ha : a.size < 2 ^ 63)
    (hv : v.size < 2 ^ 63) (hx : x.size < 2 ^ 63) :
    inputOkH a v x κ L tol = true ↔ ValidH a v x κ L tol := by
  unfold inputOkH ValidH
  simp only [Bool.and_eq_true]
  simp only [finite_iff, coeffsOk_iff ha, coeffsOk_iff hv]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨fk, pk⟩, fL⟩, pL⟩, ft⟩, ca⟩, cv⟩, m⟩
    obtain ⟨m1, m2, m3, m4, m5⟩ := (meshOk_iff hx fL).mp m
    exact ⟨fk, (positive_iffH fk).mp pk, fL, (positive_iffH fL).mp pL, ft, ca, cv, m1, m2, m3,
      m4, m5⟩
  · rintro ⟨fk, pk, fL, pL, ft, ca, cv, m1, m2, m3, m4, m5⟩
    exact ⟨⟨⟨⟨⟨⟨⟨fk, (positive_iffH fk).mpr pk⟩, fL⟩, (positive_iffH fL).mpr pL⟩, ft⟩, ca⟩, cv⟩,
      (meshOk_iff hx fL).mpr ⟨m1, m2, m3, m4, m5⟩⟩

/-! ### The resonance test -/

/-- **The resonance test.**  A positive `sinGap` with the library's tables is a finite word at most
`|sin(κ L / 2)|`. -/
theorem sinGap_sound {κ L : Float} (h : (0.0 : Float) < sinGap Trig.invPi Trig.halfPi κ L) :
    Finite (sinGap Trig.invPi Trig.halfPi κ L).toBits ∧
      0 < value (sinGap Trig.invPi Trig.halfPi κ L).toBits ∧
      value (sinGap Trig.invPi Trig.halfPi κ L).toBits ≤
        |Real.sin (value κ.toBits * value L.toBits / 2)| := by
  have hA : Encloses (mul (mul (point κ) (point L)) (point 0.5))
      (value κ.toBits * value L.toBits / 2) := by
    have := encloses_mul (encloses_mul (encloses_point κ) (encloses_point L)) (encloses_point 0.5)
    rw [Library.Numerics.Polynomial.half_value.2] at this
    convert this using 1
    ring
  have hS := encloses_sinI hA
  unfold sinGap at h ⊢
  by_cases hs : ((sinI Trig.invPi Trig.halfPi (mul (mul (point κ) (point L)) (point 0.5))).status
      == 0) = true
  · rw [ite_eq_left hs] at h ⊢
    obtain ⟨-, fl, fh, c1, c2⟩ := hS (beq_iff_eq.mp hs)
    by_cases h1 : (0.0 : Float) <
        (sinI Trig.invPi Trig.halfPi (mul (mul (point κ) (point L)) (point 0.5))).lo
    · rw [ite_eq_left h1] at h ⊢
      have v1 := (positive_iffH fl).mp h1
      exact ⟨fl, v1, by rw [abs_of_pos (v1.trans_le c1)]; exact c1⟩
    · rw [ite_eq_right h1] at h ⊢
      by_cases h2 : (sinI Trig.invPi Trig.halfPi (mul (mul (point κ) (point L))
          (point 0.5))).hi < 0.0
      · rw [ite_eq_left h2] at h ⊢
        have v2 := (lt_iff_value fh zero_lit_value.1).mp h2
        rw [zero_lit_value.2] at v2
        obtain ⟨fn, vn⟩ := neg_value fh
        refine ⟨fn, by rw [vn]; linarith, ?_⟩
        rw [vn, abs_of_neg (c2.trans_lt v2)]
        linarith
      · rw [ite_eq_right h2] at h
        exact absurd h (by decide +kernel)
  · rw [ite_eq_right hs] at h
    exact absurd h (by decide +kernel)

/-! ### The residual's bound -/

/-- **The cells of a polynomial.**  For coefficient intervals `R` enclosing `c` and a mesh of
`[0, L]`, a nonnegative `residualBound R x` is finite and bounds `|Σₖ cₖ tᵏ|` at every `t` of
`[0, L]`. -/
theorem residualBound_sound {R : Array Interval} {c : ℕ → ℝ} {x : Array Float} {L : Float}
    (hRs : R.size < 2 ^ 63) (hR : ∀ i < R.size, Encloses R[i]! (c i)) (hx : x.size < 2 ^ 63)
    (h2 : 2 ≤ x.size) (x0 : val x 0 = 0) (xL : val x (x.size - 1) = value L.toBits)
    (h : (0.0 : Float) ≤ residualBound R x) :
    Finite (residualBound R x).toBits ∧ 0 ≤ value (residualBound R x).toBits ∧
      ∀ t ∈ Icc 0 (value L.toBits),
        |(∑ k ∈ Finset.range R.size, C (c k) * X ^ k).eval t| ≤
          value (residualBound R x).toBits := by
  set p := ∑ k ∈ Finset.range R.size, C (c k) * X ^ k with hp
  have hRs' : R.size < 2 ^ 64 := by omega
  have node : ∀ t : Float, Encloses (nodeI R t) (p.eval (value t.toBits)) := fun t => by
    rw [hp, eval_sum]
    exact (hornerC_encloses R (point t) hRs' (encloses_point t) hR).1
  have slp : ∀ l r : Float, (0.0 : Float) ≤ slopeOn R l r →
      Finite (slopeOn R l r).toBits ∧ 0 ≤ value (slopeOn R l r).toBits ∧
        ∀ t, value l.toBits ≤ t → t ≤ value r.toBits →
          |p.derivative.eval t| ≤ value (slopeOn R l r).toBits := by
    intro l r hlr
    obtain ⟨hf, h0, hy⟩ := slope_bound hlr
    refine ⟨hf, h0, fun t h1 h2 => hy _ ?_⟩
    have hX : Encloses (make l r) t := fun hs => (make_sound hs).2.2.2 t h1 h2
    rw [hp, derivative_eval_sum]
    exact (hornerC_encloses R (make l r) hRs' hX hR).2
  have hs := size_word hx
  have hn : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega), hs]; rfl
  have hnodes : ∀ k < x.size - 1,
      (LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[k]! = nodeI R x[k]! := by
    intro k hk
    rw [build_get (by omega), idx (by omega)]
  have hms : ∀ k < x.size - 1,
      (LeanExe.build (x.size.toUInt64 - 1) fun i =>
        slopeOn R x[i.toNat]! x[(i + 1).toNat]!)[k]! = slopeOn R x[k]! x[k + 1]! := by
    intro k hk
    rw [build_get (by omega), idx1 (by omega), idx (by omega)]
  have hloop : (LeanExe.loop (x.size.toUInt64 - 1) true fun i ok =>
      ok && ((LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[i.toNat]!.status
        == 0 && decide ((0.0 : Float) ≤ (LeanExe.build (x.size.toUInt64 - 1) fun i =>
          slopeOn R x[i.toNat]! x[(i + 1).toNat]!)[i.toNat]!))) = true ↔
      ∀ k < x.size - 1, (nodeI R x[k]!).status = 0 ∧
        (0.0 : Float) ≤ slopeOn R x[k]! x[k + 1]! := by
    rw [loop_and_iff, hn]
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    rw [idx (by omega), hnodes k hk, hms k hk]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  unfold residualBound at h ⊢
  dsimp only at h ⊢
  split at h
  next hl =>
    rw [ite_eq_left hl]
    have cell := hloop.mp hl
    set lo := LeanExe.build (x.size.toUInt64 - 1) fun i =>
      (LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[i.toNat]!.lo
      with hlo_def
    set hi := LeanExe.build (x.size.toUInt64 - 1) fun i =>
      (LeanExe.build (x.size.toUInt64 - 1) fun i => nodeI R x[i.toNat]!)[i.toNat]!.hi
      with hhi_def
    set ms := LeanExe.build (x.size.toUInt64 - 1) fun i =>
      slopeOn R x[i.toNat]! x[(i + 1).toNat]! with hms_def
    have slo : lo.size = x.size - 1 := by rw [hlo_def, build_size, hn]
    have shi : hi.size = x.size - 1 := by rw [hhi_def, build_size, hn]
    have sms : ms.size = x.size - 1 := by rw [hms_def, build_size, hn]
    have hloi : ∀ k < x.size - 1, lo[k]! = (nodeI R x[k]!).lo := by
      intro k hk
      rw [hlo_def, build_get (by omega), idx (by omega), hnodes k hk]
    have hhii : ∀ k < x.size - 1, hi[k]! = (nodeI R x[k]!).hi := by
      intro k hk
      rw [hhi_def, build_get (by omega), idx (by omega), hnodes k hk]
    have hmsi : ∀ k < x.size - 1, ms[k]! = slopeOn R x[k]! x[k + 1]! := hms
    have nd : ∀ k < x.size - 1, Contains (nodeI R x[k]!) (p.eval (val x k)) :=
      fun k hk => node x[k]! (cell k hk).1
    have sl : ∀ k < x.size - 1, Finite ms[k]!.toBits ∧ 0 ≤ val ms k ∧
        ∀ t, val x k ≤ t → t ≤ val x (k + 1) → |p.derivative.eval t| ≤ val ms k := by
      intro k hk
      unfold val
      rw [hmsi k hk]
      exact slp _ _ (cell k hk).2
    have hFits : Fits x lo hi ms p.eval := by
      refine fits_polynomial p (fun i hi' => ?_) (fun i hi' t h1 h2 => ?_)
      · obtain ⟨-, -, -, l1, l2⟩ := nd i (by omega)
        unfold val
        rw [hloi i (by omega), hhii i (by omega)]
        exact ⟨l1, l2⟩
      · exact (sl i (by omega)).2.2 t h1 h2
    obtain ⟨-, -, -, hacc, -⟩ := regionBound_sound (a := x[(0 : UInt64).toNat]!)
      (b := x[(x.size.toUInt64 - 1).toNat]!) (by omega) (by omega) (by omega) (by omega)
      (x := x) (lo := lo) (hi := hi) (m := ms)
    split at h
    next he =>
      rw [ite_eq_left he]
      obtain ⟨-, -, fel, feh, elh, encl, -⟩ := hacc (beq_iff_eq.mp he)
      set e := regionBound x lo hi ms x[(0 : UInt64).toNat]! x[(x.size.toUInt64 - 1).toNat]!
      have hP : Proper ⟨0, e.lo, e.hi⟩ := ⟨rfl, fel, feh, elh⟩
      obtain ⟨feps, veps, beps⟩ := (slope_sound ⟨0, e.lo, e.hi⟩).1 hP
      refine ⟨feps, ?_, fun t ht => ?_⟩
      · rw [veps]
        have : value e.lo.toBits ≤ value e.hi.toBits := elh
        rcases le_total 0 (value e.hi.toBits) with h0 | h0
        · exact le_max_of_le_right h0
        · exact le_max_of_le_left (by linarith)
      · have h0' : value x[(0 : UInt64).toNat]!.toBits ≤ t := by
          rw [UInt64.toNat_zero]
          show val x 0 ≤ t
          rw [x0]
          exact ht.1
        have h1' : t ≤ value x[(x.size.toUInt64 - 1).toNat]!.toBits := by
          rw [hn]
          show t ≤ val x (x.size - 1)
          rw [xL]
          exact ht.2
        obtain ⟨c1, c2⟩ := encl _ hFits t h0' h1'
        exact beps _ ⟨rfl, fel, feh, c1, c2⟩
    next he =>
      exact absurd h (by decide +kernel)
  next hl =>
    exact absurd h (by decide +kernel)

/-! ### The jumps -/

/-- Nonnegative jump words bound `|v(0) - v(L)|` and `|v'(0) - v'(L)|`. -/
theorem jumps_sound {v : Array Float} {L : Float} (hv : v.size < 2 ^ 63) :
    ((0.0 : Float) ≤ (jumps v L).1 → Finite (jumps v L).1.toBits ∧
      |(poly v).eval 0 - (poly v).eval (value L.toBits)| ≤ value (jumps v L).1.toBits) ∧
    ((0.0 : Float) ≤ (jumps v L).2 → Finite (jumps v L).2.toBits ∧
      |(derivative (poly v)).eval 0 - (derivative (poly v)).eval (value L.toBits)| ≤
        value (jumps v L).2.toBits) := by
  obtain ⟨hPs, hP⟩ := points_enclose (v := v) hv
  set P := LeanExe.build v.size.toUInt64 fun k => point v[k.toNat]!
  have hPe : ∀ i < P.size, Encloses P[i]! (cf v i) := fun i hi => hP i (by omega)
  have hPs' : P.size < 2 ^ 64 := by omega
  have e0 := hornerC_encloses P (point 0.0) hPs' (encloses_point 0.0) hPe
  have e1 := hornerC_encloses P (point L) hPs' (encloses_point L) hPe
  rw [zero_lit_value.2, hPs] at e0
  rw [hPs] at e1
  have pv : ∀ t, (poly v).eval t = ∑ k ∈ Finset.range v.size, cf v k * t ^ k := fun t => by
    rw [poly_eq_sum, eval_sum]
  have pd : ∀ t, (derivative (poly v)).eval t =
      ∑ k ∈ Finset.range v.size, (k : ℝ) * cf v k * t ^ (k - 1) := fun t => by
    rw [poly_eq_sum, derivative_eval_sum]
  unfold jumps
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hf, -, hy⟩ := slope_bound h
    refine ⟨hf, hy _ ?_⟩
    rw [pv, pv]
    exact encloses_sub e0.1 e1.1
  · obtain ⟨hf, -, hy⟩ := slope_bound h
    refine ⟨hf, hy _ ?_⟩
    rw [pd, pd]
    exact encloses_sub e0.2 e1.2

/-! ### The final step -/

theorem upper_mul {a b : Float} (h : (outMul true a b).status = 0) :
    Finite (outMul true a b).value.toBits ∧
      value a.toBits * value b.toBits ≤ value (outMul true a b).value.toBits :=
  upper (outMul_accepted h).2.2

theorem upper_add {a b : Float} (h : (outAdd true a b).status = 0) :
    Finite (outAdd true a b).value.toBits ∧
      value a.toBits + value b.toBits ≤ value (outAdd true a b).value.toBits :=
  upper (outAdd_accepted h).2.2

theorem upper_div {a b : Float} (h : (outDiv true a b).status = 0) :
    Finite (outDiv true a b).value.toBits ∧
      value a.toBits / value b.toBits ≤ value (outDiv true a b).value.toBits :=
  upper (outDiv_accepted h).2.2.2

/-- **The final step.**  For `κ > 0` and a positive `sg`, `finishH` returns status 0, 2, or 3; with
status 0 or 2 it reports the words it received, a finite gain at least `1 / (2 sg)`, and a finite
bound at least the gain times `(L ε + δ₁) / κ + δ₀`, with the verdict against the tolerance. -/
theorem finishH_sound {κ L tol eps d0 d1 sg : Float} (pk : 0 < value κ.toBits)
    (psg : 0 < value sg.toBits) (ft : Finite tol.toBits) :
    ((finishH κ L tol eps d0 d1 sg).status = 0 ∨ (finishH κ L tol eps d0 d1 sg).status = 2 ∨
      (finishH κ L tol eps d0 d1 sg).status = 3) ∧
    (((finishH κ L tol eps d0 d1 sg).status = 0 ∨ (finishH κ L tol eps d0 d1 sg).status = 2) →
      (finishH κ L tol eps d0 d1 sg).residual = eps ∧ (finishH κ L tol eps d0 d1 sg).jump0 = d0 ∧
      (finishH κ L tol eps d0 d1 sg).jump1 = d1 ∧
      Finite (finishH κ L tol eps d0 d1 sg).bound.toBits ∧
      Finite (finishH κ L tol eps d0 d1 sg).gain.toBits ∧
      1 / (2 * value sg.toBits) ≤ value (finishH κ L tol eps d0 d1 sg).gain.toBits ∧
      value (finishH κ L tol eps d0 d1 sg).gain.toBits *
          ((value L.toBits * value eps.toBits + value d1.toBits) / value κ.toBits +
            value d0.toBits) ≤ value (finishH κ L tol eps d0 d1 sg).bound.toBits) ∧
    ((finishH κ L tol eps d0 d1 sg).status = 0 →
      value (finishH κ L tol eps d0 d1 sg).bound.toBits ≤ value tol.toBits) ∧
    ((finishH κ L tol eps d0 d1 sg).status = 2 →
      value tol.toBits < value (finishH κ L tol eps d0 d1 sg).bound.toBits) := by
  unfold finishH
  dsimp only
  by_cases hok : ((outDiv true 0.5 sg).status == 0 && (outMul true L eps).status == 0 &&
      (outAdd true (outMul true L eps).value d1).status == 0 &&
      (outDiv true (outAdd true (outMul true L eps).value d1).value κ).status == 0 &&
      (outAdd true (outDiv true (outAdd true (outMul true L eps).value d1).value κ).value
        d0).status == 0 &&
      (outMul true (outDiv true 0.5 sg).value (outAdd true (outDiv true (outAdd true
        (outMul true L eps).value d1).value κ).value d0).value).status == 0) = true
  · rw [ite_eq_left hok]
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨sg1, s1⟩, s2⟩, s3⟩, s4⟩, sb⟩ := hok
    obtain ⟨fg, vg⟩ := upper_div sg1
    obtain ⟨f1, v1⟩ := upper_mul s1
    obtain ⟨f2, v2⟩ := upper_add s2
    obtain ⟨f3, v3⟩ := upper_div s3
    obtain ⟨f4, v4⟩ := upper_add s4
    obtain ⟨fb, vb⟩ := upper_mul sb
    rw [Library.Numerics.Polynomial.half_value.2] at vg
    have hg : 1 / (2 * value sg.toBits) ≤ value (outDiv true 0.5 sg).value.toBits := by
      rw [show (1 : ℝ) / (2 * value sg.toBits) = 1 / 2 / value sg.toBits by field_simp]
      exact vg
    have hg0 : 0 ≤ value (outDiv true 0.5 sg).value.toBits := (by positivity : (0 : ℝ) ≤ 1 /
      (2 * value sg.toBits)).trans hg
    have hA : value L.toBits * value eps.toBits + value d1.toBits ≤
        value (outAdd true (outMul true L eps).value d1).value.toBits := by linarith
    have hB : (value L.toBits * value eps.toBits + value d1.toBits) / value κ.toBits ≤
        value (outDiv true (outAdd true (outMul true L eps).value d1).value κ).value.toBits :=
      (div_le_div_of_nonneg_right hA pk.le).trans v3
    have hC : (value L.toBits * value eps.toBits + value d1.toBits) / value κ.toBits +
        value d0.toBits ≤ value (outAdd true (outDiv true (outAdd true (outMul true L eps).value
          d1).value κ).value d0).value.toBits := by linarith
    have hD := (mul_le_mul_of_nonneg_left hC hg0).trans vb
    split_ifs with ht
    · exact ⟨Or.inl rfl, fun _ => ⟨rfl, rfl, rfl, fb, fg, hg, hD⟩,
        fun _ => (le_iff_value fb ft).mp ht,
        fun h => absurd (show (0 : UInt64) = 2 from h) (by decide)⟩
    · exact ⟨Or.inr (Or.inl rfl), fun _ => ⟨rfl, rfl, rfl, fb, fg, hg, hD⟩,
        fun h => absurd (show (2 : UInt64) = 0 from h) (by decide),
        fun _ => lt_of_not_ge fun h => ht ((le_iff_value fb ft).mpr h)⟩
  · rw [ite_eq_right hok]
    exact ⟨Or.inr (Or.inr rfl), fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-! ### The checker -/

/-- A report of status 3 or 4 meets the relation for valid input. -/
theorem specH_other {a v x : Array Float} {κ L tol : Float} (hV : ValidH a v x κ L tol)
    {s : UInt64} (hs : s = 3 ∨ s = 4) : CheckSpecH a v x κ L tol ⟨s, 0.0, 0.0, 0.0, 0.0, 0.0⟩ := by
  rcases hs with rfl | rfl
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨fun h => absurd h (by decide),
      fun h => absurd hV h⟩, fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨fun h => absurd h (by decide),
      fun h => absurd hV h⟩, fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- **The checker against its relation.**  For coefficient arrays of fewer than `2^52` elements and
a mesh of fewer than `2^63`, the report of `helmholtzCheck` meets `CheckSpecH`. -/
theorem helmholtzCheck_sound {a v x : Array Float} {κ L tol : Float} (ha : a.size < 2 ^ 52)
    (hv : v.size < 2 ^ 52) (hx : x.size < 2 ^ 63) :
    CheckSpecH a v x κ L tol (helmholtzCheck a v x κ L tol) := by
  unfold helmholtzCheck
  have hvi := inputOkH_iff (a := a) (v := v) (x := x) (κ := κ) (L := L) (tol := tol)
    (by omega) (by omega) hx
  by_cases hin : inputOkH a v x κ L tol = true
  · have hV := hvi.mp hin
    obtain ⟨fk, pk, fL, pL, ft, fa, fv, h2, fx, mono, x0, xL⟩ := id hV
    unfold helmholtzCheckWith
    rw [ite_eq_left hin]
    dsimp only
    by_cases hsg : (0.0 : Float) < sinGap Trig.invPi Trig.halfPi κ L
    · rw [ite_eq_left hsg]
      obtain ⟨-, psg, lsg⟩ := sinGap_sound hsg
      have hsin : Real.sin (value κ.toBits * value L.toBits / 2) ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at lsg; linarith
      obtain ⟨hRs, hR⟩ := coeffs_encloseH ha hv κ
      set R := LeanExe.build (helmSize a v) fun k => helmCoeff a v (mul (point κ) (point κ)) k
      by_cases hok : (decide ((0.0 : Float) ≤ residualBound R x) &&
          decide ((0.0 : Float) ≤ (jumps v L).1) && decide ((0.0 : Float) ≤ (jumps v L).2)) = true
      · rw [ite_eq_left hok]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨he, hj0⟩, hj1⟩ := hok
        obtain ⟨fe, he0, hres⟩ := residualBound_sound (c := hcoef a v (value κ.toBits))
          (by omega) (fun i hi => hR i (by omega)) hx h2 x0 xL he
        rw [hRs, ← resH_eq_sum a v (value κ.toBits) (le_max_left _ _) (le_max_right _ _)] at hres
        obtain ⟨fd0, hd0⟩ := (jumps_sound (v := v) (L := L) (by omega)).1 hj0
        obtain ⟨fd1, hd1⟩ := (jumps_sound (v := v) (L := L) (by omega)).2 hj1
        have hres' : ∀ t ∈ Icc 0 (value L.toBits),
            |-(derivative (derivative (poly v))).eval t - value κ.toBits ^ 2 * (poly v).eval t -
              (poly a).eval t| ≤ value (residualBound R x).toBits := fun t ht => by
          have := hres t ht
          unfold resH at this
          simpa only [eval_sub, eval_neg, eval_mul, eval_C] using this
        have d00 : 0 ≤ value (jumps v L).1.toBits := (abs_nonneg _).trans hd0
        have d10 : 0 ≤ value (jumps v L).2.toBits := (abs_nonneg _).trans hd1
        obtain ⟨hst, hcl, h0c, h2c⟩ := finishH_sound (κ := κ) (L := L) (tol := tol)
          (eps := residualBound R x) (d0 := (jumps v L).1) (d1 := (jumps v L).2)
          (sg := sinGap Trig.invPi Trig.halfPi κ L) pk psg ft
        refine ⟨by rcases hst with h | h | h <;> simp [h], ⟨fun h => ?_, fun h => absurd hV h⟩,
          fun h02 => ?_, h0c, h2c⟩
        · rcases hst with h' | h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
        obtain ⟨er, ej0, ej1, fb, fg, hg, hb⟩ := hcl h02
        rw [er, ej0, ej1]
        set s := Real.sin (value κ.toBits * value L.toBits / 2)
        have hsp : 0 < |s| := abs_pos.mpr hsin
        have hgs : 1 / (2 * |s|) ≤ value (finishH κ L tol (residualBound R x) (jumps v L).1
            (jumps v L).2 (sinGap Trig.invPi Trig.halfPi κ L)).gain.toBits :=
          (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hg
        have hX0 : 0 ≤ (value L.toBits * value (residualBound R x).toBits +
            value (jumps v L).2.toBits) / value κ.toBits + value (jumps v L).1.toBits := by
          positivity
        have hbound : (value L.toBits * value (residualBound R x).toBits +
            value (jumps v L).2.toBits) / (2 * value κ.toBits * |s|) +
            value (jumps v L).1.toBits / (2 * |s|) ≤ value (finishH κ L tol (residualBound R x)
              (jumps v L).1 (jumps v L).2 (sinGap Trig.invPi Trig.halfPi κ L)).bound.toBits := by
          have e : (value L.toBits * value (residualBound R x).toBits +
              value (jumps v L).2.toBits) / (2 * value κ.toBits * |s|) +
              value (jumps v L).1.toBits / (2 * |s|) = 1 / (2 * |s|) *
              ((value L.toBits * value (residualBound R x).toBits + value (jumps v L).2.toBits) /
                value κ.toBits + value (jumps v L).1.toBits) := by
            field_simp
          rw [e]
          exact (mul_le_mul_of_nonneg_right hgs hX0).trans hb
        obtain ⟨u, hu, huniq, hbd⟩ := Library.Numerics.Helmholtz.polynomial_certificate pk pL.le he0
          hsin (poly a) (poly v) (fun t ht => hres' t (Ioo_subset_Icc_self ht)) hd0 hd1
        exact ⟨hsin, fb, fe, fd0, fd1, fg, hres', hd0, hd1, hgs, hb, u, hu, huniq,
          fun t ht => (hbd t ht).trans hbound⟩
      · rw [ite_eq_right hok]
        exact specH_other hV (Or.inl rfl)
    · rw [ite_eq_right hsg]
      exact specH_other hV (Or.inr rfl)
  · unfold helmholtzCheckWith
    rw [ite_eq_right hin]
    have hnv : ¬ValidH a v x κ L tol := fun h => hin (hvi.mpr h)
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ => hnv, fun _ => rfl⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end Library.Numerics.Helmholtz.Checker
