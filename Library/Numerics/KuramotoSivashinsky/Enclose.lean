module

public import Library.Numerics.KuramotoSivashinsky.Spec
public import Library.Numerics.Burgers.Enclose

@[expose] public section

/-!
The enclosures of the Kuramoto–Sivashinsky checker's series.  The Burgers family's `seriesI`
encloses the series `serD` of the derivatives of order below 4 in `x`; `seriesI4` encloses those of
order `p + 4`, since four derivatives return `cos` and `sin` to themselves
(`cosD_add_four`, `sinD_add_four`).  The residual's intervals then enclose `r`, `r_x`, and `r_t`
(`residualI_encloses`, `residualXI_encloses`, `residualTI_encloses`), and the candidate is
`Smooth4` with period `L` (`smooth4_tpoly`).
-/

namespace Library.Numerics.KuramotoSivashinsky

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Bounds Library.Numerics.Heat LeanExe.Dialect Set
open Library.Numerics.Burgers (cv cosD sinD tfac serD omega tpoly Sizes hasDerivAt_serD_x
  hasDerivAt_serD_t continuous_serD serD_zero termI_encloses seriesI_encloses ofNat_toNat
  ipow_encloses)

set_option exponentiation.threshold 4096

/-! ### Four derivatives in `x` -/

theorem cosD_add_four (p : ℕ) (θ : ℝ) : cosD (p + 4) θ = cosD p θ := by
  unfold cosD
  push_cast
  rw [show θ + ((p : ℝ) + 4) * (Real.pi / 2) = θ + p * (Real.pi / 2) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

theorem sinD_add_four (p : ℕ) (θ : ℝ) : sinD (p + 4) θ = sinD p θ := by
  unfold sinD
  push_cast
  rw [show θ + ((p : ℝ) + 4) * (Real.pi / 2) = θ + p * (Real.pi / 2) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

theorem termI4_encloses (n : UInt64) (c : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) {p q k : UInt64}
    (hp : p.toNat < 4) (hq : q.toNat ≤ 2) (hk : k.toNat < 2 ^ 12) (hn : n.toNat ≤ 2 ^ 12) :
    Encloses (termI4 Float64.Trig.invPi Float64.Trig.halfPi n c W X T p q k)
      (((k.toNat : ℝ) * ω) ^ (p.toNat + 4) * ∑ j ∈ Finset.range n.toNat,
        (cv c (2 * k.toNat * n.toNat + j) * cosD (p.toNat + 4) (k.toNat * ω * x) +
          cv c ((2 * k.toNat + 1) * n.toNat + j) * sinD (p.toNat + 4) (k.toNat * ω * x)) *
          tfac q.toNat j t) := by
  have hkw := encloses_mul (encloses_nat (k := k) (by omega)) hW
  have e := encloses_mul (ipow_encloses hkw 4) (termI_encloses n c hW hX hT hp hq hk hn)
  unfold termI4
  convert e using 1
  simp only [cosD_add_four, sinD_add_four]
  rw [show (4 : UInt64).toNat = 4 from rfl, pow_add]
  ring

theorem seriesI4_encloses (K n : UInt64) (c : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) {p q : UInt64}
    (hp : p.toNat < 4) (hq : q.toNat ≤ 2) (hs : Sizes K n) :
    Encloses (seriesI4 Float64.Trig.invPi Float64.Trig.halfPi K n c W X T p q)
      (serD K.toNat n.toNat ω c (p.toNat + 4) q.toNat x t) := by
  unfold seriesI4 serD
  refine loop_induction (P := fun m s => Encloses s (∑ k ∈ Finset.range m,
    ((k : ℝ) * ω) ^ (p.toNat + 4) * ∑ j ∈ Finset.range n.toNat,
      (cv c (2 * k * n.toNat + j) * cosD (p.toNat + 4) (k * ω * x) +
        cv c ((2 * k + 1) * n.toNat + j) * sinD (p.toNat + 4) (k * ω * x)) * tfac q.toNat j t))
    (by simpa using encloses_zero) ?_
  intro m s hm hs'
  rw [Finset.sum_range_succ]
  have hk : (UInt64.ofNat m).toNat = m := ofNat_toNat hm
  have := termI4_encloses n c hW hX hT (k := UInt64.ofNat m) hp hq
    (by rw [hk]; have := hs.K2; omega) hs.n2
  rw [hk] at this
  exact encloses_add hs' this

/-! ### The candidate's regularity -/

/-- The trigonometric polynomial is `Smooth4` on every interval of times. -/
theorem smooth4_tpoly (K n : ℕ) (L T : ℝ) (c : Array Float) :
    Smooth4 T (tpoly K n L c) (serD K n (omega L) c 0 1) (serD K n (omega L) c 1 0)
      (serD K n (omega L) c 2 0) (serD K n (omega L) c 3 0) (serD K n (omega L) c 4 0) := by
  have e : tpoly K n L c = serD K n (omega L) c 0 0 :=
    funext fun x => funext fun t => (serD_zero K n L c x t).symm
  rw [e]
  exact ⟨(continuous_serD K n _ c 0 0).continuousOn, (continuous_serD K n _ c 0 1).continuousOn,
    (continuous_serD K n _ c 1 0).continuousOn, (continuous_serD K n _ c 2 0).continuousOn,
    (continuous_serD K n _ c 3 0).continuousOn, (continuous_serD K n _ c 4 0).continuousOn,
    fun x t _ => hasDerivAt_serD_t K n _ c 0 0 x t, fun x t _ => hasDerivAt_serD_x K n _ c 0 0 x t,
    fun x t _ => hasDerivAt_serD_x K n _ c 1 0 x t, fun x t _ => hasDerivAt_serD_x K n _ c 2 0 x t,
    fun x t _ => hasDerivAt_serD_x K n _ c 3 0 x t⟩

/-! ### The residual and its derivatives -/

/-- The residual `v_t + v v_x + v_xx + v_xxxx - f` through the series. -/
noncomputable def rser (ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  serD K n ω v 0 1 x t + serD K n ω v 0 0 x t * serD K n ω v 1 0 x t + serD K n ω v 2 0 x t +
    serD K n ω v 4 0 x t - serD K n ω f 0 0 x t

/-- `r_x = v_tx + v_x² + v v_xx + v_xxx + v_xxxxx - f_x`. -/
noncomputable def rxser (ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  serD K n ω v 1 1 x t + serD K n ω v 1 0 x t * serD K n ω v 1 0 x t +
    serD K n ω v 0 0 x t * serD K n ω v 2 0 x t + serD K n ω v 3 0 x t + serD K n ω v 5 0 x t -
    serD K n ω f 1 0 x t

/-- `r_t = v_tt + v_t v_x + v v_tx + v_txx + v_txxxx - f_t`. -/
noncomputable def rtser (ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) : ℝ :=
  serD K n ω v 0 2 x t + serD K n ω v 0 1 x t * serD K n ω v 1 0 x t +
    serD K n ω v 0 0 x t * serD K n ω v 1 1 x t + serD K n ω v 2 1 x t + serD K n ω v 4 1 x t -
    serD K n ω f 0 1 x t

theorem hasDerivAt_rser_x (ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    HasDerivAt (fun y => rser ω K n v f y t) (rxser ω K n v f x t) x := by
  unfold rser rxser
  have h := (((((hasDerivAt_serD_x K n ω v 0 1 x t).add ((hasDerivAt_serD_x K n ω v 0 0 x t).mul
    (hasDerivAt_serD_x K n ω v 1 0 x t))).add (hasDerivAt_serD_x K n ω v 2 0 x t)).add
    (hasDerivAt_serD_x K n ω v 4 0 x t)).sub (hasDerivAt_serD_x K n ω f 0 0 x t))
  exact h.congr_deriv (by ring)

theorem hasDerivAt_rser_t (ω : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    HasDerivAt (fun s => rser ω K n v f x s) (rtser ω K n v f x t) t := by
  unfold rser rtser
  have h := (((((hasDerivAt_serD_t K n ω v 0 1 x t).add ((hasDerivAt_serD_t K n ω v 0 0 x t).mul
    (hasDerivAt_serD_t K n ω v 1 0 x t))).add (hasDerivAt_serD_t K n ω v 2 0 x t)).add
    (hasDerivAt_serD_t K n ω v 4 0 x t)).sub (hasDerivAt_serD_t K n ω f 0 0 x t))
  exact h.congr_deriv (by ring)

/-- The iterated derivatives in `x` of the series. -/
theorem iteratedDeriv_serD (K n : ℕ) (ω : ℝ) (c : Array Float) (q : ℕ) (t : ℝ) (k : ℕ) :
    iteratedDeriv k (fun y => serD K n ω c 0 q y t) = fun y => serD K n ω c k q y t := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    exact (hasDerivAt_serD_x K n ω c k q y t).deriv

/-- The residual of the specification is the series' residual. -/
theorem residual_eq (L : ℝ) (K n : ℕ) (v f : Array Float) (x t : ℝ) :
    residual L K n v f x t = rser (omega L) K n v f x t := by
  have hv : (fun s => tpoly K n L v x s) = fun s => serD K n (omega L) v 0 0 x s :=
    funext fun s => (serD_zero K n L v x s).symm
  have hvx : (fun y => tpoly K n L v y t) = fun y => serD K n (omega L) v 0 0 y t :=
    funext fun y => (serD_zero K n L v y t).symm
  have a1 : deriv (fun s => tpoly K n L v x s) t = serD K n (omega L) v 0 1 x t := by
    rw [hv]; exact (hasDerivAt_serD_t K n _ v 0 0 x t).deriv
  have a2 : deriv (fun y => tpoly K n L v y t) x = serD K n (omega L) v 1 0 x t := by
    rw [hvx]; exact (hasDerivAt_serD_x K n _ v 0 0 x t).deriv
  have a3 : iteratedDeriv 2 (fun y => tpoly K n L v y t) x = serD K n (omega L) v 2 0 x t := by
    rw [hvx, iteratedDeriv_serD]
  have a4 : iteratedDeriv 4 (fun y => tpoly K n L v y t) x = serD K n (omega L) v 4 0 x t := by
    rw [hvx, iteratedDeriv_serD]
  unfold residual rser
  rw [a1, a2, a3, a4, ← serD_zero K n L f x t, ← serD_zero K n L v x t]

theorem residualI_encloses (K n : UInt64) (v f : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n) :
    Encloses (residualI Float64.Trig.invPi Float64.Trig.halfPi K n v f W X T)
      (rser ω K.toNat n.toNat v f x t) := by
  have s := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI_encloses K n c hW hX hT hp hq hs
  have s4 := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI4_encloses K n c hW hX hT hp hq hs
  unfold residualI rser
  exact encloses_sub (encloses_add (encloses_add (encloses_add (s v 0 1 (by decide) (by decide))
    (encloses_mul (s v 0 0 (by decide) (by decide)) (s v 1 0 (by decide) (by decide))))
    (s v 2 0 (by decide) (by decide))) (s4 v 0 0 (by decide) (by decide)))
    (s f 0 0 (by decide) (by decide))

theorem residualXI_encloses (K n : UInt64) (v f : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n) :
    Encloses (residualXI Float64.Trig.invPi Float64.Trig.halfPi K n v f W X T)
      (rxser ω K.toNat n.toNat v f x t) := by
  have s := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI_encloses K n c hW hX hT hp hq hs
  have s4 := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI4_encloses K n c hW hX hT hp hq hs
  unfold residualXI rxser
  exact encloses_sub (encloses_add (encloses_add (encloses_add (encloses_add
    (s v 1 1 (by decide) (by decide))
    (encloses_mul (s v 1 0 (by decide) (by decide)) (s v 1 0 (by decide) (by decide))))
    (encloses_mul (s v 0 0 (by decide) (by decide)) (s v 2 0 (by decide) (by decide))))
    (s v 3 0 (by decide) (by decide))) (s4 v 1 0 (by decide) (by decide)))
    (s f 1 0 (by decide) (by decide))

theorem residualTI_encloses (K n : UInt64) (v f : Array Float) {W X T : Interval} {ω x t : ℝ}
    (hW : Encloses W ω) (hX : Encloses X x) (hT : Encloses T t) (hs : Sizes K n) :
    Encloses (residualTI Float64.Trig.invPi Float64.Trig.halfPi K n v f W X T)
      (rtser ω K.toNat n.toNat v f x t) := by
  have s := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI_encloses K n c hW hX hT hp hq hs
  have s4 := fun (c : Array Float) (p q : UInt64) (hp : p.toNat < 4) (hq : q.toNat ≤ 2) =>
    seriesI4_encloses K n c hW hX hT hp hq hs
  unfold residualTI rtser
  exact encloses_sub (encloses_add (encloses_add (encloses_add (encloses_add
    (s v 0 2 (by decide) (by decide))
    (encloses_mul (s v 0 1 (by decide) (by decide)) (s v 1 0 (by decide) (by decide))))
    (encloses_mul (s v 0 0 (by decide) (by decide)) (s v 1 1 (by decide) (by decide))))
    (s v 2 1 (by decide) (by decide))) (s4 v 0 1 (by decide) (by decide)))
    (s f 0 1 (by decide) (by decide))

end Library.Numerics.KuramotoSivashinsky
