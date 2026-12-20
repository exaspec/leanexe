module

public import Library.Numerics.Fourier.Functional.Fit

@[expose] public section

/-!
Acceptance and the distance of the result's ends from the ideal interval.  On the range
`scale ≤ 2^880` each interval of the program is accepted, contains its exact value, and is at most
`E/2^50 + T/2^1072` wide, with the budgets `E` and `T` that each step states: `E` collects the
roundings relative to the exact values of the step and its operands, and `T` the floor `2^-1074` of
the outward steps, multiplied by the factors that come after it.  The sums `p + q₀` and `w + r`
carry the relative budgets `|p + q₀|` and `|w + r|`, so an exact cancellation in either removes the
offset `(zlo + zhi)/2` from the center's relative budget and leaves it in the floor alone.  The
result is at most `2 radius + slack` wide (`core_width`), which with `core_containsIdeal` places each
end within `slack` of the ideal interval (`layerFunctional_close`).
-/

namespace Library.Numerics.Fourier.Functional

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval

set_option exponentiation.threshold 4096

/-- `|p + q₀|`. -/
noncomputable def Input.sig (x : Input) : ℝ := |val x.p + val x.q0|

/-- `|w + r|`. -/
noncomputable def Input.mu (x : Input) : ℝ := |val x.w + val x.r|

/-- The half-width `(zhi - zlo)/2`. -/
noncomputable def Input.rho (x : Input) : ℝ := (val x.zhi - val x.zlo) / 2

/-- The midpoint `zlo + (zhi - zlo)/2`. -/
noncomputable def Input.mid (x : Input) : ℝ := val x.zlo + x.rho

/-- `1 + |zlo| + |zhi|`. -/
noncomputable def Input.zmag (x : Input) : ℝ := 1 + |val x.zlo| + |val x.zhi|

/-- The relative budget of the center. -/
noncomputable def Input.ecen (x : Input) : ℝ :=
  |val x.d| + x.sig * (6 * |val x.b| + x.mu * (11 * |x.mid| + 8 * x.rho))

/-- The floor budget of the center. -/
noncomputable def Input.tcen (x : Input) : ℝ :=
  x.sig * (8 * x.mu + 5 * |x.mid| + 4 * x.rho + 6) + 3 * |val x.b| + 3 * (x.mu * |x.mid|) +
    2 * (x.mu * x.rho) + 2 * x.mu + 2 * |x.mid| + 2 * x.rho + 4

/-- The bounds that the range `scale ≤ 2^880` gives. -/
structure Scale (x : Input) : Prop where
  z1 : 1 ≤ x.zmag
  n1 : 1 ≤ x.mass
  zn : x.zmag * x.mass ^ 2 ≤ 2 ^ 880
  zl : |val x.zlo| ≤ x.zmag
  zh : |val x.zhi| ≤ x.zmag
  rho0 : 0 ≤ x.rho
  rho : x.rho ≤ x.zmag
  mid : |x.mid| ≤ x.zmag
  midh : |x.mid| ≤ (|val x.zlo| + |val x.zhi|) / 2
  rhoh : x.rho ≤ (|val x.zlo| + |val x.zhi|) / 2
  b : |val x.b| ≤ x.mass
  w : |val x.w| ≤ x.mass
  r : |val x.r| ≤ x.mass
  a : |val x.a| ≤ x.mass
  c : |val x.c| ≤ x.mass
  d : |val x.d| ≤ x.mass
  p : |val x.p| ≤ x.mass
  q0 : |val x.q0| ≤ x.mass
  q1 : |val x.q1| ≤ x.mass
  q2 : |val x.q2| ≤ x.mass
  sig : x.sig ≤ x.mass
  mu : x.mu ≤ x.mass

theorem scale_of {x : Input} (hle : val x.zlo ≤ val x.zhi) (hs : x.scale ≤ 2 ^ 880) : Scale x := by
  have ab := abs_nonneg (val x.b); have aw := abs_nonneg (val x.w)
  have ar := abs_nonneg (val x.r); have aa := abs_nonneg (val x.a)
  have ac := abs_nonneg (val x.c); have ad := abs_nonneg (val x.d)
  have ap := abs_nonneg (val x.p); have aq0 := abs_nonneg (val x.q0)
  have aq1 := abs_nonneg (val x.q1); have aq2 := abs_nonneg (val x.q2)
  have al := abs_nonneg (val x.zlo); have ah := abs_nonneg (val x.zhi)
  have hσ := abs_add_le (val x.p) (val x.q0)
  have hμ := abs_add_le (val x.w) (val x.r)
  have l1 := le_abs_self (val x.zlo); have l2 := neg_abs_le (val x.zlo)
  have h1 := le_abs_self (val x.zhi); have h2 := neg_abs_le (val x.zhi)
  have hmid : |x.mid| ≤ (|val x.zlo| + |val x.zhi|) / 2 := by
    unfold Input.mid Input.rho
    rw [abs_le]; constructor <;> linarith
  unfold Input.scale at hs
  refine ⟨by unfold Input.zmag; linarith, by unfold Input.mass; linarith, hs,
    by unfold Input.zmag; linarith, by unfold Input.zmag; linarith,
    by unfold Input.rho; linarith, by unfold Input.rho Input.zmag; linarith,
    by unfold Input.zmag; linarith, hmid, by unfold Input.rho; linarith,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold Input.mass <;> (try unfold Input.sig) <;> (try unfold Input.mu) <;> linarith

theorem Scale.bounds {x : Input} (h : Scale x) :
    x.mass ≤ 2 ^ 880 ∧ x.zmag ≤ 2 ^ 880 ∧ x.zmag * x.mass ≤ 2 ^ 880 ∧ x.mass ^ 2 ≤ 2 ^ 880 := by
  have z1 := h.z1; have n1 := h.n1; have zn := h.zn
  have n2 : x.mass ≤ x.mass ^ 2 := by nlinarith
  have hz : x.zmag ≤ x.zmag * x.mass ^ 2 := by nlinarith
  have hm : x.mass ^ 2 ≤ x.zmag * x.mass ^ 2 := by nlinarith
  have hzm : x.zmag * x.mass ≤ x.zmag * x.mass ^ 2 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem fit_pt {f : Float} (hf : Finite f.toBits) : Fit (point f) (val f) (0 / 2 ^ 50 + 0 / 2 ^ 1072) :=
  (fit_point hf).mono (by norm_num)

theorem fit_half : Fit (point 0.5) (1 / 2) (0 / 2 ^ 50 + 0 / 2 ^ 1072) :=
  (fit_pt Library.Numerics.Polynomial.half_value.1).congr Library.Numerics.Polynomial.half_value.2

theorem finite_of_valid {x : Input} (hV : x.Valid) :
    Finite x.zlo.toBits ∧ Finite x.zhi.toBits ∧ Finite x.b.toBits ∧ Finite x.w.toBits ∧
      Finite x.r.toBits ∧ Finite x.a.toBits ∧ Finite x.c.toBits ∧ Finite x.d.toBits ∧
      Finite x.p.toBits ∧ Finite x.q0.toBits ∧ Finite x.q1.toBits ∧ Finite x.q2.toBits := by
  have h := hV.1
  simp only [Input.words, List.forall_mem_cons] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ### The half-width and the center -/

theorem halfWidth_fit {x : Input} (hV : x.Valid) (hS : Scale x) :
    Fit (halfWidth x) x.rho ((3 * x.rho) / 2 ^ 50 + 2 / 2 ^ 1072) := by
  obtain ⟨fzl, fzh, -⟩ := finite_of_valid hV
  obtain ⟨-, hZ, -, -⟩ := hS.bounds
  have r0 := hS.rho0
  have hd : |val x.zhi - val x.zlo| = 2 * x.rho := by
    rw [abs_of_nonneg (by unfold Input.rho at r0; linarith)]; unfold Input.rho; ring
  have nDz := (fitc_sub (fit_pt fzh) (fit_pt fzl) (le_refl _) (le_refl _) le_rfl le_rfl le_rfl
    le_rfl (by have := hS.zl; have := hS.zh; simp; linarith)).mono
    (e' := (2 * x.rho) / 2 ^ 50 + 1 / 2 ^ 1072) (by rw [hd]; norm_num)
  have nH := fitc_mul nDz fit_half (le_of_eq hd) (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)
    (by positivity) le_rfl (by norm_num) le_rfl (by have := hS.rho; nlinarith)
  refine (nH.congr (by unfold Input.rho; ring)).mono ?_
  have : 0 ≤ x.rho := r0
  ring_nf; nlinarith

/-- A step's budget from bounds of its relative and floor parts. -/
theorem budget_le {E T E' T' : ℝ} (hE : E ≤ E') (hT : T ≤ T') :
    E / 2 ^ 50 + T / 2 ^ 1072 ≤ E' / 2 ^ 50 + T' / 2 ^ 1072 :=
  add_le_add (div_le_div_of_nonneg_right hE (by positivity))
    (div_le_div_of_nonneg_right hT (by positivity))

set_option maxHeartbeats 1000000 in
theorem center_fit {x : Input} (hV : x.Valid) (hS : Scale x) :
    Fit (centerWith x (halfWidth x)) x.center (x.ecen / 2 ^ 50 + x.tcen / 2 ^ 1072) := by
  obtain ⟨fzl, fzh, fb, fw, fr, fa, fc, fd, fp, fq0, fq1, fq2⟩ := finite_of_valid hV
  obtain ⟨hN, hZ, hZN, hNN⟩ := hS.bounds
  have r0 := hS.rho0; have rZ := hS.rho; have mZ := hS.mid
  have σ0 : 0 ≤ x.sig := abs_nonneg _
  have μ0 : 0 ≤ x.mu := abs_nonneg _
  have m0 := abs_nonneg x.mid
  have b0 := abs_nonneg (val x.b)
  have d0 := abs_nonneg (val x.d)
  have σN := hS.sig; have μN := hS.mu; have bN := hS.b; have dN := hS.d
  have n1 := hS.n1; have z1 := hS.z1
  have μm0 := mul_nonneg μ0 m0
  have μr0 := mul_nonneg μ0 r0
  have σb0 := mul_nonneg σ0 b0
  have σμ0 := mul_nonneg σ0 μ0
  have σm0 := mul_nonneg σ0 m0
  have σr0 := mul_nonneg σ0 r0
  have σμm0 := mul_nonneg σμ0 m0
  have σμr0 := mul_nonneg σμ0 r0
  have μm : x.mu * |x.mid| ≤ x.mass * x.zmag := mul2_le μ0 m0 μN mZ
  have μρ : x.mu * x.rho ≤ x.mass * x.zmag := mul2_le μ0 r0 μN rZ
  have σb : x.sig * |val x.b| ≤ x.mass * x.mass := mul2_le σ0 b0 σN bN
  have σμm : x.sig * x.mu * |x.mid| ≤ x.mass * x.mass * x.zmag := mul3_le σ0 μ0 m0 σN μN mZ
  have σμρ : x.sig * x.mu * x.rho ≤ x.mass * x.mass * x.zmag := mul3_le σ0 μ0 r0 σN μN rZ
  have σμ : x.sig * x.mu ≤ x.mass * x.mass := mul2_le σ0 μ0 σN μN
  have σm : x.sig * |x.mid| ≤ x.mass * x.zmag := mul2_le σ0 m0 σN mZ
  have σρ : x.sig * x.rho ≤ x.mass * x.zmag := mul2_le σ0 r0 σN rZ
  have NNZ : x.mass * x.mass * x.zmag ≤ 2 ^ 880 := by
    calc x.mass * x.mass * x.zmag = x.zmag * x.mass ^ 2 := by ring
      _ ≤ 2 ^ 880 := hS.zn
  have NZ : x.mass * x.zmag ≤ 2 ^ 880 := by rw [mul_comm]; exact hZN
  have NN : x.mass * x.mass ≤ 2 ^ 880 := by rw [← pow_two]; exact hNN
  have hmid : val x.zlo + x.rho = x.mid := rfl
  have nS := (fitc_add (fit_pt fp) (fit_pt fq0) (le_refl _) (le_refl _) le_rfl le_rfl le_rfl
    le_rfl (by have := hS.p; have := hS.q0; linarith)).mono
    (e' := x.sig / 2 ^ 50 + 1 / 2 ^ 1072) (by unfold Input.sig; norm_num)
  have nM := (fitc_add (fit_pt fw) (fit_pt fr) (le_refl _) (le_refl _) le_rfl le_rfl le_rfl
    le_rfl (by have := hS.w; have := hS.r; linarith)).mono
    (e' := x.mu / 2 ^ 50 + 1 / 2 ^ 1072) (by unfold Input.mu; norm_num)
  have nH := halfWidth_fit hV hS
  have nC0 := ((fitc_add (fit_pt fzl) nH (le_refl _) (le_of_eq (abs_of_nonneg r0)) le_rfl
    (by positivity) le_rfl (by norm_num) (by have := hS.zl; linarith)).congr hmid).mono
    (e' := (|x.mid| + 4 * x.rho) / 2 ^ 50 + 4 / 2 ^ 1072) (by
      rw [hmid]; exact budget_le (by linarith) (by linarith))
  have nMC := (fitc_mul nM nC0 (le_refl x.mu) (le_refl |x.mid|) μ0 (by positivity)
    (by norm_num) (by norm_num) (by
      calc (x.mu + x.mu + 1) * (|x.mid| + (|x.mid| + 4 * x.rho) + 4)
          ≤ (3 * x.mass) * (10 * x.zmag) :=
            mul2_le (by positivity) (by positivity) (by linarith) (by linarith)
        _ ≤ 2 ^ 897 := by linarith)).mono
    (e' := (x.mu * (4 * |x.mid| + 5 * x.rho)) / 2 ^ 50 +
      (5 * x.mu + 2 * |x.mid| + x.rho + 2) / 2 ^ 1072)
    (budget_le (by linarith) (by linarith))
  have aMC : |(val x.w + val x.r) * x.mid| ≤ x.mu * |x.mid| := by rw [abs_mul]; rfl
  have nBX := (fitc_add (fit_pt fb) nMC (le_refl _) aMC le_rfl (by positivity) le_rfl
    (by positivity) (by linarith)).mono
    (e' := (|val x.b| + x.mu * (6 * |x.mid| + 6 * x.rho)) / 2 ^ 50 +
      (6 * x.mu + 3 * |x.mid| + 2 * x.rho + 4) / 2 ^ 1072) (by
      have t := abs_add_le (val x.b) ((val x.w + val x.r) * x.mid)
      exact budget_le (by linarith) (by linarith))
  have aBX : |val x.b + (val x.w + val x.r) * x.mid| ≤ |val x.b| + x.mu * |x.mid| :=
    (abs_add_le _ _).trans (by linarith)
  have nSB := (fitc_mul nS nBX (le_refl x.sig) aBX σ0 (by positivity) (by norm_num)
    (by positivity) (by
      calc (x.sig + x.sig + 1) * (|val x.b| + x.mu * |x.mid| +
            (|val x.b| + x.mu * (6 * |x.mid| + 6 * x.rho)) +
            (6 * x.mu + 3 * |x.mid| + 2 * x.rho + 4))
          ≤ (3 * x.mass) * (40 * (x.mass * x.zmag)) := by
            apply mul2_le (by positivity) (by positivity) (by linarith)
            have : x.mass ≤ x.mass * x.zmag := le_mul_of_one_le_right (by linarith) z1
            have : x.zmag ≤ x.mass * x.zmag := le_mul_of_one_le_left (by linarith) n1
            linarith
        _ ≤ 2 ^ 897 := by linarith)).mono
    (e' := (x.sig * (4 * |val x.b| + x.mu * (9 * |x.mid| + 7 * x.rho))) / 2 ^ 50 +
      (x.sig * (7 * x.mu + 4 * |x.mid| + 3 * x.rho + 5) + 2 * |val x.b| +
        2 * (x.mu * |x.mid|) + x.mu * x.rho + x.mu + |x.mid| + x.rho + 2) / 2 ^ 1072)
    (budget_le (by linarith) (by linarith))
  have aSB : |(val x.p + val x.q0) * (val x.b + (val x.w + val x.r) * x.mid)| ≤
      x.sig * (|val x.b| + x.mu * |x.mid|) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left aBX σ0
  have nCen := (fitc_add (fit_pt fd) nSB (le_refl _) aSB le_rfl (by positivity) le_rfl
    (by positivity) (by linarith)).mono
    (e' := x.ecen / 2 ^ 50 + x.tcen / 2 ^ 1072) (by
      have t := abs_add_le (val x.d)
        ((val x.p + val x.q0) * (val x.b + (val x.w + val x.r) * x.mid))
      unfold Input.ecen Input.tcen
      exact budget_le (by linarith) (by linarith))
  refine nCen.congr ?_
  simp only [Input.center, Input.composed, center_compose, Input.coeffs, Input.mid, Input.rho]
  ring

/-! ### The radius -/

/-- The product of two points. -/
theorem fit_mulpt {f g : Float} (hf : Finite f.toBits) (hg : Finite g.toBits)
    (hb : |val f| * |val g| ≤ 2 ^ 897) :
    Fit (mul (point f) (point g)) (val f * val g) ((|val f| * |val g|) / 2 ^ 50 + 1 / 2 ^ 1072) :=
  (fitc_mul (fit_pt hf) (fit_pt hg) (le_refl _) (le_refl _) le_rfl le_rfl le_rfl le_rfl
    (by simpa using hb)).mono (budget_le (by simp) (by simp))

/-- The sum of two intervals with unit floors. -/
theorem fit_add1 {X Y : Interval} {x y a b : ℝ} (hX : Fit X x (a / 2 ^ 50 + 1 / 2 ^ 1072))
    (hY : Fit Y y (b / 2 ^ 50 + 1 / 2 ^ 1072)) (ha : |x| ≤ a) (hb : |y| ≤ b)
    (hs : a + b ≤ 2 ^ 890) :
    Fit (add X Y) (x + y) ((3 * (a + b)) / 2 ^ 50 + 4 / 2 ^ 1072) := by
  have a0 := (abs_nonneg x).trans ha
  have b0 := (abs_nonneg y).trans hb
  have t := abs_add_le x y
  exact (fitc_add hX hY ha hb a0 b0 (by norm_num) (by norm_num) (by linarith)).mono
    (budget_le (by linarith) (by norm_num))

/-- The difference of two intervals with unit floors. -/
theorem fit_sub1 {X Y : Interval} {x y a b : ℝ} (hX : Fit X x (a / 2 ^ 50 + 1 / 2 ^ 1072))
    (hY : Fit Y y (b / 2 ^ 50 + 1 / 2 ^ 1072)) (ha : |x| ≤ a) (hb : |y| ≤ b)
    (hs : a + b ≤ 2 ^ 890) :
    Fit (sub X Y) (x - y) ((3 * (a + b)) / 2 ^ 50 + 4 / 2 ^ 1072) := by
  have a0 := (abs_nonneg x).trans ha
  have b0 := (abs_nonneg y).trans hb
  have t := abs_sub x y
  exact (fitc_sub hX hY ha hb a0 b0 (by norm_num) (by norm_num) (by linarith)).mono
    (budget_le (by linarith) (by norm_num))

/-- Half of an interval. -/
theorem fit_halve {X : Interval} {x a : ℝ} (hX : Fit X x ((3 * a) / 2 ^ 50 + 4 / 2 ^ 1072))
    (ha : |x| ≤ a) (hs : a ≤ 2 ^ 890) :
    Fit (mul X (point 0.5)) (x * (1 / 2)) ((3 * a) / 2 ^ 50 + 4 / 2 ^ 1072) := by
  have a0 := (abs_nonneg x).trans ha
  exact (fitc_mul hX fit_half ha (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2) (by positivity) le_rfl
    (by norm_num) le_rfl (by nlinarith)).mono (budget_le (by nlinarith) (by norm_num))

/-- `T₁ = |p||a| + |w||q₁|`, `T₂ = |a||q₁| + |c||q₂|`, `T₃ = |w||q₂| + |p||c|`,
`T₄ = |a||q₂| + |c||q₁|`. -/
noncomputable def Input.t1 (x : Input) : ℝ := |val x.p| * |val x.a| + |val x.w| * |val x.q1|
noncomputable def Input.t2 (x : Input) : ℝ := |val x.a| * |val x.q1| + |val x.c| * |val x.q2|
noncomputable def Input.t3 (x : Input) : ℝ := |val x.w| * |val x.q2| + |val x.p| * |val x.c|
noncomputable def Input.t4 (x : Input) : ℝ := |val x.a| * |val x.q2| + |val x.c| * |val x.q1|

/-- The floor budget of the radius. -/
noncomputable def Input.tspread (x : Input) : ℝ :=
  x.rho * (6 * |val x.q0| + 32) + 3 * x.terms + |val x.q0| + 2

set_option maxHeartbeats 1000000 in
theorem spread_fit {x : Input} (hV : x.Valid) (hS : Scale x) :
    Fit (spread x) x.radius ((23 * (x.rho * x.terms)) / 2 ^ 50 + x.tspread / 2 ^ 1072) := by
  obtain ⟨fzl, fzh, fb, fw, fr, fa, fc, fd, fp, fq0, fq1, fq2⟩ := finite_of_valid hV
  obtain ⟨hN, hZ, hZN, hNN⟩ := hS.bounds
  have NN : x.mass * x.mass ≤ 2 ^ 880 := by rw [← pow_two]; exact hNN
  have pN := hS.p; have wN := hS.w; have rN := hS.r; have aN := hS.a; have cN := hS.c
  have q0N := hS.q0; have q1N := hS.q1; have q2N := hS.q2; have μN := hS.mu
  have p0 := abs_nonneg (val x.p); have w0 := abs_nonneg (val x.w)
  have r0 := abs_nonneg (val x.r); have a0 := abs_nonneg (val x.a)
  have c0 := abs_nonneg (val x.c); have q00 := abs_nonneg (val x.q0)
  have q10 := abs_nonneg (val x.q1); have q20 := abs_nonneg (val x.q2)
  have μ0 : 0 ≤ x.mu := abs_nonneg _
  have ρ0 := hS.rho0; have ρZ := hS.rho
  have n1 := hS.n1; have z1 := hS.z1
  have pw := mul2_le p0 w0 pN wN; have pr := mul2_le p0 r0 pN rN
  have pa := mul2_le p0 a0 pN aN; have pc := mul2_le p0 c0 pN cN
  have wq1 := mul2_le w0 q10 wN q1N; have wq2 := mul2_le w0 q20 wN q2N
  have aq1 := mul2_le a0 q10 aN q1N; have aq2 := mul2_le a0 q20 aN q2N
  have cq1 := mul2_le c0 q10 cN q1N; have cq2 := mul2_le c0 q20 cN q2N
  have μq0 := mul2_le μ0 q00 μN q0N
  have pw0 := mul_nonneg p0 w0; have pr0 := mul_nonneg p0 r0; have pa0 := mul_nonneg p0 a0
  have pc0 := mul_nonneg p0 c0; have wq10 := mul_nonneg w0 q10; have wq20 := mul_nonneg w0 q20
  have aq10 := mul_nonneg a0 q10; have aq20 := mul_nonneg a0 q20
  have cq10 := mul_nonneg c0 q10; have cq20 := mul_nonneg c0 q20
  have μq00 := mul_nonneg μ0 q00
  have hterms : x.terms = |val x.p| * |val x.w| + |val x.p| * |val x.r| + x.mu * |val x.q0| +
      x.t1 + x.t2 / 2 + x.t3 + x.t4 / 2 := by
    unfold Input.terms Input.t1 Input.t2 Input.t3 Input.t4 Input.mu; ring
  have T0 : 0 ≤ x.terms := by
    rw [hterms]; unfold Input.t1 Input.t2 Input.t3 Input.t4; positivity
  have TN : x.terms ≤ 9 * (x.mass * x.mass) := by
    rw [hterms]; unfold Input.t1 Input.t2 Input.t3 Input.t4; linarith
  -- the composed coefficients
  have nP := fit_mulpt fp fw (by linarith)
  have nPR := fit_mulpt fp fr (by linarith)
  have nM := (fitc_add (fit_pt fw) (fit_pt fr) (le_refl _) (le_refl _) le_rfl le_rfl le_rfl
    le_rfl (by linarith)).mono
    (e' := x.mu / 2 ^ 50 + 1 / 2 ^ 1072) (by unfold Input.mu; norm_num)
  have nMQ := (fitc_mul nM (fit_pt fq0) (le_refl x.mu) (le_refl _) μ0 le_rfl (by norm_num)
    le_rfl (by nlinarith)).mono
    (e' := (3 * (x.mu * |val x.q0|)) / 2 ^ 50 + (2 * |val x.q0| + 1) / 2 ^ 1072)
    (budget_le (by linarith) (by linarith))
  have aPR : |val x.p * val x.r| ≤ |val x.p| * |val x.r| := le_of_eq (abs_mul _ _)
  have aMQ : |(val x.w + val x.r) * val x.q0| ≤ x.mu * |val x.q0| := le_of_eq (abs_mul _ _)
  have nQ0 := (fitc_add nPR nMQ aPR aMQ (by positivity) (by positivity) (by norm_num)
    (by positivity) (by linarith)).mono
    (e' := (3 * (|val x.p| * |val x.r|) + 5 * (x.mu * |val x.q0|)) / 2 ^ 50 +
      (3 * |val x.q0| + 4) / 2 ^ 1072) (by
      have t := abs_add_le (val x.p * val x.r) ((val x.w + val x.r) * val x.q0)
      exact budget_le (by linarith) (by linarith))
  have aQ0 : |val x.p * val x.r + (val x.w + val x.r) * val x.q0| ≤
      |val x.p| * |val x.r| + x.mu * |val x.q0| := (abs_add_le _ _).trans (by linarith)
  have nS1 := fit_add1 (fit_mulpt fp fa (by linarith)) (fit_mulpt fw fq1 (by linarith))
    (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _)) (by linarith)
  have nS2 := fit_add1 (fit_mulpt fa fq1 (by linarith)) (fit_mulpt fc fq2 (by linarith))
    (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _)) (by linarith)
  have aS2 : |val x.a * val x.q1 + val x.c * val x.q2| ≤ x.t2 := by
    unfold Input.t2; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have nH2 := fit_halve (nS2.mono (le_of_eq (by unfold Input.t2; ring))) aS2
    (by unfold Input.t2; linarith)
  have aS1 : |val x.p * val x.a + val x.w * val x.q1| ≤ x.t1 := by
    unfold Input.t1; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have aH2 : |(val x.a * val x.q1 + val x.c * val x.q2) * (1 / 2)| ≤ x.t2 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have t10 : 0 ≤ x.t1 := by unfold Input.t1; positivity
  have t20 : 0 ≤ x.t2 := by unfold Input.t2; positivity
  have t30 : 0 ≤ x.t3 := by unfold Input.t3; positivity
  have t40 : 0 ≤ x.t4 := by unfold Input.t4; positivity
  have t1N : x.t1 ≤ 2 * (x.mass * x.mass) := by unfold Input.t1; linarith
  have t2N : x.t2 ≤ 2 * (x.mass * x.mass) := by unfold Input.t2; linarith
  have t3N : x.t3 ≤ 2 * (x.mass * x.mass) := by unfold Input.t3; linarith
  have t4N : x.t4 ≤ 2 * (x.mass * x.mass) := by unfold Input.t4; linarith
  have nQ1 := (fitc_add (E := 3 * x.t1) (T := 4) (A := x.t1) (B := x.t2 / 2)
    (nS1.mono (e' := (3 * x.t1) / 2 ^ 50 + 4 / 2 ^ 1072) (le_of_eq (by unfold Input.t1; ring)))
    nH2 aS1
    aH2 (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by linarith)).mono
    (e' := (5 * (x.t1 + x.t2)) / 2 ^ 50 + 10 / 2 ^ 1072) (by
      have t := abs_add_le (val x.p * val x.a + val x.w * val x.q1)
        ((val x.a * val x.q1 + val x.c * val x.q2) * (1 / 2))
      exact budget_le (by linarith) (by norm_num))
  have nS3 := fit_sub1 (fit_mulpt fw fq2 (by linarith)) (fit_mulpt fp fc (by linarith))
    (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _)) (by linarith)
  have nS4 := fit_sub1 (fit_mulpt fa fq2 (by linarith)) (fit_mulpt fc fq1 (by linarith))
    (le_of_eq (abs_mul _ _)) (le_of_eq (abs_mul _ _)) (by linarith)
  have aS4 : |val x.a * val x.q2 - val x.c * val x.q1| ≤ x.t4 := by
    unfold Input.t4; rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
  have nH4 := fit_halve (nS4.mono (le_of_eq (by unfold Input.t4; ring))) aS4
    (by unfold Input.t4; linarith)
  have aS3 : |val x.w * val x.q2 - val x.p * val x.c| ≤ x.t3 := by
    unfold Input.t3; rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
  have aH4 : |(val x.a * val x.q2 - val x.c * val x.q1) * (1 / 2)| ≤ x.t4 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have nQ2 := (fitc_add (E := 3 * x.t3) (T := 4) (A := x.t3) (B := x.t4 / 2)
    (nS3.mono (e' := (3 * x.t3) / 2 ^ 50 + 4 / 2 ^ 1072) (le_of_eq (by unfold Input.t3; ring)))
    nH4 aS3
    aH4 (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by linarith)).mono
    (e' := (5 * (x.t3 + x.t4)) / 2 ^ 50 + 10 / 2 ^ 1072) (by
      have t := abs_add_le (val x.w * val x.q2 - val x.p * val x.c)
        ((val x.a * val x.q2 - val x.c * val x.q1) * (1 / 2))
      exact budget_le (by linarith) (by norm_num))
  have aQ1 : |val x.p * val x.a + val x.w * val x.q1 +
      (val x.a * val x.q1 + val x.c * val x.q2) * (1 / 2)| ≤ x.t1 + x.t2 / 2 :=
    (abs_add_le _ _).trans (by linarith)
  have aQ2 : |val x.w * val x.q2 - val x.p * val x.c +
      (val x.a * val x.q2 - val x.c * val x.q1) * (1 / 2)| ≤ x.t3 + x.t4 / 2 :=
    (abs_add_le _ _).trans (by linarith)
  -- the magnitudes
  have nA1 := (fitc_add (A := |val x.p| * |val x.w|)
    (B := |val x.p| * |val x.r| + x.mu * |val x.q0|) (fit_abs nP) (fit_abs nQ0)
    (by rw [abs_abs, abs_mul]) (by rw [abs_abs]; exact aQ0) (by positivity) (by positivity)
    (by norm_num) (by positivity) (by linarith)).mono
    (e' := (3 * (|val x.p| * |val x.w|) + 5 * (|val x.p| * |val x.r|) +
      7 * (x.mu * |val x.q0|)) / 2 ^ 50 + (4 * |val x.q0| + 7) / 2 ^ 1072) (by
      have t := abs_add_le |val x.p * val x.w| |val x.p * val x.r + (val x.w + val x.r) * val x.q0|
      rw [abs_abs, abs_abs] at t
      have hm : |val x.p * val x.w| = |val x.p| * |val x.w| := abs_mul _ _
      exact budget_le (by linarith) (by linarith))
  have nA2 := (fitc_add (A := x.t1 + x.t2 / 2) (B := x.t3 + x.t4 / 2) (fit_abs nQ1)
    (fit_abs nQ2) (by rw [abs_abs]; exact aQ1) (by rw [abs_abs]; exact aQ2) (by positivity) (by positivity) (by norm_num) (by norm_num)
    (by linarith)).mono
    (e' := (7 * (x.t1 + x.t2 + x.t3 + x.t4)) / 2 ^ 50 + 22 / 2 ^ 1072) (by
      have t := abs_add_le |val x.p * val x.a + val x.w * val x.q1 +
        (val x.a * val x.q1 + val x.c * val x.q2) * (1 / 2)|
        |val x.w * val x.q2 - val x.p * val x.c +
          (val x.a * val x.q2 - val x.c * val x.q1) * (1 / 2)|
      rw [abs_abs, abs_abs] at t
      exact budget_le (by linarith) (by norm_num))
  have aA1 : |(|val x.p * val x.w| + |val x.p * val x.r + (val x.w + val x.r) * val x.q0|)| ≤
      |val x.p| * |val x.w| + (|val x.p| * |val x.r| + x.mu * |val x.q0|) := by
    rw [abs_of_nonneg (by positivity), abs_mul]; linarith
  have aA2 : |(|val x.p * val x.a + val x.w * val x.q1 +
      (val x.a * val x.q1 + val x.c * val x.q2) * (1 / 2)| +
      |val x.w * val x.q2 - val x.p * val x.c +
        (val x.a * val x.q2 - val x.c * val x.q1) * (1 / 2)|)| ≤
      (x.t1 + x.t2 / 2) + (x.t3 + x.t4 / 2) := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have nMag := (fitc_add nA1 nA2 aA1 aA2 (by positivity) (by positivity) (by positivity)
    (by norm_num) (by linarith)).mono
    (e' := (18 * x.terms) / 2 ^ 50 + (5 * |val x.q0| + 31) / 2 ^ 1072) (by
      have t := abs_add_le (|val x.p * val x.w| + |val x.p * val x.r + (val x.w + val x.r) *
        val x.q0|) (|val x.p * val x.a + val x.w * val x.q1 +
          (val x.a * val x.q1 + val x.c * val x.q2) * (1 / 2)| +
        |val x.w * val x.q2 - val x.p * val x.c +
          (val x.a * val x.q2 - val x.c * val x.q1) * (1 / 2)|)
      have := aA1; have := aA2
      exact budget_le (by rw [hterms]; linarith) (by linarith))
  have aMag : |(|val x.p * val x.w| + |val x.p * val x.r + (val x.w + val x.r) * val x.q0|) +
      (|val x.p * val x.a + val x.w * val x.q1 +
        (val x.a * val x.q1 + val x.c * val x.q2) * (1 / 2)| +
      |val x.w * val x.q2 - val x.p * val x.c +
        (val x.a * val x.q2 - val x.c * val x.q1) * (1 / 2)|)| ≤ x.terms := by
    rw [abs_of_nonneg (by positivity), hterms]
    have := abs_abs (val x.p * val x.w)
    rw [abs_of_nonneg (by positivity)] at aA1 aA2
    linarith
  have nH := halfWidth_fit hV hS
  have nE := fitc_mul nH nMag (le_of_eq (abs_of_nonneg ρ0)) aMag (by positivity) (by positivity)
    (by norm_num) (by positivity) (by
      calc (x.rho + 3 * x.rho + 2) * (x.terms + 18 * x.terms + (5 * |val x.q0| + 31))
          ≤ (6 * x.zmag) * (226 * (x.mass * x.mass)) := by
            apply mul2_le (by positivity) (by positivity) (by linarith)
            have : |val x.q0| ≤ x.mass * x.mass := le_trans q0N (le_mul_of_one_le_left
              (by linarith) n1)
            have : 1 ≤ x.mass * x.mass := one_le_mul_of_one_le_of_one_le n1 n1
            linarith
        _ ≤ 2 ^ 897 := by
            have := hS.zn
            nlinarith)
  refine (nE.congr ?_).mono ?_
  · simp only [Input.radius, radius, Input.composed, compose, Input.coeffs, Input.rho]
    ring_nf
  · have rT := mul_nonneg ρ0 T0
    have rq := mul_nonneg ρ0 q00
    unfold Input.tspread
    exact budget_le (by linarith) (by linarith)

/-! ### The result -/

/-- The radius is at most the half-width times the sum of the magnitudes of the terms. -/
theorem radius_le_terms {x : Input} (hle : val x.zlo ≤ val x.zhi) :
    x.radius ≤ x.rho * x.terms := by
  have ρ0 : 0 ≤ x.rho := by unfold Input.rho; linarith
  have h1 : |val x.p * val x.w| = |val x.p| * |val x.w| := abs_mul _ _
  have h2 : |val x.p * val x.r + (val x.w + val x.r) * val x.q0| ≤
      |val x.p| * |val x.r| + |val x.w + val x.r| * |val x.q0| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have h3 : |val x.p * val x.a + val x.w * val x.q1 + (val x.a * val x.q1 + val x.c * val x.q2) / 2| ≤
      |val x.p| * |val x.a| + |val x.w| * |val x.q1| +
        (|val x.a| * |val x.q1| + |val x.c| * |val x.q2|) / 2 := by
    have e1 := abs_add_le (val x.p * val x.a + val x.w * val x.q1)
      ((val x.a * val x.q1 + val x.c * val x.q2) / 2)
    have e2 := abs_add_le (val x.p * val x.a) (val x.w * val x.q1)
    have e3 := abs_add_le (val x.a * val x.q1) (val x.c * val x.q2)
    have e4 : |(val x.a * val x.q1 + val x.c * val x.q2) / 2| =
        |val x.a * val x.q1 + val x.c * val x.q2| / 2 := by rw [abs_div]; norm_num
    rw [abs_mul, abs_mul] at e2 e3
    linarith
  have h4 : |-(val x.p * val x.c) + val x.w * val x.q2 +
      (val x.a * val x.q2 - val x.c * val x.q1) / 2| ≤
      |val x.p| * |val x.c| + |val x.w| * |val x.q2| +
        (|val x.a| * |val x.q2| + |val x.c| * |val x.q1|) / 2 := by
    have e1 := abs_add_le (-(val x.p * val x.c) + val x.w * val x.q2)
      ((val x.a * val x.q2 - val x.c * val x.q1) / 2)
    have e2 := abs_add_le (-(val x.p * val x.c)) (val x.w * val x.q2)
    have e3 := abs_sub (val x.a * val x.q2) (val x.c * val x.q1)
    have e4 : |(val x.a * val x.q2 - val x.c * val x.q1) / 2| =
        |val x.a * val x.q2 - val x.c * val x.q1| / 2 := by rw [abs_div]; norm_num
    rw [abs_neg, abs_mul, abs_mul] at e2
    rw [abs_mul, abs_mul] at e3
    linarith
  unfold Input.radius radius
  simp only [Input.composed, compose, Input.coeffs]
  have e : (val x.zhi - val x.zlo) / 2 = x.rho := rfl
  rw [e]
  apply mul_le_mul_of_nonneg_left _ ρ0
  unfold Input.terms
  linarith

/-- The center as the program's expression. -/
theorem center_eq (x : Input) :
    x.center = val x.d + (val x.p + val x.q0) * (val x.b + (val x.w + val x.r) * x.mid) := by
  simp only [Input.center, Input.composed, center_compose, Input.coeffs, Input.mid, Input.rho]
  ring

set_option maxHeartbeats 1000000 in
/-- **Acceptance and width.**  On the range `scale ≤ 2^880` the core is accepted and at most
`2 radius + slack` wide. -/
theorem core_width {x : Input} (hV : x.Valid) (hs : x.scale ≤ 2 ^ 880) :
    (core x).status = 0 ∧ val (core x).hi - val (core x).lo ≤ 2 * x.radius + x.slack := by
  have hS := scale_of hV.2 hs
  have nC := center_fit hV hS
  have nE := spread_fit hV hS
  have R0 := radius_nonneg hV.2
  have RT := radius_le_terms hV.2
  have nY := fit_symm nE R0
  obtain ⟨hN, hZ, hZN, hNN⟩ := hS.bounds
  have NN : x.mass * x.mass ≤ 2 ^ 880 := by rw [← pow_two]; exact hNN
  have n1 := hS.n1; have z1 := hS.z1
  have σ0 : 0 ≤ x.sig := abs_nonneg _
  have μ0 : 0 ≤ x.mu := abs_nonneg _
  have m0 := abs_nonneg x.mid
  have b0 := abs_nonneg (val x.b)
  have d0 := abs_nonneg (val x.d)
  have q00 := abs_nonneg (val x.q0)
  have ρ0 := hS.rho0; have ρZ := hS.rho; have mZ := hS.mid
  have σN := hS.sig; have μN := hS.mu; have bN := hS.b; have dN := hS.d; have q0N := hS.q0
  have zl0 := abs_nonneg (val x.zlo); have zh0 := abs_nonneg (val x.zhi)
  have T0 : 0 ≤ x.terms := by unfold Input.terms; positivity
  have TN : x.terms ≤ 9 * (x.mass * x.mass) := by
    unfold Input.terms
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.p hS.w
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.p hS.r
    have := mul2_le (abs_nonneg _) (abs_nonneg _) μN q0N
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.p hS.a
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.w hS.q1
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.a hS.q1
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.c hS.q2
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.p hS.c
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.w hS.q2
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.a hS.q2
    have := mul2_le (abs_nonneg _) (abs_nonneg _) hS.c hS.q1
    have : x.mu = |val x.w + val x.r| := rfl
    linarith
  -- magnitudes in units of the scale
  have sc : x.scale = x.zmag * x.mass ^ 2 := rfl
  have m2 : 1 ≤ x.mass ^ 2 := one_le_pow₀ n1
  have mm2 : x.mass ≤ x.mass ^ 2 := le_self_pow₀ n1 (by norm_num)
  have z0 : 0 ≤ x.zmag := by linarith
  have one_s : 1 ≤ x.scale := by rw [sc]; exact one_le_mul_of_one_le_of_one_le z1 m2
  have NN_s : x.mass * x.mass ≤ x.scale := by
    rw [sc, ← pow_two]; exact le_mul_of_one_le_left (by positivity) z1
  have N_s : x.mass ≤ x.scale := mm2.trans (by rw [← pow_two] at NN_s; exact NN_s)
  have Z_s : x.zmag ≤ x.scale := by rw [sc]; exact le_mul_of_one_le_right z0 m2
  have ZN_s : x.zmag * x.mass ≤ x.scale := by rw [sc]; exact mul_le_mul_of_nonneg_left mm2 z0
  have NZ_s : x.mass * x.zmag ≤ x.scale := by rw [mul_comm]; exact ZN_s
  have NNZ_s : x.mass * x.mass * x.zmag ≤ x.scale := by rw [sc]; ring_nf; exact le_refl _
  have σμ := mul2_le σ0 μ0 σN μN
  have σm := mul2_le σ0 m0 σN mZ
  have σρ := mul2_le σ0 ρ0 σN ρZ
  have μm := mul2_le μ0 m0 μN mZ
  have μρ := mul2_le μ0 ρ0 μN ρZ
  have ρq := mul2_le ρ0 q00 ρZ q0N
  have σb := mul2_le σ0 b0 σN bN
  have ρT := mul_nonneg ρ0 T0
  have ρTs : x.rho * x.terms ≤ 9 * x.scale := by
    have := mul2_le ρ0 T0 ρZ TN
    have e : x.zmag * (9 * (x.mass * x.mass)) = 9 * x.scale := by rw [sc]; ring
    linarith
  have tc0 : 0 ≤ x.tcen := by unfold Input.tcen; positivity
  have tcN : x.tcen ≤ 41 * x.scale := by unfold Input.tcen; linarith
  have ts0 : 0 ≤ x.tspread := by unfold Input.tspread; positivity
  have tsN : x.tspread ≤ 68 * x.scale := by unfold Input.tspread; linarith
  have σμm := mul_le_mul_of_nonneg_left hS.midh (mul_nonneg σ0 μ0)
  have σμr := mul_le_mul_of_nonneg_left hS.rhoh (mul_nonneg σ0 μ0)
  have σμz : x.sig * x.mu * (|val x.zlo| + |val x.zhi|) ≤ x.scale := by
    have := mul3_le σ0 μ0 (add_nonneg zl0 zh0) σN μN
      (by unfold Input.zmag; linarith : |val x.zlo| + |val x.zhi| ≤ x.zmag)
    linarith
  have ec0 : 0 ≤ x.ecen := by unfold Input.ecen; positivity
  have ecN : x.ecen ≤ |val x.d| + 6 * (x.sig * |val x.b|) +
      19 / 2 * (x.sig * x.mu * (|val x.zlo| + |val x.zhi|)) := by
    unfold Input.ecen; linarith
  have es : x.sig = |val x.p + val x.q0| := rfl
  have em : x.mu = |val x.w + val x.r| := rfl
  have hc : |x.center| ≤ |val x.d| + x.sig * |val x.b| +
      1 / 2 * (x.sig * x.mu * (|val x.zlo| + |val x.zhi|)) := by
    rw [center_eq]
    have e1 := abs_add_le (val x.d) ((val x.p + val x.q0) * (val x.b + (val x.w + val x.r) * x.mid))
    have e2 := abs_add_le (val x.b) ((val x.w + val x.r) * x.mid)
    rw [abs_mul, ← es] at e1
    rw [abs_mul, ← em] at e2
    have e3 := mul_le_mul_of_nonneg_left e2 σ0
    linarith
  have ecS : x.ecen ≤ 20 * x.scale := by linarith
  have hcS : |x.center| ≤ 20 * x.scale := by linarith
  have rS : x.radius ≤ 9 * x.scale := by linarith
  have nK := fit_add nC nY (by
    simp only [abs_zero]
    have : x.ecen / 2 ^ 50 + x.tcen / 2 ^ 1072 ≤ x.ecen + x.tcen := by
      have := div_le_self ec0 (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
      have := div_le_self tc0 (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
      linarith
    have : 23 * (x.rho * x.terms) / 2 ^ 50 + x.tspread / 2 ^ 1072 ≤
        23 * (x.rho * x.terms) + x.tspread := by
      have := div_le_self (by positivity : (0 : ℝ) ≤ 23 * (x.rho * x.terms))
        (by norm_num : (1 : ℝ) ≤ 2 ^ 50)
      have := div_le_self ts0 (by norm_num : (1 : ℝ) ≤ 2 ^ 1072)
      linarith
    linarith)
  have hcore : core x = add (centerWith x (halfWidth x)) (make (-(spread x).hi) (spread x).hi) := by
    rw [core_eq]; simp [nE.1]
  rw [hcore]
  refine ⟨nK.1, nK.2.2.2.2.2.trans ?_⟩
  rw [add_zero]
  unfold Input.slack
  have er : x.rho = (val x.zhi - val x.zlo) / 2 := rfl
  rw [← es, ← em, ← er]
  have cen0 := abs_nonneg x.center
  have : x.sig * (|val x.b| + x.mu * (|val x.zlo| + |val x.zhi|)) =
      x.sig * |val x.b| + x.sig * x.mu * (|val x.zlo| + |val x.zhi|) := by ring
  rw [this]
  have σb0 := mul_nonneg σ0 b0
  have σμz0 := mul_nonneg (mul_nonneg σ0 μ0) (add_nonneg zl0 zh0)
  linarith

/-- **The acceptance and distance clauses of `LayerSpec`.** -/
theorem layerFunctional_close {x : Input} (hV : x.Valid) (hs : x.scale ≤ 2 ^ 880) :
    (layerFunctional x).status = 0 ∧
      x.center - x.radius - x.slack ≤ val (layerFunctional x).lo ∧
      val (layerFunctional x).hi ≤ x.center + x.radius + x.slack := by
  obtain ⟨hc, hw⟩ := core_width hV hs
  have hv := (valid_iff x).mpr hV
  have e : layerFunctional x = core x := by
    unfold layerFunctional; simp [hv, hc]
  rw [e]
  obtain ⟨l, u⟩ := core_containsIdeal hV.2 hc
  refine ⟨hc, by linarith, by linarith⟩

/-- **The relation of the master theorem** holds for every input. -/
theorem layerFunctional_spec (x : Input) : LayerSpec x (layerFunctional x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := layerFunctional_sound x
  refine ⟨h1, h2, h3, fun hs1 => ?_, h4, h5, fun hV hs => layerFunctional_close hV hs⟩
  have hV := (h3.mp hs1).1
  refine ⟨hV, ?_⟩
  by_contra hn
  have := (layerFunctional_close hV (not_lt.mp hn)).1
  rw [hs1] at this
  exact absurd this (by decide)

end Library.Numerics.Fourier.Functional
