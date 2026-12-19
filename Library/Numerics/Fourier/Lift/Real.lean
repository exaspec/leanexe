module

public import Library.Numerics.Fourier.Bridge.Alias
public import Library.Numerics.Interval.Jets.RealProof
public import Library.Numerics.Interval.Elementary.HyperbolicProof
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-!
The real objects of the lifted forcing.  The forcing is `a(x) = sin 2πx + cos(4πx)/2`, written with
`T = 2π` as `sin(Tx) + cos(2Tx)/2` (`forcing_eq`), and its derivatives `a1` and `a2`.  A tanh unit
`unit0 w d x = tanh(w a(x) + d)` has the derivatives `unit1` and `unit2`, and `unit_bound2` bounds the
second by `B2 w = 120|w| + 320|w|²`, from `|tanh'| ≤ 1`, `|tanh''| ≤ 2`, `|a'| ≤ 2T`, `|a''| ≤ 3T²`,
and `T² ≤ 40`.  A layer `b + Σⱼ Wⱼ unit0 (wⱼ) (dⱼ) x` of such units is periodic on `[0, 1]` with its
slope and belongs to the class `Admissible 1 M₂` of the bridge for every `M₂ ≥ Σⱼ |Wⱼ| B2 wⱼ`
(`lifted_admissible`).  `field p c` is channel `c` of the lifted field with the exact values of the
binary64 words of `p`, in the layout of the request: the 8 weights, the 8 biases, the 4×8 weights in
row-major order, and the 4 biases, and `field_admissible` instantiates `lifted_admissible` with
`m2Bound p c`.  `forcing_modes` writes the forcing as the real part of the spectral sum of the modes
`±1` and `±2` with coefficients `∓i/2` and `1/4`.

The calculus follows the supplied estimates for this lifting map, restricted to the second order
that the bridge's `fftCoeffs` takes.
-/

namespace Library.Numerics.Fourier.Lift

open Library.Numerics.Fourier.Bridge
open CodeLib.IEEE64 (value)
open Real (sin cos tanh)

/-- `2π`, the frequency of the forcing's first mode. -/
noncomputable def T : ℝ := 2 * Real.pi

/-- The forcing `sin(2πx) + cos(4πx)/2`. -/
noncomputable def forcing (x : ℝ) : ℝ := sin (T * x) + cos (2 * T * x) / 2

/-- The derivative of the forcing. -/
noncomputable def a1 (x : ℝ) : ℝ := T * (cos (T * x) - sin (2 * T * x))

/-- The second derivative of the forcing. -/
noncomputable def a2 (x : ℝ) : ℝ := -T ^ 2 * (sin (T * x) + 2 * cos (2 * T * x))

/-- The third derivative of the forcing. -/
noncomputable def a3 (x : ℝ) : ℝ := T ^ 3 * (4 * sin (2 * T * x) - cos (T * x))

theorem forcing_eq (x : ℝ) :
    forcing x = Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) / 2 := by
  unfold forcing T
  ring_nf

theorem forcing_derivs (x : ℝ) :
    HasDerivAt forcing (a1 x) x ∧ HasDerivAt a1 (a2 x) x ∧ HasDerivAt a2 (a3 x) x := by
  have h := (hasDerivAt_id' x).const_mul T
  have g := (hasDerivAt_id' x).const_mul (2 * T)
  refine ⟨?_, ?_, ?_⟩
  · convert h.sin.fun_add (g.cos.div_const 2) using 1 <;> try rfl
    unfold a1
    ring
  · convert (h.cos.fun_sub g.sin).const_mul T using 1 <;> try rfl
    unfold a2
    ring
  · convert (h.sin.fun_add (g.cos.const_mul 2)).const_mul (-T ^ 2) using 1 <;> try rfl
    unfold a3
    ring

/-- `tanh' = 1 - tanh²`. -/
noncomputable def t1 (y : ℝ) : ℝ := 1 - tanh y ^ 2

/-- `tanh'' = -2 tanh (1 - tanh²)`. -/
noncomputable def t2 (y : ℝ) : ℝ := -2 * tanh y * t1 y

theorem tanh_derivs (y : ℝ) : HasDerivAt tanh (t1 y) y ∧ HasDerivAt t1 (t2 y) y := by
  have h : HasDerivAt tanh (t1 y) y := Library.Numerics.Interval.Jets.hasDerivAt_tanh y
  refine ⟨h, ?_⟩
  convert (h.pow 2).const_sub 1 using 1 <;> try rfl
  unfold t2
  push_cast
  ring

/-- The argument `w a(x) + d` of a tanh unit. -/
noncomputable def arg (w d x : ℝ) : ℝ := w * forcing x + d

/-- A tanh unit, `tanh(w a(x) + d)`. -/
noncomputable def unit0 (w d x : ℝ) : ℝ := tanh (arg w d x)

/-- The derivative of a tanh unit. -/
noncomputable def unit1 (w d x : ℝ) : ℝ := t1 (arg w d x) * (w * a1 x)

/-- The second derivative of a tanh unit. -/
noncomputable def unit2 (w d x : ℝ) : ℝ :=
  t2 (arg w d x) * (w * a1 x) ^ 2 + t1 (arg w d x) * (w * a2 x)

theorem unit_derivs (w d x : ℝ) :
    HasDerivAt (unit0 w d) (unit1 w d x) x ∧ HasDerivAt (unit1 w d) (unit2 w d x) x := by
  obtain ⟨h₁, h₂, -⟩ := forcing_derivs x
  have p : HasDerivAt (arg w d) (w * a1 x) x := (h₁.const_mul w).add_const d
  have q := h₂.const_mul w
  obtain ⟨v₀, v₁⟩ := tanh_derivs (arg w d x)
  have u₁ := v₁.comp x p
  refine ⟨v₀.comp x p, ?_⟩
  convert u₁.fun_mul q using 1 <;> try rfl
  simp only [unit2, Function.comp_apply]
  ring

theorem tanh_bounds (y : ℝ) : |t1 y| ≤ 1 ∧ |t2 y| ≤ 2 := by
  have h := Library.Numerics.Interval.abs_tanh_le_one y
  have hs : tanh y ^ 2 ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp h
    nlinarith
  have hp := sq_nonneg (tanh y)
  have h₁ : |t1 y| ≤ 1 := by unfold t1; rw [abs_le]; constructor <;> linarith
  refine ⟨h₁, ?_⟩
  unfold t2
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa using mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
    h₁ (abs_nonneg _) (by positivity)

theorem T_pos : 0 < T := by unfold T; positivity

theorem T_sq : T ^ 2 ≤ 40 := by
  unfold T
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem forcing_bounds (x : ℝ) : |a1 x| ≤ 2 * T ∧ |a2 x| ≤ 3 * T ^ 2 := by
  have hT := T_pos
  have h₁ := abs_le.mp (Real.abs_cos_le_one (T * x))
  have h₂ := abs_le.mp (Real.abs_sin_le_one (T * x))
  have h₃ := abs_le.mp (Real.abs_cos_le_one (2 * T * x))
  have h₄ := abs_le.mp (Real.abs_sin_le_one (2 * T * x))
  unfold a1 a2
  refine ⟨?_, ?_⟩
  all_goals
    rw [abs_mul]
    simp only [abs_neg, abs_pow, abs_of_pos hT]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [abs_le]
    constructor <;> linarith

/-- The bound `120|w| + 320|w|²` of the second derivative of a tanh unit with weight `w`. -/
noncomputable def B2 (w : ℝ) : ℝ := 120 * |w| + 320 * |w| ^ 2

theorem unit_bound2 (w d x : ℝ) : |unit2 w d x| ≤ B2 w := by
  have hT := T_pos
  obtain ⟨h₁, h₂⟩ := forcing_bounds x
  obtain ⟨g₁, g₂⟩ := tanh_bounds (arg w d x)
  unfold unit2
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_pow]
  calc
    _ ≤ 2 * (|w| * (2 * T)) ^ 2 + 1 * (|w| * (3 * T ^ 2)) := by gcongr
    _ = (3 * |w| + 8 * |w| ^ 2) * T ^ 2 := by ring
    _ ≤ (3 * |w| + 8 * |w| ^ 2) * 40 := by gcongr; exact T_sq
    _ = B2 w := by unfold B2; ring

theorem periodic (w d : ℝ) : unit0 w d 0 = unit0 w d 1 ∧ unit1 w d 0 = unit1 w d 1 := by
  have hc : cos (2 * T) = 1 := by
    rw [two_mul, Real.cos_add]
    simp [T]
  have hs : sin (2 * T) = 0 := by
    rw [two_mul, Real.sin_add]
    simp [T]
  simp [unit0, unit1, arg, forcing, a1, hc, hs, show cos T = 1 by simp [T],
    show sin T = 0 by simp [T]]

theorem cont_second (w d : ℝ) : Continuous (unit2 w d) := by
  have ht : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun y => (Library.Numerics.Interval.Jets.hasDerivAt_tanh y).continuousAt
  unfold unit2 t2 t1 arg forcing a1 a2
  fun_prop

section Layer

variable {n : ℕ} (w d W : Fin n → ℝ)

/-- A layer of tanh units with weights `w`, biases `d`, and output weights `W`. -/
noncomputable def layer (f : ℝ → ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ∑ j, W j * f (w j) (d j) x

/-- `Σⱼ |Wⱼ| b(wⱼ)`. -/
noncomputable def bound (b : ℝ → ℝ) : ℝ := ∑ j, |W j| * b (w j)

/-- The channel `b + Σⱼ Wⱼ tanh(wⱼ a(x) + dⱼ)` as a complex function. -/
noncomputable def channel (b x : ℝ) : ℂ := ↑(b + layer w d W unit0 x)

theorem layer_deriv {f g : ℝ → ℝ → ℝ → ℝ} (x : ℝ)
    (hd : ∀ u v : ℝ, HasDerivAt (f u v) (g u v x) x) :
    HasDerivAt (layer w d W f) (layer w d W g x) x := by
  unfold layer
  exact HasDerivAt.fun_sum fun j _ => (hd _ _).const_mul _

theorem layer_periodic {f : ℝ → ℝ → ℝ → ℝ} (h : ∀ u v : ℝ, f u v 0 = f u v 1) :
    layer w d W f 0 = layer w d W f 1 := by simp only [layer, h]

theorem layer_bound {f : ℝ → ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    (h : ∀ u v : ℝ, ∀ x, |f u v x| ≤ c u) (x : ℝ) :
    |layer w d W f x| ≤ bound w W c := by
  unfold layer bound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ _ _) (abs_nonneg _)

theorem real_admissible {f g h : ℝ → ℝ} {B : ℝ}
    (d₁ : ∀ x, HasDerivAt f (g x) x) (d₂ : ∀ x, HasDerivAt g (h x) x)
    (hc : Continuous h) (hf : f 0 = f 1) (hg : g 0 = g 1) (hb : ∀ x, |h x| ≤ B) :
    Admissible 1 B (fun x => (f x : ℂ)) := by
  refine ⟨fun x => ↑(g x), fun x => ↑(h x), fun x => (d₁ x).ofReal_comp,
    fun x => (d₂ x).ofReal_comp, ?_, congrArg Complex.ofReal hf, congrArg Complex.ofReal hg, ?_⟩
  · exact (Complex.continuous_ofReal.comp hc).intervalIntegrable 0 1
  · intro x _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb x

/-- The channel belongs to the bridge's class with the bound `Σⱼ |Wⱼ| B2 wⱼ`. -/
theorem lifted_admissible (b : ℝ) :
    Admissible 1 (bound w W B2) (channel w d W b) := by
  have h₁ : ∀ x, HasDerivAt (fun y => b + layer w d W unit0 y) (layer w d W unit1 x) x :=
    fun x => (layer_deriv w d W (f := unit0) (g := unit1) x
      (fun u v => (unit_derivs u v x).1)).const_add b
  have h₂ : ∀ x, HasDerivAt (layer w d W unit1) (layer w d W unit2 x) x :=
    fun x => layer_deriv w d W x (fun u v => (unit_derivs u v x).2)
  refine real_admissible h₁ h₂ ?_ ?_ (layer_periodic w d W (fun u v => (periodic u v).2)) ?_
  · unfold layer
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (cont_second _ _)
  · exact congrArg (b + ·) (layer_periodic w d W (f := unit0) (fun u v => (periodic u v).1))
  · exact layer_bound w d W (fun u v x => unit_bound2 u v x)

end Layer

theorem Admissible.mono {L M M' : ℝ} {z : ℝ → ℂ} (h : Admissible L M z) (hM : M ≤ M') :
    Admissible L M' z := by
  obtain ⟨z', z'', h1, h2, hi, p0, p1, hb⟩ := h
  exact ⟨z', z'', h1, h2, hi, p0, p1, fun s hs => (hb s hs).trans hM⟩

/-! ### The field of the parameter words -/

/-- The exact value of word `i` of the parameter vector. -/
noncomputable def word (p : Array Float) (i : ℕ) : ℝ := value p[i]!.toBits

/-- Channel `c` of the lifted field:
`p[48 + c] + Σⱼ p[16 + 8c + j] tanh(p[j] a(x) + p[8 + j])`, with each word read as its exact
value. -/
noncomputable def field (p : Array Float) (c : ℕ) (x : ℝ) : ℝ :=
  word p (48 + c) +
    ∑ j : Fin 8, word p (16 + 8 * c + j) * Real.tanh (word p j * forcing x + word p (8 + j))

/-- The lifting estimate of `|field''|` for channel `c`: `Σⱼ |p[16 + 8c + j]| B2 (p[j])`. -/
noncomputable def m2Bound (p : Array Float) (c : ℕ) : ℝ :=
  ∑ j : Fin 8, |word p (16 + 8 * c + j)| * (120 * |word p j| + 320 * |word p j| ^ 2)

theorem field_channel (p : Array Float) (c : ℕ) :
    (fun x => (field p c x : ℂ)) =
      channel (fun j : Fin 8 => word p j) (fun j => word p (8 + j))
        (fun j => word p (16 + 8 * c + j)) (word p (48 + c)) := by
  funext x
  rfl

theorem m2Bound_eq (p : Array Float) (c : ℕ) :
    m2Bound p c = bound (fun j : Fin 8 => word p j) (fun j => word p (16 + 8 * c + j)) B2 := rfl

/-- **The channels of the lifted field are admissible.**  For every `M ≥ m2Bound p c`, channel `c`
is twice differentiable at every real point, periodic on `[0, 1]` with its slope, with a continuous
second derivative of modulus at most `M`. -/
theorem field_admissible (p : Array Float) (c : ℕ) {M : ℝ} (h : m2Bound p c ≤ M) :
    Admissible 1 M (fun x => (field p c x : ℂ)) := by
  rw [field_channel]
  exact Admissible.mono (lifted_admissible _ _ _ _) (by rw [← m2Bound_eq]; exact h)

theorem field_nonneg_bound (p : Array Float) (c : ℕ) : 0 ≤ m2Bound p c := by
  unfold m2Bound
  exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (by positivity)

/-! ### The forcing as a spectral sum -/

open Library.Numerics.Fourier.Spectral in
/-- The coefficients of the forcing: `1/4` at `±2`, `-i/2` at 1, `i/2` at -1, and 0 elsewhere. -/
noncomputable def forcingCoeff (k : ℤ) : ℂ :=
  if k = 2 ∨ k = -2 then 1 / 4 else if k = 1 then -(Complex.I / 2)
  else if k = -1 then Complex.I / 2 else 0

open Library.Numerics.Fourier.Spectral in
/-- The forcing is the real part of `Σ_{|k| ≤ 2} R_k ζ_k e^(2πikx)` for multipliers equal to 1 on
the modes and the coefficients `forcingCoeff`. -/
theorem forcing_modes (R : ℤ → ℂ) (hR : ∀ k ∈ Finset.Icc (-(2 : ℤ)) 2, R k = 1) (x : ℝ) :
    (spectralSum 1 2 R forcingCoeff 0 x).re = forcing x := by
  rw [(spectralSum_parts 1 2 R forcingCoeff 0 x).1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hm : ∀ k : ℤ, (mode 1 R forcingCoeff 0 x k).re =
      (R k * forcingCoeff k).re * Real.cos (2 * Real.pi * k / 1 * x) -
        (R k * forcingCoeff k).im * Real.sin (2 * Real.pi * k / 1 * x) := fun k =>
    (mode_parts 1 R forcingCoeff x k _ _ _ rfl rfl rfl).1
  simp only [hm]
  have r2 := hR (-2) (by decide)
  have r1 := hR (-1) (by decide)
  have r0 := hR 0 (by decide)
  have r1' := hR 1 (by decide)
  have r2' := hR 2 (by decide)
  norm_num [r2, r1, r0, r1', r2', forcingCoeff, forcing, T]
  rw [show 2 * (2 * Real.pi) * x = 2 * Real.pi * 2 * x by ring]
  ring

end Library.Numerics.Fourier.Lift
