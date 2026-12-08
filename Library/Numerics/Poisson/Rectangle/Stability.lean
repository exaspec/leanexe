module

public import Library.Numerics.Poisson.Stability
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
The stability bound of the Poisson equation on a rectangle, after Appendix G.1, equation (55), of
Hsiang, George, and Anandkumar, "Function-Space Certification for Neural Operators",
arXiv:2611.09038v1.  Functions of two variables are curried, `u x y`.  `Regular2 Lx Ly u` states
continuity on the closed rectangle `[0, Lx] × [0, Ly]` and, on each line through the open
rectangle, sections `x ↦ u x y` and `y ↦ u x y` that are twice differentiable on the open interval;
`laplacian u x y` is the sum of the sections' second derivatives.  `Solves2 Lx Ly a g u` states
`-Δu = a` in the open rectangle and `u = g` on its boundary.

The maximum principle (`nonneg_of_laplacian_nonpos`) needs only these sections: at an interior
minimum of `w - η (x² + y²)` each section has a local minimum, where its second derivative is
nonnegative (`deriv2_nonneg_of_isLocalMin`, from Mathlib's second-derivative test), which
contradicts a Laplacian at most `-4η`.  The barrier `x (Lx - x) / 2`, or `y (Ly - y) / 2` after an
exchange of the coordinates, then bounds `|v - u|` by `δ + ε min(x (Lx - x), y (Ly - y)) / 2`
(`poisson2_barrier`) and by `δ + min(Lx, Ly)² ε / 8` (`poisson2_stability`).
-/

namespace Library.Numerics.Poisson.Rectangle

open Set Filter Topology

/-- `(x, y)` lies on an edge of the rectangle `[0, Lx] × [0, Ly]`. -/
def OnBoundary (Lx Ly x y : ℝ) : Prop := x = 0 ∨ x = Lx ∨ y = 0 ∨ y = Ly

/-- The Laplacian from the second derivatives of the sections `x ↦ u x y` and `y ↦ u x y`. -/
noncomputable def laplacian (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (deriv fun s => u s y) x + deriv (deriv fun t => u x t) y

/-- `u` is continuous on `[0, Lx] × [0, Ly]`, and its sections through the open rectangle are twice
differentiable on the open intervals.  `deriv` is 0 where a function has no derivative, so the
second derivatives of `laplacian` are the classical ones only together with the four clauses of
differentiability. -/
structure Regular2 (Lx Ly : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 Lx ×ˢ Icc 0 Ly)
  dx : ∀ y ∈ Ioo 0 Ly, DifferentiableOn ℝ (fun s => u s y) (Ioo 0 Lx)
  dxx : ∀ y ∈ Ioo 0 Ly, DifferentiableOn ℝ (deriv fun s => u s y) (Ioo 0 Lx)
  dy : ∀ x ∈ Ioo 0 Lx, DifferentiableOn ℝ (fun t => u x t) (Ioo 0 Ly)
  dyy : ∀ x ∈ Ioo 0 Lx, DifferentiableOn ℝ (deriv fun t => u x t) (Ioo 0 Ly)

/-- `u` solves `-Δu = a` in `(0, Lx) × (0, Ly)` with `u = g` on the boundary. -/
structure Solves2 (Lx Ly : ℝ) (a g : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  regular : Regular2 Lx Ly u
  equation : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, -laplacian u x y = a x y
  boundary : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, OnBoundary Lx Ly x y → u x y = g x y

theorem Regular2.hasDerivAt_x {Lx Ly : ℝ} {u : ℝ → ℝ → ℝ} (h : Regular2 Lx Ly u) {x y : ℝ}
    (hx : x ∈ Ioo 0 Lx) (hy : y ∈ Ioo 0 Ly) :
    HasDerivAt (fun s => u s y) (deriv (fun s => u s y) x) x :=
  ((h.dx y hy).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

theorem Regular2.hasDerivAt_xx {Lx Ly : ℝ} {u : ℝ → ℝ → ℝ} (h : Regular2 Lx Ly u) {x y : ℝ}
    (hx : x ∈ Ioo 0 Lx) (hy : y ∈ Ioo 0 Ly) :
    HasDerivAt (deriv fun s => u s y) (deriv (deriv fun s => u s y) x) x :=
  ((h.dxx y hy).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

theorem Regular2.hasDerivAt_y {Lx Ly : ℝ} {u : ℝ → ℝ → ℝ} (h : Regular2 Lx Ly u) {x y : ℝ}
    (hx : x ∈ Ioo 0 Lx) (hy : y ∈ Ioo 0 Ly) :
    HasDerivAt (fun t => u x t) (deriv (fun t => u x t) y) y :=
  ((h.dy x hx).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt

theorem Regular2.hasDerivAt_yy {Lx Ly : ℝ} {u : ℝ → ℝ → ℝ} (h : Regular2 Lx Ly u) {x y : ℝ}
    (hx : x ∈ Ioo 0 Lx) (hy : y ∈ Ioo 0 Ly) :
    HasDerivAt (deriv fun t => u x t) (deriv (deriv fun t => u x t) y) y :=
  ((h.dyy x hx).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt

/-! ### The maximum principle -/

/-- At a local minimum of a function continuous there, the second derivative is nonnegative:
were it negative, Mathlib's second-derivative test would make the point also a local maximum, so
the function would be constant near it and its second derivative 0. -/
theorem deriv2_nonneg_of_isLocalMin {f : ℝ → ℝ} {c : ℝ} (h : IsLocalMin f c)
    (hc : ContinuousAt f c) : 0 ≤ deriv (deriv f) c := by
  by_contra hneg
  have hlt := lt_of_not_ge hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hlt h.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 c] fun _ => f c := by
    filter_upwards [h, hmax] with x h1 h2
    exact le_antisymm h2 h1
  have hd : deriv f =ᶠ[𝓝 c] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq]
    simp
  rw [hd.deriv_eq] at hlt
  simp at hlt

/-- The second derivative of `f - η (s² + k)` at `x` from derivatives of `f` on an open set. -/
theorem deriv2_sub_sq {f f' : ℝ → ℝ} {f'' : ℝ} {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U)
    (h1 : ∀ s ∈ U, HasDerivAt f (f' s) s) (h2 : HasDerivAt f' f'' x) (η k : ℝ) :
    deriv (deriv fun s => f s - η * (s ^ 2 + k)) x = f'' - 2 * η := by
  have hq : ∀ s, HasDerivAt (fun s : ℝ => η * (s ^ 2 + k)) (η * (2 * s)) s := by
    intro s
    have := ((hasDerivAt_pow 2 s).add_const k).const_mul η
    convert this using 1
    simp
  have he : deriv (fun s => f s - η * (s ^ 2 + k)) =ᶠ[𝓝 x] fun s => f' s - η * (2 * s) := by
    filter_upwards [hU.mem_nhds hx] with s hs
    exact ((h1 s hs).sub (hq s)).deriv
  rw [he.deriv_eq]
  have h3 := h2.fun_sub ((hasDerivAt_id' x).const_mul (2 * η))
  rw [show (fun s => f' s - η * (2 * s)) = fun s => f' s - 2 * η * s from
    funext fun s => by ring, h3.deriv]
  ring

/-- **The maximum principle on the rectangle.**  A function continuous on `[0, Lx] × [0, Ly]`
whose sections have derivatives `wx`, `wxx` and `wy`, `wyy` in the open rectangle, with
`wxx + wyy ≤ 0` there, and which is nonnegative on the boundary, is nonnegative on the closed
rectangle. -/
theorem nonneg_of_laplacian_nonpos {Lx Ly : ℝ} {w wx wxx wy wyy : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc 0 Lx ×ˢ Icc 0 Ly))
    (hx1 : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, HasDerivAt (fun s => w s y) (wx x y) x)
    (hx2 : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, HasDerivAt (fun s => wx s y) (wxx x y) x)
    (hy1 : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, HasDerivAt (fun t => w x t) (wy x y) y)
    (hy2 : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, HasDerivAt (fun t => wy x t) (wyy x y) y)
    (hn : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, wxx x y + wyy x y ≤ 0)
    (hb : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, OnBoundary Lx Ly x y → 0 ≤ w x y) :
    ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, 0 ≤ w x y := by
  intro x hx y hy
  have key : ∀ η > 0, -(η * (Lx ^ 2 + Ly ^ 2)) ≤ w x y := by
    intro η hη
    let F : ℝ × ℝ → ℝ := fun p => w p.1 p.2 - η * (p.1 ^ 2 + p.2 ^ 2)
    have hF : ContinuousOn F (Icc 0 Lx ×ˢ Icc 0 Ly) :=
      hc.sub ((continuous_const.mul ((continuous_fst.pow 2).add
        (continuous_snd.pow 2))).continuousOn)
    obtain ⟨p, hpR, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ⟨(x, y), hx, hy⟩ hF
    have hpb : OnBoundary Lx Ly p.1 p.2 := by
      by_contra hnb
      have hp1 : p.1 ∈ Ioo 0 Lx := ⟨lt_of_le_of_ne hpR.1.1 fun h => hnb (Or.inl h.symm),
        lt_of_le_of_ne hpR.1.2 fun h => hnb (Or.inr (Or.inl h))⟩
      have hp2 : p.2 ∈ Ioo 0 Ly := ⟨lt_of_le_of_ne hpR.2.1 fun h => hnb (Or.inr (Or.inr
        (Or.inl h.symm))), lt_of_le_of_ne hpR.2.2 fun h => hnb (Or.inr (Or.inr (Or.inr h)))⟩
      have hlx : IsLocalMin (fun s => w s p.2 - η * (s ^ 2 + p.2 ^ 2)) p.1 := by
        filter_upwards [Ioo_mem_nhds hp1.1 hp1.2] with s hs
        exact hmin (show (s, p.2) ∈ Icc 0 Lx ×ˢ Icc 0 Ly from ⟨⟨hs.1.le, hs.2.le⟩, hpR.2⟩)
      have hly : IsLocalMin (fun t => w p.1 t - η * (t ^ 2 + p.1 ^ 2)) p.2 := by
        filter_upwards [Ioo_mem_nhds hp2.1 hp2.2] with t ht
        have : F p ≤ F (p.1, t) :=
          hmin (show (p.1, t) ∈ Icc 0 Lx ×ˢ Icc 0 Ly from ⟨hpR.1, ⟨ht.1.le, ht.2.le⟩⟩)
        simp only [F] at this
        linarith
      have cx : ContinuousAt (fun s => w s p.2 - η * (s ^ 2 + p.2 ^ 2)) p.1 :=
        (hx1 _ hp1 _ hp2).continuousAt.sub (by fun_prop)
      have cy : ContinuousAt (fun t => w p.1 t - η * (t ^ 2 + p.1 ^ 2)) p.2 :=
        (hy1 _ hp1 _ hp2).continuousAt.sub (by fun_prop)
      have dx := deriv2_nonneg_of_isLocalMin hlx cx
      have dy := deriv2_nonneg_of_isLocalMin hly cy
      rw [deriv2_sub_sq isOpen_Ioo hp1 (fun s hs => hx1 s hs p.2 hp2) (hx2 _ hp1 _ hp2)] at dx
      rw [deriv2_sub_sq isOpen_Ioo hp2 (fun t ht => hy1 p.1 hp1 t ht) (hy2 _ hp1 _ hp2)] at dy
      have := hn _ hp1 _ hp2
      linarith
    have hwp := hb p.1 hpR.1 p.2 hpR.2 hpb
    have hq : p.1 ^ 2 + p.2 ^ 2 ≤ Lx ^ 2 + Ly ^ 2 := by
      have := hpR.1; have := hpR.2
      nlinarith [hpR.1.1, hpR.1.2, hpR.2.1, hpR.2.2]
    have hFp : F p ≤ F (x, y) := hmin (show (x, y) ∈ Icc 0 Lx ×ˢ Icc 0 Ly from ⟨hx, hy⟩)
    simp only [F] at hFp
    nlinarith [sq_nonneg x, sq_nonneg y]
  by_contra hneg
  have hw : w x y < 0 := lt_of_not_ge hneg
  set Q := Lx ^ 2 + Ly ^ 2
  have hQ : 0 ≤ Q := by positivity
  have h := key (-(w x y) / (2 * (Q + 1))) (div_pos (by linarith) (by positivity))
  have e : -(-(w x y) / (2 * (Q + 1)) * Q) = w x y * (Q / (2 * (Q + 1))) := by
    field_simp
  rw [e] at h
  have hlt : Q / (2 * (Q + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-! ### The exchange of the coordinates -/

/-- `u` with its arguments exchanged. -/
def swap (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x y => u y x

theorem laplacian_swap (u : ℝ → ℝ → ℝ) (x y : ℝ) : laplacian (swap u) x y = laplacian u y x := by
  unfold laplacian swap
  ring

theorem onBoundary_swap {Lx Ly x y : ℝ} : OnBoundary Ly Lx x y ↔ OnBoundary Lx Ly y x := by
  unfold OnBoundary
  tauto

theorem Regular2.swap {Lx Ly : ℝ} {u : ℝ → ℝ → ℝ} (h : Regular2 Lx Ly u) :
    Regular2 Ly Lx (Rectangle.swap u) := by
  refine ⟨?_, h.dy, h.dyy, h.dx, h.dxx⟩
  have := h.continuousOn.comp continuous_swap.continuousOn
    (fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 Ly ×ˢ Icc 0 Lx) =>
      (⟨hp.2, hp.1⟩ : Prod.swap p ∈ Icc 0 Lx ×ˢ Icc 0 Ly))
  exact this

theorem Solves2.swap {Lx Ly : ℝ} {a g u : ℝ → ℝ → ℝ} (h : Solves2 Lx Ly a g u) :
    Solves2 Ly Lx (Rectangle.swap a) (Rectangle.swap g) (Rectangle.swap u) :=
  ⟨h.regular.swap, fun x hx y hy => by rw [laplacian_swap]; exact h.equation y hy x hx,
    fun x hx y hy hb => h.boundary y hy x hx (onBoundary_swap.mp hb)⟩

/-! ### The barriers -/

/-- The bound of the barrier `x (Lx - x) / 2` for `ε ≥ 0`. -/
theorem poisson2_barrier_x {Lx Ly ε δ : ℝ} {a g u v : ℝ → ℝ → ℝ}
    (hu : Solves2 Lx Ly a g u) (hv : Regular2 Lx Ly v)
    (hr : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, |-laplacian v x y - a x y| ≤ ε)
    (hb : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, OnBoundary Lx Ly x y → |v x y - g x y| ≤ δ)
    (he : 0 ≤ ε) :
    ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, |v x y - u x y| ≤ δ + ε * (x * (Lx - x) / 2) := by
  have side : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly,
      0 ≤ δ + ε * (x * (Lx - x) / 2) + σ * (v x y - u x y) := by
    intro σ hσ
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hu' := hu.regular
    refine nonneg_of_laplacian_nonpos
      (wx := fun x y => ε * ((Lx - 2 * x) / 2) +
        σ * (deriv (fun s => v s y) x - deriv (fun s => u s y) x))
      (wxx := fun x y => -ε + σ * (deriv (deriv fun s => v s y) x -
        deriv (deriv fun s => u s y) x))
      (wy := fun x y => σ * (deriv (fun t => v x t) y - deriv (fun t => u x t) y))
      (wyy := fun x y => σ * (deriv (deriv fun t => v x t) y - deriv (deriv fun t => u x t) y))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (continuousOn_const.add ((continuous_const.mul ((continuous_fst.mul
        (continuous_const.sub continuous_fst)).div_const 2)).continuousOn)).add
        (continuousOn_const.mul (hv.continuousOn.sub hu'.continuousOn))
    · intro x hx y hy
      have h := ((hasDerivAt_const x δ).add (hasDerivAt_barrier Lx ε x)).add
        (((hv.hasDerivAt_x hx hy).sub (hu'.hasDerivAt_x hx hy)).const_mul σ)
      convert h using 1
      ring
    · intro x hx y hy
      exact (hasDerivAt_barrier_deriv Lx ε x).add
        (((hv.hasDerivAt_xx hx hy).sub (hu'.hasDerivAt_xx hx hy)).const_mul σ)
    · intro x hx y hy
      have h := (hasDerivAt_const y (δ + ε * (x * (Lx - x) / 2))).add
        (((hv.hasDerivAt_y hx hy).sub (hu'.hasDerivAt_y hx hy)).const_mul σ)
      convert h using 1
      ring
    · intro x hx y hy
      exact ((hv.hasDerivAt_yy hx hy).sub (hu'.hasDerivAt_yy hx hy)).const_mul σ
    · intro x hx y hy
      have hue := hu.equation x hx y hy
      have hry := hr x hx y hy
      unfold laplacian at hue hry
      have eB : -(deriv (deriv fun s => v s y) x + deriv (deriv fun t => v x t) y) - a x y =
          -(deriv (deriv fun s => v s y) x - deriv (deriv fun s => u s y) x +
            (deriv (deriv fun t => v x t) y - deriv (deriv fun t => u x t) y)) := by
        linarith
      have hm : σ * (deriv (deriv fun s => v s y) x - deriv (deriv fun s => u s y) x +
          (deriv (deriv fun t => v x t) y - deriv (deriv fun t => u x t) y)) ≤
          |σ| * |-(deriv (deriv fun s => v s y) x + deriv (deriv fun t => v x t) y) - a x y| := by
        rw [eB, abs_neg, ← abs_mul]
        exact le_abs_self _
      rw [hσ', one_mul] at hm
      show -ε + σ * (deriv (deriv fun s => v s y) x - deriv (deriv fun s => u s y) x) +
        σ * (deriv (deriv fun t => v x t) y - deriv (deriv fun t => u x t) y) ≤ 0
      nlinarith
    · intro x hx y hy hxy
      have hg := hu.boundary x hx y hy hxy
      have hvb := hb x hx y hy hxy
      have h := neg_abs_le (σ * (v x y - g x y))
      rw [abs_mul, hσ', one_mul] at h
      have hφ : 0 ≤ ε * (x * (Lx - x) / 2) :=
        mul_nonneg he (by nlinarith [hx.1, hx.2])
      rw [hg]
      linarith
  intro x hx y hy
  have hp := side 1 (Or.inl rfl) x hx y hy
  have hm := side (-1) (Or.inr rfl) x hx y hy
  rw [abs_le]
  constructor <;> linarith

/-- **The barrier bound on the rectangle.**  When `u` solves `-Δu = a` in `(0, Lx) × (0, Ly)` with
`u = g` on the boundary, and `v` is regular with `|-Δv - a| ≤ ε` in the open rectangle and
`|v - g| ≤ δ` on the boundary, then `|v - u| ≤ δ + ε min(x (Lx - x) / 2, y (Ly - y) / 2)` on the
closed rectangle. -/
theorem poisson2_barrier {Lx Ly ε δ : ℝ} {a g u v : ℝ → ℝ → ℝ}
    (hu : Solves2 Lx Ly a g u) (hv : Regular2 Lx Ly v)
    (hr : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, |-laplacian v x y - a x y| ≤ ε)
    (hb : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, OnBoundary Lx Ly x y → |v x y - g x y| ≤ δ) :
    ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly,
      |v x y - u x y| ≤ δ + ε * min (x * (Lx - x) / 2) (y * (Ly - y) / 2) := by
  intro x hx y hy
  by_cases hpos : 0 < Lx ∧ 0 < Ly
  · have he : 0 ≤ ε := (abs_nonneg _).trans
      (hr (Lx / 2) ⟨by linarith, by linarith⟩ (Ly / 2) ⟨by linarith, by linarith⟩)
    have bx := poisson2_barrier_x hu hv hr hb he x hx y hy
    have by' := poisson2_barrier_x hu.swap hv.swap
      (fun s hs t ht => by rw [laplacian_swap]; exact hr t ht s hs)
      (fun s hs t ht hst => hb t ht s hs (onBoundary_swap.mp hst)) he y hy x hx
    simp only [swap] at by'
    rw [mul_min_of_nonneg _ _ he]
    rcases min_choice (ε * (x * (Lx - x) / 2)) (ε * (y * (Ly - y) / 2)) with h | h <;>
      rw [h] <;> assumption
  · have hbd : OnBoundary Lx Ly x y := by
      by_contra hnb
      apply hpos
      unfold OnBoundary at hnb
      push Not at hnb
      exact ⟨lt_of_le_of_ne (hx.1.trans hx.2) (fun h => hnb.2.1 (by
          have := hx.1; have := hx.2; linarith [h.symm ▸ hx.2])),
        lt_of_le_of_ne (hy.1.trans hy.2) (fun h => hnb.2.2.2 (by
          have := hy.1; have := hy.2; linarith [h.symm ▸ hy.2]))⟩
    have hz : min (x * (Lx - x) / 2) (y * (Ly - y) / 2) = 0 := by
      have h1 : 0 ≤ x * (Lx - x) / 2 := by nlinarith [hx.1, hx.2]
      have h2 : 0 ≤ y * (Ly - y) / 2 := by nlinarith [hy.1, hy.2]
      rcases hbd with h | h | h | h
      · subst h; simp [h2]
      · subst h; simp [h2]
      · subst h; simp [h1]
      · subst h; simp [h1]
    rw [hz, mul_zero, add_zero, hu.boundary x hx y hy hbd]
    exact hb x hx y hy hbd

/-- **Equation (55) of Appendix G.1.**  Under the hypotheses of `poisson2_barrier`,
`|v - u| ≤ δ + min(Lx, Ly)² ε / 8` at every point of the closed rectangle. -/
theorem poisson2_stability {Lx Ly ε δ : ℝ} {a g u v : ℝ → ℝ → ℝ}
    (hu : Solves2 Lx Ly a g u) (hv : Regular2 Lx Ly v)
    (hr : ∀ x ∈ Ioo 0 Lx, ∀ y ∈ Ioo 0 Ly, |-laplacian v x y - a x y| ≤ ε)
    (hb : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, OnBoundary Lx Ly x y → |v x y - g x y| ≤ δ) :
    ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, |v x y - u x y| ≤ δ + min Lx Ly ^ 2 / 8 * ε := by
  intro x hx y hy
  refine (poisson2_barrier hu hv hr hb x hx y hy).trans ?_
  have hLx : 0 ≤ Lx := hx.1.trans hx.2
  have hLy : 0 ≤ Ly := hy.1.trans hy.2
  have hA : x * (Lx - x) / 2 ≤ Lx ^ 2 / 8 := by nlinarith [sq_nonneg (Lx - 2 * x)]
  have hB : y * (Ly - y) / 2 ≤ Ly ^ 2 / 8 := by nlinarith [sq_nonneg (Ly - 2 * y)]
  have hA0 : 0 ≤ x * (Lx - x) / 2 := by nlinarith [hx.1, hx.2]
  have hB0 : 0 ≤ y * (Ly - y) / 2 := by nlinarith [hy.1, hy.2]
  have hm : min (x * (Lx - x) / 2) (y * (Ly - y) / 2) ≤ min Lx Ly ^ 2 / 8 := by
    rcases le_total Lx Ly with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans hA
    · rw [min_eq_right h]; exact (min_le_right _ _).trans hB
  by_cases hpos : 0 < Lx ∧ 0 < Ly
  · have he : 0 ≤ ε := (abs_nonneg _).trans
      (hr (Lx / 2) ⟨by linarith, by linarith⟩ (Ly / 2) ⟨by linarith, by linarith⟩)
    nlinarith
  · have h0 : min Lx Ly = 0 := by
      rcases not_and_or.mp hpos with h | h
      · have : Lx = 0 := le_antisymm (not_lt.mp h) hLx
        rw [this, min_eq_left hLy]
      · have : Ly = 0 := le_antisymm (not_lt.mp h) hLy
        rw [this, min_eq_right hLx]
    have hmn : min (x * (Lx - x) / 2) (y * (Ly - y) / 2) = 0 :=
      le_antisymm (by rw [h0] at hm; simpa using hm) (le_min hA0 hB0)
    rw [hmn, h0]
    simp

/-- At most one function solves the Dirichlet problem on the rectangle. -/
theorem poisson2_unique {Lx Ly : ℝ} {a g u w : ℝ → ℝ → ℝ} (hu : Solves2 Lx Ly a g u)
    (hw : Solves2 Lx Ly a g w) : ∀ x ∈ Icc 0 Lx, ∀ y ∈ Icc 0 Ly, w x y = u x y := by
  intro x hx y hy
  have h := poisson2_stability (ε := 0) (δ := 0) hu hw.regular
    (fun s hs t ht => by rw [← hw.equation s hs t ht]; simp)
    (fun s hs t ht hst => by rw [hw.boundary s hs t ht hst]; simp) x hx y hy
  simpa [sub_eq_zero] using h

end Library.Numerics.Poisson.Rectangle
