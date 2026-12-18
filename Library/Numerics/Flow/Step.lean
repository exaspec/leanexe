module

public import Library.Numerics.Flow.Segment
public import Library.Numerics.Flow.Knot

@[expose] public section

/-!
One step of the flow enclosure, over the reals: a segment and the knot at its end.  The set of
states at the start of the segment is the set of the `p(0) + L r + ζ` with `|r| ≤ ρ` and
`|C ζ| ≤ δ`, entry by entry.  `Certificate` collects the facts of the segment that mention no
solution: those of the candidate, of `M`, and of the field on the tube, the test `η < 1` of the
approximate inverse `B` of `C`, and the bounds `m` and `g` for every state of the set.

`Certificate.step` applies to every `x` starting in the set that solves the inclusion while in
the tube, when `m + bound Abar (g + d + w) (rad + m) J h` lies below `rad`.
On the segment `x − p` is at most that sum.  The remainder `x(0) − p(0) − L r` is at most
`remainderBound B δ η μ`.  For every `L'`, `C'`, and `c'`, the remainder of `x(h) − c'` against
`L' r` has the bound of `knot_step` under `C'`, with the segment's bound and the jump `p(h) − c'`
as the vector `gq`.  With `c'` the next candidate's value at 0, the last claim is the first
hypothesis of the next step.
-/

namespace Library.Numerics.Flow

open Set Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The bound `|B| δ + η/(1 − η) μ` of the remainder at a knot. -/
noncomputable def remainderBound (B : Matrix ι ι ℝ) (δ : ι → ℝ) (η μ : ℝ) (i : ι) : ℝ :=
  ∑ k, |B i k| * δ k + η / (1 - η) * μ

/-- The facts of one segment of length `h` that hold of every solution from the set of the states
`p(0) + L r + ζ` with `|r| ≤ ρ` and `|C ζ| ≤ δ`.  The fields of the candidate `p`, of `M`, and of
the sets `K s` are those of `Segment`.  `η < 1` bounds the row sums of `|1 − B C|`, `μ` bounds the
entries of `|B| δ`, and `m` and `g` bound `M(s) e` and `(A M(s) − M'(s)) e` for every `e = L r + ζ`
of the set and every `A ∈ K s`. -/
structure Certificate (F : (ι → ℝ) → ι → ℝ) (h : ℝ) (p p' : ℝ → ι → ℝ)
    (M M' : ℝ → Matrix ι ι ℝ) (K : ℝ → Set (Matrix ι ι ℝ)) (Abar : Matrix ι ι ℝ)
    (rad m g d : ι → ℝ) (L : Matrix ι κ ℝ) (C B : Matrix ι ι ℝ) (ρ : κ → ℝ) (δ : ι → ℝ)
    (η μ : ℝ) : Prop where
  pos : 0 < h
  rad_nonneg : ∀ i, 0 ≤ rad i
  p_cont : ∀ i, ContinuousOn (fun t => p t i) (Icc 0 h)
  p_deriv : ∀ s ∈ Ico 0 h, ∀ i, HasDerivWithinAt (fun t => p t i) (p' s i) (Ici s) s
  residual : ∀ s ∈ Ico 0 h, ∀ i, |p' s i - F (p s) i| ≤ d i
  M_zero : M 0 = 1
  M_cont : ∀ i k, ContinuousOn (fun t => M t i k) (Icc 0 h)
  M_deriv : ∀ s ∈ Ico 0 h, ∀ i k, HasDerivWithinAt (fun t => M t i k) (M' s i k) (Ici s) s
  jacobian : ∀ s ∈ Ico 0 h, ∀ y, InTube rad (p s) y → ∃ A ∈ K s, F y - F (p s) = A *ᵥ (y - p s)
  jacobian_le : ∀ s ∈ Ico 0 h, ∀ A ∈ K s, ∀ i k, |A i k| ≤ Abar i k
  eta_lt : η < 1
  row_le : ∀ i, ∑ k, |(1 - B * C) i k| ≤ η
  mu_le : ∀ i, ∑ k, |B i k| * δ k ≤ μ
  image_le : ∀ r ζ, (∀ j, |r j| ≤ ρ j) → (∀ i, |(C *ᵥ ζ) i| ≤ δ i) →
    ∀ s ∈ Icc 0 h, ∀ i, |(M s *ᵥ (L *ᵥ r + ζ)) i| ≤ m i
  linear_le : ∀ r ζ, (∀ j, |r j| ≤ ρ j) → (∀ i, |(C *ᵥ ζ) i| ≤ δ i) →
    ∀ s ∈ Ico 0 h, ∀ A ∈ K s, ∀ i,
      |(A *ᵥ (M s *ᵥ (L *ᵥ r + ζ))) i - (M' s *ᵥ (L *ᵥ r + ζ)) i| ≤ g i

/-- **One step.**  Let `x` be continuous on `[0, h]` with a right derivative on `[0, h)`.
Assume `w ≥ 0` and `|x' − F(x)| ≤ w` whenever `x` lies in the tube.  Let
`x(0) = p(0) + L r + ζ` with `|r| ≤ ρ` and `|C ζ| ≤ δ`, and let
`m + bound Abar (g + d + w) (rad + m) J h` lie below `rad` in every component.  Then `x − p` is at
most that sum on `[0, h]`, `|ζ| ≤ remainderBound B δ η μ`, and for every `L'`, `C'`, and `c'`,
`|C' (x(h) − c' − L' r)|` is at most
`δ + |C' (M(h) L − L')| ρ + |C' M(h) − C| remainderBound B δ η μ + |C'| (bound … h + |p(h) − c'|)`. -/
theorem Certificate.step {F : (ι → ℝ) → ι → ℝ} {h : ℝ} {p p' : ℝ → ι → ℝ}
    {M M' : ℝ → Matrix ι ι ℝ} {K : ℝ → Set (Matrix ι ι ℝ)} {Abar : Matrix ι ι ℝ}
    {rad m g d : ι → ℝ} {L : Matrix ι κ ℝ} {C B : Matrix ι ι ℝ} {ρ : κ → ℝ} {δ : ι → ℝ}
    {η μ : ℝ} (c : Certificate F h p p' M M' K Abar rad m g d L C B ρ δ η μ)
    {x x' : ℝ → ι → ℝ} {w : ι → ℝ} {r : κ → ℝ} {J : ℕ}
    (hxc : ∀ i, ContinuousOn (fun t => x t i) (Icc 0 h))
    (hxd : ∀ s ∈ Ico 0 h, ∀ i, HasDerivWithinAt (fun t => x t i) (x' s i) (Ici s) s)
    (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ s ∈ Ico 0 h, InTube rad (p s) (x s) → ∀ i, |x' s i - F (x s) i| ≤ w i)
    (hr : ∀ j, |r j| ≤ ρ j)
    (h0 : ∀ i, |(C *ᵥ (x 0 - p 0 - L *ᵥ r)) i| ≤ δ i)
    (hE : ∀ i, m i + bound Abar (g + d + w) (rad + m) J h i < rad i) :
    (∀ s ∈ Icc 0 h, ∀ i, |x s i - p s i| ≤ m i + bound Abar (g + d + w) (rad + m) J h i) ∧
      (∀ i, |(x 0 - p 0 - L *ᵥ r) i| ≤ remainderBound B δ η μ i) ∧
      ∀ (L' : Matrix ι κ ℝ) (C' : Matrix ι ι ℝ) (c' : ι → ℝ) (i : ι),
        |(C' *ᵥ (x h - c' - L' *ᵥ r)) i| ≤
          δ i + ∑ j, |(C' * (M h * L - L')) i j| * ρ j +
              ∑ k, |(C' * M h - C) i k| * remainderBound B δ η μ k +
            ∑ k, |C' i k| * (bound Abar (g + d + w) (rad + m) J h k + |p h k - c' k|) := by
  have he : x 0 - p 0 = L *ᵥ r + (x 0 - p 0 - L *ᵥ r) := by abel
  have S : Segment F h x x' p p' M M' K Abar rad m g d w :=
    { pos := c.pos
      rad_nonneg := c.rad_nonneg
      x_cont := hxc
      x_deriv := hxd
      w_nonneg := hw0
      disturbance := hw
      p_cont := c.p_cont
      p_deriv := c.p_deriv
      residual := c.residual
      M_zero := c.M_zero
      M_cont := c.M_cont
      M_deriv := c.M_deriv
      jacobian := c.jacobian
      jacobian_le := c.jacobian_le
      image_le := by
        rw [he]
        exact c.image_le r _ hr h0
      linear_le := by
        rw [he]
        exact c.linear_le r _ hr h0 }
  have hS := S.enclosure hE
  have hζ : ∀ i, |(x 0 - p 0 - L *ᵥ r) i| ≤ remainderBound B δ η μ i := fun i =>
    abs_le_of_left_inverse c.eta_lt c.row_le h0 c.mu_le i
  refine ⟨fun s hs i => (hS s hs i).2, hζ, fun L' C' c' i => ?_⟩
  have hq : ∀ k, |(x h - p h - M h *ᵥ (x 0 - p 0) + (p h - c')) k| ≤
      bound Abar (g + d + w) (rad + m) J h k + |p h k - c' k| := by
    intro k
    show |x h k - p h k - (M h *ᵥ (x 0 - p 0)) k + (p h k - c' k)| ≤ _
    exact (abs_add_le _ _).trans (add_le_add (hS h ⟨c.pos.le, le_rfl⟩ k).1 le_rfl)
  have hk := knot_step (L' := L') (C' := C') (Mh := M h) hr h0 hζ hq i
  have hvec : M h *ᵥ (x 0 - p 0) + (x h - p h - M h *ᵥ (x 0 - p 0) + (p h - c')) - L' *ᵥ r =
      x h - c' - L' *ᵥ r := by abel
  rw [hvec] at hk
  exact hk

end Library.Numerics.Flow
