module

public import Library.Numerics.Flow.Step
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
The steps of the flow enclosure joined over a horizon, over the reals.  A `Piece` holds the data
of one segment and of the knot at its start: the candidate, the matrix function `M`, the set `K`
with its bound, the radii, the bounds `m`, `g`, `d`, and `w`, and the matrices `L`, `C`, and `B`
with `δ`, `η`, and `μ`.  `Piece.Certified` states the `Certificate` of a piece and the test of its
bound.  `Piece.Joins` states the inequality of `knot_step` between a piece and the next: the next
`δ` is at least the bound that the step gives for the next `L`, the next `C`, and the next
candidate's value at 0.  `Piece.Inverts` states the facts of `B` at a knot that
`abs_le_of_left_inverse` takes.

`chain` is the model's form of the program's theorems.  Let the pieces `0, …, S − 1` be
certified, let each be joined to the next, and let the piece `S`, which holds the knot at the end
of the horizon, meet `Piece.Inverts`.  Let `x` be continuous on `[0, S h]` with a right derivative
within `w` of `F(x)` on each segment, and let `x(0) = p_0(0) + L_0 r + ζ` with `|r| ≤ ρ` and
`|C_0 ζ| ≤ δ_0`.  Then on each segment `k < S`, `x(k h + s) − p_k(s)` is at most `m_k` plus the
bound of the segment, and at each knot `k ≤ S`, `x(k h) − p_k(0) − L_k r` is at most `b_k`.  The
value `p_S(0)` of the last piece is the caller's center for the last knot.  The proof is an
induction on `k` of `|C_k (x(k h) − p_k(0) − L_k r)| ≤ δ_k` with `Certificate.step` applied to
`s ↦ x(k h + s)`.
-/

namespace Library.Numerics.Flow

open Set Matrix

/-- A right derivative of `f` at `a + s` is a right derivative of `t ↦ f (a + t)` at `s`. -/
theorem hasDerivWithinAt_shift {f : ℝ → ℝ} {f' a s : ℝ}
    (hf : HasDerivWithinAt f f' (Ici (a + s)) (a + s)) :
    HasDerivWithinAt (fun t => f (a + t)) f' (Ici s) s := by
  have hsh : HasDerivWithinAt (fun t : ℝ => a + t) 1 (Ici s) s :=
    ((hasDerivAt_id' s).const_add a).hasDerivWithinAt
  have hc := HasDerivWithinAt.comp (x := s) hf hsh fun t ht => by
    simp only [mem_Ici] at ht ⊢
    linarith
  simpa [Function.comp_def] using hc

/-- The data of one segment and of the knot at its start. -/
structure Piece (ι κ : Type*) where
  p : ℝ → ι → ℝ
  p' : ℝ → ι → ℝ
  M : ℝ → Matrix ι ι ℝ
  M' : ℝ → Matrix ι ι ℝ
  K : Set (Matrix ι ι ℝ)
  Abar : Matrix ι ι ℝ
  rad : ι → ℝ
  m : ι → ℝ
  g : ι → ℝ
  d : ι → ℝ
  w : ι → ℝ
  L : Matrix ι κ ℝ
  C : Matrix ι ι ℝ
  B : Matrix ι ι ℝ
  δ : ι → ℝ
  η : ℝ
  μ : ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The bound of order `J` of a piece's segment of length `h`. -/
noncomputable def Piece.G (q : Piece ι κ) (J : ℕ) (h : ℝ) : ι → ℝ :=
  bound q.Abar (q.g + q.d + q.w) (q.rad + q.m) J h

/-- The bound of the remainder at the start of a piece. -/
noncomputable def Piece.b (q : Piece ι κ) : ι → ℝ :=
  remainderBound q.B q.δ q.η q.μ

/-- The certificate of a piece and the test of its bound. -/
def Piece.Certified (F : (ι → ℝ) → ι → ℝ) (h : ℝ) (ρ : κ → ℝ) (J : ℕ) (q : Piece ι κ) : Prop :=
  Certificate F h q.p q.p' q.M q.M' q.K q.Abar q.rad q.m q.g q.d q.L q.C q.B ρ q.δ q.η q.μ ∧
    ∀ i, q.m i + q.G J h i < q.rad i

/-- The inequality of the knot between the piece `q` and the next piece `q'`. -/
def Piece.Joins (h : ℝ) (ρ : κ → ℝ) (J : ℕ) (q q' : Piece ι κ) : Prop :=
  ∀ i, q.δ i + ∑ j, |(q'.C * (q.M h * q.L - q'.L)) i j| * ρ j +
        ∑ l, |(q'.C * q.M h - q.C) i l| * q.b l +
      ∑ l, |q'.C i l| * (q.G J h l + |q.p h l - q'.p 0 l|) ≤ q'.δ i

/-- The facts of the approximate inverse at the knot of a piece: `η < 1` bounds the row sums of
`|1 − B C|`, and `μ` bounds the entries of `|B| δ`. -/
def Piece.Inverts (q : Piece ι κ) : Prop :=
  q.η < 1 ∧ (∀ i, ∑ k, |(1 - q.B * q.C) i k| ≤ q.η) ∧ ∀ i, ∑ k, |q.B i k| * q.δ k ≤ q.μ

theorem Piece.Certified.inverts {F : (ι → ℝ) → ι → ℝ} {h : ℝ} {ρ : κ → ℝ} {J : ℕ}
    {q : Piece ι κ} (hq : q.Certified F h ρ J) : q.Inverts :=
  ⟨hq.1.eta_lt, hq.1.row_le, hq.1.mu_le⟩

/-- **The enclosure over a horizon.**  Let the pieces `0, …, S − 1` be certified, let each be
joined to the next, and let the piece `S` meet `Piece.Inverts`.  Let `x` be continuous on
`[0, S h]` with a right derivative on `[0, S h)` that lies within `w_k` of `F(x)` on segment `k`,
and let `|C_0 (x(0) − p_0(0) − L_0 r)| ≤ δ_0` with `|r| ≤ ρ`.  Then for every `k < S`,
`|x(k h + s) − p_k(s)| ≤ m_k + G_k` at every `s ∈ [0, h]`, and for every `k ≤ S`,
`|x(k h) − p_k(0) − L_k r| ≤ b_k`, entry by entry. -/
theorem chain {F : (ι → ℝ) → ι → ℝ} {h : ℝ} {S J : ℕ} {ρ : κ → ℝ} {seg : ℕ → Piece ι κ}
    (hcert : ∀ k < S, (seg k).Certified F h ρ J)
    (hjoin : ∀ k < S, (seg k).Joins h ρ J (seg (k + 1))) (hlast : (seg S).Inverts)
    {x x' : ℝ → ι → ℝ} {r : κ → ℝ}
    (hxc : ∀ i, ContinuousOn (fun t => x t i) (Icc 0 (S * h)))
    (hxd : ∀ t ∈ Ico 0 (S * h), ∀ i, HasDerivWithinAt (fun τ => x τ i) (x' t i) (Ici t) t)
    (hw : ∀ k < S, ∀ t ∈ Ico (k * h) ((k + 1) * h), ∀ i, |x' t i - F (x t) i| ≤ (seg k).w i)
    (hr : ∀ j, |r j| ≤ ρ j)
    (h0 : ∀ i, |((seg 0).C *ᵥ (x 0 - (seg 0).p 0 - (seg 0).L *ᵥ r)) i| ≤ (seg 0).δ i) :
    (∀ k < S, ∀ s ∈ Icc 0 h, ∀ i,
        |x (k * h + s) i - (seg k).p s i| ≤ (seg k).m i + (seg k).G J h i) ∧
      ∀ k ≤ S, ∀ i, |(x (k * h) - (seg k).p 0 - (seg k).L *ᵥ r) i| ≤ (seg k).b i := by
  have loc : ∀ k < S,
      (∀ i, ContinuousOn (fun s => x (k * h + s) i) (Icc 0 h)) ∧
        (∀ s ∈ Ico 0 h, ∀ i,
          HasDerivWithinAt (fun t => x (k * h + t) i) (x' (k * h + s) i) (Ici s) s) ∧
        ∀ s ∈ Ico 0 h, ∀ i, |x' (k * h + s) i - F (x (k * h + s)) i| ≤ (seg k).w i := by
    intro k hk
    have hpos : 0 < h := (hcert k hk).1.pos
    have hkS : (k : ℝ) + 1 ≤ S := by exact_mod_cast Nat.succ_le_of_lt hk
    have hk0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hpos.le
    have hend : (k : ℝ) * h + h ≤ S * h := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkS) hpos.le]
    refine ⟨fun i => ?_, fun s hs i => ?_, fun s hs i => ?_⟩
    · have hsh : Continuous fun s : ℝ => (k : ℝ) * h + s := continuous_const.add continuous_id
      exact (hxc i).comp hsh.continuousOn fun s hs => ⟨add_nonneg hk0 hs.1, by linarith [hs.2]⟩
    · exact hasDerivWithinAt_shift
        (hxd (k * h + s) ⟨add_nonneg hk0 hs.1, by linarith [hs.2]⟩ i)
    · exact hw k hk (k * h + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ i
  have inv : ∀ k, k ≤ S →
      ∀ i, |((seg k).C *ᵥ (x (k * h) - (seg k).p 0 - (seg k).L *ᵥ r)) i| ≤ (seg k).δ i := by
    intro k
    induction k with
    | zero =>
      intro _ i
      simpa using h0 i
    | succ k ih =>
      intro hk i
      have hk' : k < S := Nat.lt_of_succ_le hk
      obtain ⟨hc, ht⟩ := hcert k hk'
      obtain ⟨l1, l2, l3⟩ := loc k hk'
      have hstep := (hc.step l1 l2 l3 hr (by simpa using ih hk'.le) ht).2.2
        (seg (k + 1)).L (seg (k + 1)).C ((seg (k + 1)).p 0) i
      have e : ((k + 1 : ℕ) : ℝ) * h = k * h + h := by
        push_cast
        ring
      rw [e]
      exact hstep.trans (hjoin k hk' i)
  refine ⟨fun k hk s hs i => ?_, fun k hk i => ?_⟩
  · obtain ⟨hc, ht⟩ := hcert k hk
    obtain ⟨l1, l2, l3⟩ := loc k hk
    exact (hc.step l1 l2 l3 hr (by simpa using inv k hk.le) ht).1 s hs i
  · have hi : (seg k).Inverts := by
      rcases hk.lt_or_eq with hlt | rfl
      · exact (hcert k hlt).inverts
      · exact hlast
    exact abs_le_of_left_inverse hi.1 hi.2.1 (inv k hk) hi.2.2 i

end Library.Numerics.Flow
