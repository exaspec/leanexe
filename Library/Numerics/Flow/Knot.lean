module

public import Library.Numerics.Flow.Series
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
One knot of the flow enclosure, over the reals.  The set of states at a knot is the set of the
`e = L r + ζ` with `|r| ≤ ρ` and `|C ζ| ≤ δ`, entry by entry, for matrices `L` and `C`.  The
remainder `ζ` enters through its image under `C`, so a step maps the inequalities and needs no
inverse of a matrix.

`abs_le_of_left_inverse` recovers a bound of `ζ` from the bound of `C ζ`.  For a matrix `B` with
the row sums of `|1 − B C|` at most `η < 1`, `|ζ| ≤ |B| δ + η/(1 − η) μ`, where `μ` bounds the
entries of `|B| δ`: the identity `ζ = B (C ζ) + (1 − B C) ζ` bounds the largest entry of `|ζ|` by
`μ + η` times that entry.

`knot_image` bounds the error in a linear observation of the state, such as the position
minus a constant velocity times the physical time.  The stored coefficients of the observation
may differ from the exact matrix product.

`knot_step` maps the inequalities through a segment.  When the next difference is `Mh e + q` with
`|q| ≤ gq`, its remainder against `L' r` has
`|C' (Mh e + q − L' r)| ≤ δ + |C' (Mh L − L')| ρ + |C' Mh − C| ζb + |C'| gq`, where `ζb` bounds
`|ζ|`.  The matrices `L'` and `C'` are free.  With `L'` near `Mh L` and `C'` near `C Mh⁻¹` the
second and third terms have the size of the rounding errors.
-/

namespace Library.Numerics.Flow

open Matrix

variable {ι κ : Type*} [Fintype ι]

/-- **A bound from an approximate left inverse.**  Let the row sums of `|1 − B C|` be at most
`η < 1`, let `|C ζ| ≤ δ` entry by entry, and let `μ` bound the entries of `|B| δ`.  Then
`|ζ| ≤ |B| δ + η/(1 − η) μ` entry by entry. -/
theorem abs_le_of_left_inverse [DecidableEq ι] {B C : Matrix ι ι ℝ} {ζ δ : ι → ℝ} {η μ : ℝ}
    (hη : η < 1) (hrow : ∀ i, ∑ k, |(1 - B * C) i k| ≤ η) (hδ : ∀ i, |(C *ᵥ ζ) i| ≤ δ i)
    (hμ : ∀ i, ∑ k, |B i k| * δ k ≤ μ) (i : ι) :
    |ζ i| ≤ ∑ k, |B i k| * δ k + η / (1 - η) * μ := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun j => |ζ j|
  have hη0 : 0 ≤ η := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans (hrow i)
  have key : ∀ j, |ζ j| ≤ ∑ k, |B j k| * δ k + η * |ζ i₀| := by
    intro j
    have hsplit : ζ j = (B *ᵥ (C *ᵥ ζ)) j + ((1 - B * C) *ᵥ ζ) j := by
      rw [mulVec_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply]
      ring
    have h1 : |(B *ᵥ (C *ᵥ ζ)) j| ≤ ∑ k, |B j k| * δ k := abs_mulVec_le_of_le B hδ j
    have h2 : |((1 - B * C) *ᵥ ζ) j| ≤ η * |ζ i₀| := by
      refine (abs_mulVec_le_of_le (1 - B * C) (b := fun _ => |ζ i₀|) hi₀ j).trans ?_
      show ∑ k, |(1 - B * C) j k| * |ζ i₀| ≤ η * |ζ i₀|
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hrow j) (abs_nonneg _)
    calc |ζ j| = |(B *ᵥ (C *ᵥ ζ)) j + ((1 - B * C) *ᵥ ζ) j| := congrArg abs hsplit
      _ ≤ |(B *ᵥ (C *ᵥ ζ)) j| + |((1 - B * C) *ᵥ ζ) j| := abs_add_le _ _
      _ ≤ ∑ k, |B j k| * δ k + η * |ζ i₀| := add_le_add h1 h2
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hmax : |ζ i₀| ≤ μ / (1 - η) := by
    rw [le_div_iff₀ hpos]
    linarith [key i₀, hμ i₀]
  calc |ζ i| ≤ ∑ k, |B i k| * δ k + η * |ζ i₀| := key i
    _ ≤ ∑ k, |B i k| * δ k + η * (μ / (1 - η)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax hη0)
    _ = ∑ k, |B i k| * δ k + η / (1 - η) * μ := by ring

/-- Project the knot by `D`, using `P` for the stored coefficients of the projected parameters.
Bounding `D B` and the difference `D L − P` after multiplication preserves cancellation. -/
theorem knot_image {α : Type*} [Fintype κ] [DecidableEq ι] (D : Matrix α ι ℝ)
    (P : Matrix α κ ℝ) (B : Matrix ι ι ℝ) {C : Matrix ι ι ℝ} {L : Matrix ι κ ℝ}
    {r ρ : κ → ℝ} {e δ ζb : ι → ℝ} (hr : ∀ j, |r j| ≤ ρ j)
    (hδ : ∀ i, |(C *ᵥ (e - L *ᵥ r)) i| ≤ δ i)
    (hζ : ∀ i, |(e - L *ᵥ r) i| ≤ ζb i) (i : α) :
    |(D *ᵥ e - P *ᵥ r) i| ≤
      (∑ k, |(D * B) i k| * δ k) + (∑ k, |D i k| * ∑ l, |(1 - B * C) k l| * ζb l) +
        ∑ j, |(D * L - P) i j| * ρ j := by
  have hid : D *ᵥ e - P *ᵥ r =
      (D * B) *ᵥ (C *ᵥ (e - L *ᵥ r)) + D *ᵥ ((1 - B * C) *ᵥ (e - L *ᵥ r)) +
        (D * L - P) *ᵥ r := by
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]
    abel
  rw [hid, Pi.add_apply, Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_mulVec_le_of_le _ hr i))
  exact (abs_add_le _ _).trans (add_le_add (abs_mulVec_le_of_le _ hδ i)
    (abs_mulVec_le_of_le D (abs_mulVec_le_of_le _ hζ) i))

/-- **The step of a knot.**  Let `|r| ≤ ρ`, let the remainder `e − L r` have
`|C (e − L r)| ≤ δ` and `|e − L r| ≤ ζb`, and let `|q| ≤ gq`, entry by entry.  Then for every
`L'` and `C'` the remainder of `Mh e + q` against `L' r` has
`|C' (Mh e + q − L' r)| ≤ δ + |C' (Mh L − L')| ρ + |C' Mh − C| ζb + |C'| gq`. -/
theorem knot_step [Fintype κ] {L L' : Matrix ι κ ℝ} {C C' Mh : Matrix ι ι ℝ} {r ρ : κ → ℝ}
    {e q δ ζb gq : ι → ℝ} (hr : ∀ j, |r j| ≤ ρ j) (hδ : ∀ i, |(C *ᵥ (e - L *ᵥ r)) i| ≤ δ i)
    (hζ : ∀ i, |(e - L *ᵥ r) i| ≤ ζb i) (hq : ∀ i, |q i| ≤ gq i) (i : ι) :
    |(C' *ᵥ (Mh *ᵥ e + q - L' *ᵥ r)) i| ≤
      δ i + ∑ j, |(C' * (Mh * L - L')) i j| * ρ j + ∑ k, |(C' * Mh - C) i k| * ζb k +
        ∑ k, |C' i k| * gq k := by
  have hid : C' *ᵥ (Mh *ᵥ e + q - L' *ᵥ r) =
      C *ᵥ (e - L *ᵥ r) + (C' * (Mh * L - L')) *ᵥ r + (C' * Mh - C) *ᵥ (e - L *ᵥ r) +
        C' *ᵥ q := by
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub, mulVec_add]
    abel
  have h1 := abs_le.mp (hδ i)
  have h2 := abs_le.mp (abs_mulVec_le_of_le (C' * (Mh * L - L')) hr i)
  have h3 := abs_le.mp (abs_mulVec_le_of_le (C' * Mh - C) hζ i)
  have h4 := abs_le.mp (abs_mulVec_le_of_le C' hq i)
  rw [hid]
  simp only [Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end Library.Numerics.Flow
