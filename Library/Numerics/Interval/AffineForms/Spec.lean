module

public import Library.Numerics.Interval.AffineForms.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec

@[expose] public section

/-!
The real specification of affine forms.  A form over `p` variables with center `c`, coefficients
`gᵢ`, and residual radius `r` represents a real function `f` of the variables on the box of
half-widths `h` when `|f t - (c + Σᵢ gᵢ tᵢ)| ≤ r` at every point `t` with `|tᵢ| ≤ hᵢ`
(`Represents`).  This is the affine form `c + Σᵢ gᵢ tᵢ + e`, with bounded variables `tᵢ` and a
residual `e` with `|e| ≤ r`.  A vector of forms in the arrays of `Program.lean` represents a
vector of functions coordinate by coordinate (`RepresentsVec`), and the affine map `W x + b` acts on
the functions pointwise (`affineImage`).  The quantities below the validity predicates state how far
an accepted result of `formAffine` or `formRange` may lie from the exact operation on its input.
-/

namespace Library.Numerics.Interval.AffineForms

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open scoped Matrix

/-- `f` lies within `r` of the form `c + Σᵢ gᵢ tᵢ` at every point `t` of the box `|tᵢ| ≤ hᵢ`. -/
def Represents {p : ℕ} (h : Fin p → ℝ) (c : ℝ) (g : Fin p → ℝ) (r : ℝ)
    (f : (Fin p → ℝ) → ℝ) : Prop :=
  ∀ t : Fin p → ℝ, (∀ i, |t i| ≤ h i) → |f t - (c + ∑ i, g i * t i)| ≤ r

/-- The coefficient of variable `i` in form `k` of `n` forms: element `i n + k` of `g`. -/
noncomputable def coef (n p : ℕ) (g : Array Float) (k : Fin n) (i : Fin p) : ℝ :=
  value g[i.val * n + k.val]!.toBits

/-- The `n` forms of the arrays `c`, `g`, and `r` over the half-widths `h` represent the functions
`F k`. -/
def RepresentsVec (c g r h : Array Float) (n p : ℕ) (F : Fin n → (Fin p → ℝ) → ℝ) : Prop :=
  ∀ k, Represents (vec p h) (vec n c k) (coef n p g k) (vec n r k) (F k)

/-- The functions `t ↦ W F(t) + b`. -/
noncomputable def affineImage (W b : Array Float) (m n : ℕ) {p : ℕ}
    (F : Fin n → (Fin p → ℝ) → ℝ) : Fin m → (Fin p → ℝ) → ℝ :=
  fun j t => ∑ k, mat m n W j k * F k t + vec m b j

/-- Valid forms: `n + p < 2^29`, `c` and `r` of `n` elements, `g` of `p n`, and `h` of `p`, all
finite, with residual radii and half-widths at least 0. -/
def ValidForms (c g r h : Array Float) (n p : ℕ) : Prop :=
  n + p < 2 ^ 29 ∧ c.size = n ∧ g.size = p * n ∧ r.size = n ∧ h.size = p ∧
    (∀ k < n, Finite c[k]!.toBits ∧ Finite r[k]!.toBits ∧ 0 ≤ value r[k]!.toBits) ∧
    (∀ e < p * n, Finite g[e]!.toBits) ∧ ∀ i < p, Finite h[i]!.toBits ∧ 0 ≤ value h[i]!.toBits

/-- Valid input of `formAffine`: `m < 2^29`, `W` of `m n` finite elements, `b` of `m` finite
elements, and valid forms. -/
def ValidFormAffine (W b c g r h : Array Float) (m n p : ℕ) : Prop :=
  m < 2 ^ 29 ∧ W.size = m * n ∧ b.size = m ∧ (∀ k < m * n, Finite W[k]!.toBits) ∧
    (∀ j < m, Finite b[j]!.toBits) ∧ ValidForms c g r h n p

/-! ### The exact operation and the bound of its rounding -/

/-- The exact center `Σₖ Wⱼₖ cₖ + bⱼ` of output `j`. -/
noncomputable def centerOf (W b c : Array Float) (m n : ℕ) (j : Fin m) : ℝ :=
  ∑ k, mat m n W j k * vec n c k + vec m b j

/-- The exact coefficient `Σₖ Wⱼₖ gₖᵢ` of variable `i` in output `j`. -/
noncomputable def coefOf (W g : Array Float) (m n p : ℕ) (j : Fin m) (i : Fin p) : ℝ :=
  ∑ k, mat m n W j k * coef n p g k i

/-- The exact propagated residual `Σₖ |Wⱼₖ| rₖ` of output `j`. -/
noncomputable def propagated (W r : Array Float) (m n : ℕ) (j : Fin m) : ℝ :=
  ∑ k, |mat m n W j k| * vec n r k

/-- The distance `(n + 1) ((Σₖ |Wⱼₖ| |cₖ| + |bⱼ|) 2^-49 + 2^-1071)` of the interval affine map at
the centers. -/
noncomputable def centerDist (W b c : Array Float) (m n : ℕ) (j : Fin m) : ℝ :=
  (n + 1) * ((∑ k, |mat m n W j k| * |vec n c k| + |vec m b j|) / 2 ^ 49 + 1 / 2 ^ 1071)

/-- The distance `(n + 1) (Σₖ |Wⱼₖ| |gₖᵢ| 2^-49 + 2^-1071)` of the interval affine map at the
coefficients of variable `i`. -/
noncomputable def coefDist (W g : Array Float) (m n p : ℕ) (j : Fin m) (i : Fin p) : ℝ :=
  (n + 1) * ((∑ k, |mat m n W j k| * |coef n p g k i|) / 2 ^ 49 + 1 / 2 ^ 1071)

/-- An upper bound of the residual radius of output `j` before its own upward rounding: the
propagated residual, plus three times the center's distance, plus three times each coefficient's
distance times the variable's half-width.  The program bounds the distance of the new center from
every point of the center's interval, which is at most the interval's width, twice `centerDist`,
and the upward rounding of that bound stays below three times `centerDist`; the same holds for each
coefficient. -/
noncomputable def budget (W b c g r h : Array Float) (m n p : ℕ) (j : Fin m) : ℝ :=
  propagated W r m n j + 3 * centerDist W b c m n j +
    ∑ i, 3 * coefDist W g m n p j i * vec p h i

/-- The radius `Σᵢ |gⱼᵢ| hᵢ + rⱼ` of form `j` of `m` forms, the largest distance of the form's
values from its center on the box. -/
noncomputable def radius (g r h : Array Float) (m p : ℕ) (j : Fin m) : ℝ :=
  ∑ i, |coef m p g j i| * vec p h i + vec m r j

/-- The distance `(p + 2) ((|cⱼ| + ρⱼ) 2^-49 + 2^-1071)` of the ends of `formRange` from
`cⱼ - ρⱼ` and `cⱼ + ρⱼ`: `p + 1` upward roundings of the radius map and one outward rounding of
the center minus or plus the radius. -/
noncomputable def rangeDist (c g r h : Array Float) (m p : ℕ) (j : Fin m) : ℝ :=
  (p + 2) * ((|vec m c j| + radius g r h m p j) / 2 ^ 49 + 1 / 2 ^ 1071)

/-! ### The specifications of the exports -/

/-- What `formAffine` returns on `W`, `b`, and the forms `c`, `g`, `r` over `h`: status 0, 1, or 3,
with 3 exactly for invalid input and empty arrays unless 0.  An accepted result has `m` finite
centers, `p m` finite coefficients, and `m` finite residual radii at least 0, and its forms
represent `t ↦ W F(t) + b` whenever the input forms represent `F`.  Its centers and coefficients lie
within `centerDist` and `coefDist` of the exact ones, and its residual radii are at most
`budget (1 + 2^-20) + 2^-1042`, the bound of `N ≤ 2^29` upward roundings of a sum of `N = n + 1 + p`
nonnegative products in the interval matrix-vector map.  Valid input whose magnitudes and budgets
are at most `2^897` is accepted: below this bound no interval operation of the computation leaves
the range in which the interval maps and the offsets are accepted. -/
def FormAffineSpec (W b c g r h : Array Float) (m n p : ℕ) (out : FormVec) : Prop :=
  (out.status = 0 ∨ out.status = 1 ∨ out.status = 3) ∧
    (out.status = 3 ↔ ¬ValidFormAffine W b c g r h m n p) ∧
    (out.status ≠ 0 → out.c = #[] ∧ out.g = #[] ∧ out.r = #[]) ∧
    (out.status = 0 →
      ValidFormAffine W b c g r h m n p ∧ out.c.size = m ∧ out.g.size = p * m ∧ out.r.size = m ∧
        (∀ j < m, Finite out.c[j]!.toBits ∧ Finite out.r[j]!.toBits ∧
          0 ≤ value out.r[j]!.toBits) ∧
        (∀ e < p * m, Finite out.g[e]!.toBits) ∧
        (∀ F, RepresentsVec c g r h n p F →
          RepresentsVec out.c out.g out.r h m p (affineImage W b m n F)) ∧
        ∀ j : Fin m,
          |vec m out.c j - centerOf W b c m n j| ≤ centerDist W b c m n j ∧
          (∀ i : Fin p, |coef m p out.g j i - coefOf W g m n p j i| ≤ coefDist W g m n p j i) ∧
          vec m out.r j ≤ budget W b c g r h m n p j * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 1042) ∧
    (ValidFormAffine W b c g r h m n p →
      (∀ j : Fin m, ∑ k, |mat m n W j k| * |vec n c k| + |vec m b j| ≤ 2 ^ 897 ∧
        (∀ i : Fin p, ∑ k, |mat m n W j k| * |coef n p g k i| ≤ 2 ^ 897) ∧
        budget W b c g r h m n p j ≤ 2 ^ 897) →
      out.status = 0)

/-- What `formRange` returns on the `m` forms `c`, `g`, `r` over `h`: status 0, 1, or 3, with 3
exactly for invalid forms and empty arrays unless 0.  An accepted result has `m` finite ends in
order, interval `j` contains `F j t` at every point `t` of the box whenever the forms represent
`F`, and its ends lie within `rangeDist` of `cⱼ - ρⱼ` and `cⱼ + ρⱼ` for the radius `ρⱼ`.  Valid
forms with `|cⱼ| + ρⱼ ≤ 2^897` are accepted. -/
def FormRangeSpec (c g r h : Array Float) (m p : ℕ) (out : IntervalVec) : Prop :=
  (out.status = 0 ∨ out.status = 1 ∨ out.status = 3) ∧
    (out.status = 3 ↔ ¬ValidForms c g r h m p) ∧
    (out.status ≠ 0 → out.lo = #[] ∧ out.hi = #[]) ∧
    (out.status = 0 →
      ValidForms c g r h m p ∧ out.lo.size = m ∧ out.hi.size = m ∧
        (∀ j < m, Finite out.lo[j]!.toBits ∧ Finite out.hi[j]!.toBits) ∧
        (∀ F, RepresentsVec c g r h m p F → ∀ t : Fin p → ℝ, (∀ i, |t i| ≤ vec p h i) →
          ∀ j, vec m out.lo j ≤ F j t ∧ F j t ≤ vec m out.hi j) ∧
        ∀ j : Fin m, vec m out.lo j ≤ vec m out.hi j ∧
          |vec m out.lo j - (vec m c j - radius g r h m p j)| ≤ rangeDist c g r h m p j ∧
          |vec m out.hi j - (vec m c j + radius g r h m p j)| ≤ rangeDist c g r h m p j) ∧
    (ValidForms c g r h m p → (∀ j : Fin m, |vec m c j| + radius g r h m p j ≤ 2 ^ 897) →
      out.status = 0)

end Library.Numerics.Interval.AffineForms
