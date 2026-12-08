module

public import Library.Numerics.Poisson.Network.Accept
public import Library.Numerics.Poisson.Example
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
The checker on two networks, each evaluated by the kernel on the mesh of eighths of `[0, 1]`.

The first is a fit of the solution `x (1 - x)` of `-u'' = 2` with zero boundary values: a
network of three neurons whose coefficients, weights, and biases are multiples of `2^-10` and
whose constant `d` is a multiple of `2^-20`.  The kernel finds status 0 at the tolerance `1/8`
(`fit_accepted`), and `poissonNetCheck_sound` with the uniqueness of the solution bounds the
network's distance from every solution, `x (1 - x)` among them, by the reported bound, at most
`1/8`, at every point of `[0, 1]` (`fit_certified`).

The second is `tanh(16 t) - tanh(16 t)`, two equal neurons of opposite sign, for the zero problem.
The network is the zero function and solves the problem exactly (`cancel_exact`), but each neuron's
second-derivative interval is as wide as the cell's enclosure of `256 tanh''(16 t)`, and the jets
add the two intervals, whose widths add although the neurons cancel.  The kernel finds status 2
at the tolerance `2^-10` (`cancel_refused`), so the reported bound exceeds the tolerance although
the error is 0.

The kernel evaluates `Float.toUInt64`, which `expm1` uses to reduce its argument, through Lean's
float model, which clamps the integer with `BitVec.ofNatClamp`; the body of that definition is
visible to a module file only with `import all Init.Data.BitVec.BasicAux`.
-/

namespace Library.Numerics.Poisson.Network

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)
open Library.Numerics.Poisson.Checker (cf)
open Library.Numerics.Interval (one_value zero_lit_value)

set_option exponentiation.threshold 4096

/-- The coefficients `c` of the fit of `x (1 - x)`. -/
def fitC : Array Float := #[-1.8896484375, -0.7138671875, 1.0595703125]

/-- The weights `w` of the fit. -/
def fitW : Array Float := #[2.830078125, 1.8271484375, 1.732421875]

/-- The biases `b` of the fit. -/
def fitB : Array Float := #[2.517578125, -2.287109375, 0.6796875]

/-- The constant `d` of the fit, `565848 / 2^20`. -/
def fitD : Float := 0.5396347045898438

/-- The mesh of eighths of `[0, 1]`. -/
def eighths : Array Float := #[0.0, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875, 1.0]

/-- The checker accepts the fit of `x (1 - x)` on eighths at the tolerance `1/8`. -/
theorem fit_accepted :
    (poissonNetCheck #[2.0] fitC fitW fitB eighths fitD 1.0 0.0 0.0 0.125).status = 0 := by
  decide +kernel

theorem poly_two : (poly #[2.0]).eval = fun _ => (2 : ℝ) := by
  funext t
  simp [poly, Library.Numerics.Poisson.Checker.two_value.2]

/-- **A known solution.**  For every solution `u` of `-u'' = 2` on `(0, 1)` with zero boundary
values, the fit lies within the reported bound of `u` at every point of `[0, 1]`; `x (1 - x)` is
such a solution; and the bound is at most `1/8`. -/
theorem fit_certified :
    (∀ u, Solves 1 (fun _ => 2) 0 0 u → ∀ t ∈ Icc (0 : ℝ) 1,
      |net fitC fitW fitB fitD t - u t| ≤
        value (poissonNetCheck #[2.0] fitC fitW fitB eighths fitD 1.0 0.0 0.0 0.125).bound.toBits) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |net fitC fitW fitB fitD t - t * (1 - t)| ≤
      value (poissonNetCheck #[2.0] fitC fitW fitB eighths fitD 1.0 0.0 0.0 0.125).bound.toBits) ∧
    value (poissonNetCheck #[2.0] fitC fitW fitB eighths fitD 1.0 0.0 0.0 0.125).bound.toBits ≤
      value (0.125 : Float).toBits := by
  have hs := poissonNetCheck_sound (a := #[2.0]) (c := fitC) (w := fitW) (b := fitB) (x := eighths)
    (d := fitD) (L := 1.0) (g₀ := 0.0) (g₁ := 0.0) (tol := 0.125) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨-, -, hb, htol, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, u, hu, huniq, hbd⟩ := hb (Or.inl fit_accepted)
  simp only [one_value.2, zero_lit_value.2, poly_two] at hu huniq hbd
  have all : ∀ u', Solves 1 (fun _ => 2) 0 0 u' → ∀ t ∈ Icc (0 : ℝ) 1,
      |net fitC fitW fitB fitD t - u' t| ≤
        value (poissonNetCheck #[2.0] fitC fitW fitB eighths fitD 1.0 0.0 0.0 0.125).bound.toBits :=
    fun u' hu' t ht => by rw [huniq u' hu' ht]; exact hbd t ht
  exact ⟨all, all _ Library.Numerics.Poisson.example_solves, htol fit_accepted⟩

/-- The checker reports status 2 for the cancelling pair on eighths at the tolerance `2^-10`. -/
theorem cancel_refused :
    (poissonNetCheck #[] #[1.0, -1.0] #[16.0, 16.0] #[0.0, 0.0] eighths 0.0 1.0 0.0 0.0
      0.0009765625).status = 2 := by
  decide +kernel

theorem cancel_zero (t : ℝ) : net #[1.0, -1.0] #[16.0, 16.0] #[0.0, 0.0] 0.0 t = 0 := by
  have h1 : cf #[1.0, -1.0] 0 = 1 := by
    rw [Library.Numerics.Poisson.Network.cf_of_lt (by decide)]; exact one_value.2
  have h2 : cf #[1.0, -1.0] 1 = -1 := by
    rw [Library.Numerics.Poisson.Network.cf_of_lt (by decide)]
    exact Library.Numerics.Interval.Jets.neg_one_lit.2
  have hw : cf #[16.0, 16.0] 1 = cf #[16.0, 16.0] 0 := by
    rw [cf_of_lt (by decide), cf_of_lt (by decide)]; rfl
  have hb : cf #[0.0, 0.0] 1 = cf #[0.0, 0.0] 0 := by
    rw [cf_of_lt (by decide), cf_of_lt (by decide)]; rfl
  simp only [net, zero_lit_value.2, List.size_toArray, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, h1, h2, hw, hb]
  ring

/-- **The overestimation of the jets.**  The cancelling pair is the zero function, which solves the
zero problem exactly, and every solution equals it on `[0, 1]`; the checker reports status 2, a
bound above the tolerance `2^-10`, on the mesh of eighths. -/
theorem cancel_exact :
    (∀ t, net #[1.0, -1.0] #[16.0, 16.0] #[0.0, 0.0] 0.0 t = 0) ∧
    Solves 1 (fun _ => 0) 0 0 (net #[1.0, -1.0] #[16.0, 16.0] #[0.0, 0.0] 0.0) ∧
    value (0.0009765625 : Float).toBits <
      value (poissonNetCheck #[] #[1.0, -1.0] #[16.0, 16.0] #[0.0, 0.0] eighths 0.0 1.0 0.0 0.0
        0.0009765625).bound.toBits := by
  have hz : net #[1.0, -1.0] #[16.0, 16.0] #[0.0, 0.0] 0.0 = fun _ => 0 := funext cancel_zero
  have hs := poissonNetCheck_sound (a := #[]) (c := #[1.0, -1.0]) (w := #[16.0, 16.0])
    (b := #[0.0, 0.0]) (x := eighths) (d := 0.0) (L := 1.0) (g₀ := 0.0) (g₁ := 0.0)
    (tol := 0.0009765625) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨cancel_zero, ?_, hs.2.2.2.2.1 cancel_refused⟩
  rw [hz]
  refine ⟨Regular.of_hasDerivAt (f' := fun _ => 0) (f'' := fun _ => 0)
    (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _), fun x _ => ?_, rfl, rfl⟩
  simp

end Library.Numerics.Poisson.Network
