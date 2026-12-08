module

public import Library.Numerics.Poisson.Network.Spec
public import Library.Numerics.Interval.Jets.RealProof
public import Library.Numerics.Poisson.Stability

@[expose] public section

/-!
The calculus of the network.  `net c w b d` has the derivative `netD1` and the second derivative
`netD2` at every real point, from `tanh' = 1 - tanh²` of the jet family (`hasDerivAt_tanh`), so it
is `Regular` on every `[0, L]` in the sense of the Poisson family.
-/

namespace Library.Numerics.Poisson.Network

open Library.Numerics.Poisson.Checker (cf)
open Library.Numerics.Interval.Jets (hasDerivAt_tanh)

/-- The first derivative of the network. -/
noncomputable def netD1 (c w b : Array Float) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range c.size, cf c j * ((1 - Real.tanh (cf w j * t + cf b j) ^ 2) * cf w j)

/-- The second derivative of the network. -/
noncomputable def netD2 (c w b : Array Float) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range c.size, cf c j *
    ((-(2 * Real.tanh (cf w j * t + cf b j) * ((1 - Real.tanh (cf w j * t + cf b j) ^ 2) *
      cf w j))) * cf w j)

theorem hasDerivAt_inner (w b t : ℝ) : HasDerivAt (fun s => w * s + b) w t := by
  simpa using ((hasDerivAt_id t).const_mul w).add_const b

theorem hasDerivAt_tanh_affine (w b t : ℝ) :
    HasDerivAt (fun s => Real.tanh (w * s + b)) ((1 - Real.tanh (w * t + b) ^ 2) * w) t := by
  have h1 := hasDerivAt_tanh (w * t + b)
  have h2 := hasDerivAt_inner w b t
  exact h1.comp t h2

theorem hasDerivAt_sech_affine (w b t : ℝ) :
    HasDerivAt (fun s => (1 - Real.tanh (w * s + b) ^ 2) * w)
      ((-(2 * Real.tanh (w * t + b) * ((1 - Real.tanh (w * t + b) ^ 2) * w))) * w) t := by
  have h := ((hasDerivAt_tanh_affine w b t).pow 2).const_sub 1
  have h2 := h.mul_const w
  convert h2 using 1
  push_cast
  ring

theorem net_hasDerivAt (c w b : Array Float) (d : Float) (t : ℝ) :
    HasDerivAt (net c w b d) (netD1 c w b t) t := by
  have hs : HasDerivAt
      (fun s => ∑ j ∈ Finset.range c.size, cf c j * Real.tanh (cf w j * s + cf b j))
      (netD1 c w b t) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_tanh_affine _ _ t).const_mul _
  exact hs.const_add (CodeLib.IEEE64.value d.toBits)

theorem netD1_hasDerivAt (c w b : Array Float) (t : ℝ) :
    HasDerivAt (netD1 c w b) (netD2 c w b t) t := by
  unfold netD1 netD2
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_sech_affine _ _ t).const_mul _

/-- The network is regular on every `[0, L]`. -/
theorem net_regular (L : ℝ) (c w b : Array Float) (d : Float) : Regular L (net c w b d) :=
  Regular.of_hasDerivAt (net_hasDerivAt c w b d) (netD1_hasDerivAt c w b)

end Library.Numerics.Poisson.Network
