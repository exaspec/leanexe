module

public import Library.Numerics.Polynomial.Spec

@[expose] public section

/-!
The specification of the positivity check.  `patchVal c nx ny k s r` is the field of patch `k` at
the local point `(s, r)`: the polynomial `Σᵢ Σⱼ cᵢⱼ sⁱ rʲ` whose coefficients are the values of the
binary64 words `c[k nx ny + i ny + j]`.  `Valid` is the input predicate, and `CheckClaim` the claim
about a result: its status, the lower bound of the field over every patch for status 0, and a point
of a patch at which the field lies below the threshold for status 3.
-/

namespace Library.Numerics.Positivity

open CodeLib.IEEE64 (value Finite)

/-- The field of patch `k` at the local point `(s, r)`. -/
noncomputable def patchVal (c : Array Float) (nx ny k : ℕ) (s r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range nx, ∑ j ∈ Finset.range ny,
    value c[k * (nx * ny) + i * ny + j]!.toBits * s ^ i * r ^ j

/-- The number of patches. -/
def patches (c : Array Float) (nx ny : UInt64) : ℕ := c.size / (nx.toNat * ny.toNat)

/-- The input predicate: `0 < nx, ny ≤ 2^16`, a nonempty `c` whose length is a multiple of
`nx ny`, finite coefficients, finite `hx, hy > 0`, `0 < K ≤ 2^16`, and a finite threshold `δ`. -/
def Valid (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float) : Prop :=
  0 < nx.toNat ∧ nx.toNat ≤ 2 ^ 16 ∧ 0 < ny.toNat ∧ ny.toNat ≤ 2 ^ 16 ∧ 0 < c.size ∧
    c.size % (nx.toNat * ny.toNat) = 0 ∧ (∀ x ∈ c, Finite x.toBits) ∧ Finite hx.toBits ∧
    0 < value hx.toBits ∧ Finite hy.toBits ∧ 0 < value hy.toBits ∧ 0 < K.toNat ∧
    K.toNat ≤ 2 ^ 16 ∧ Finite δ.toBits

/-- The claim about a result `(status, L, k, s, r)` of the check on the patches `c` of `nx ny`
coefficients on `[0, hx] × [0, hy]`, `K` cells to a side, and the threshold `δ`.  The status is
0, 1, 2, or 3, and 1 exactly when the input fails `Valid`.  With status 0, `L` is finite, at
least `δ`, and at most the field at every point of every patch.  With status 3, `(s, r)` is a
point of patch `k`, one of the patches, at which the field lies below `δ`.  Status 2 claims
nothing beyond a valid input. -/
def CheckClaim (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float)
    (y : UInt64 × Float × UInt64 × Float × Float) : Prop :=
  (y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 ∨ y.1 = 3) ∧
    (y.1 = 1 ↔ ¬Valid c nx ny hx hy K δ) ∧
    (y.1 = 0 → Finite y.2.1.toBits ∧ value δ.toBits ≤ value y.2.1.toBits ∧
      ∀ k < patches c nx ny, ∀ s ∈ Set.Icc 0 (value hx.toBits),
        ∀ r ∈ Set.Icc 0 (value hy.toBits),
          value y.2.1.toBits ≤ patchVal c nx.toNat ny.toNat k s r) ∧
    (y.1 = 3 → y.2.2.1.toNat < patches c nx ny ∧ Finite y.2.2.2.1.toBits ∧
      Finite y.2.2.2.2.toBits ∧ value y.2.2.2.1.toBits ∈ Set.Icc 0 (value hx.toBits) ∧
      value y.2.2.2.2.toBits ∈ Set.Icc 0 (value hy.toBits) ∧
      patchVal c nx.toNat ny.toNat y.2.2.1.toNat (value y.2.2.2.1.toBits)
        (value y.2.2.2.2.toBits) < value δ.toBits)

end Library.Numerics.Positivity
