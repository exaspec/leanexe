module

public import Library.Numerics.Integration.Simpson.Compiled
public import Library.Numerics.Integration.Simpson.Poly
public import Library.Numerics.Integration.Simpson.Accept
public import Verified.Master

@[expose] public section

/-!
The master theorems of Simpson's rule: the exports `integrateSimpson` and `simpsonPolynomial` of
the compiled module return without a trap, within their allocation bounds, results that meet
`SimpsonSpec` and `PolySimpsonSpec`.
-/

namespace Library.Numerics.Integration.Simpson

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.Polynomial
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

set_option exponentiation.threshold 4096

theorem integrateSimpson_export :
    ({ name := "integrateSimpson", funcIdx := 36 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem simpsonPolynomial_export :
    ({ name := "simpsonPolynomial", funcIdx := 42 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-! ### Allocation -/

theorem toNat_toUInt64_le (n : ℕ) : n.toUInt64.toNat ≤ n := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_le _ _

theorem integratePanels_bound_le (x : Array Float × Array Float × Array Float × Float × Float) :
    compiled.integratePanels.bound x ≤ 16 * x.2.1.size + 112 := by
  obtain ⟨xs, flo, fhi, a, b⟩ := x
  have := toNat_toUInt64_le flo.size
  rw [compiled.integratePanels.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq] <;> omega

theorem integrateSimpson_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
      Float × Float) :
    compiled.integrateSimpson.bound x ≤ 32 * x.2.2.2.1.size + 224 := by
  obtain ⟨xs, vlo, vhi, mlo, mhi, d4, a, b⟩ := x
  rw [compiled.integrateSimpson.bound_eq]
  split_ifs
  · have hp := integratePanels_bound_le (xs,
      LeanExe.build mlo.size.toUInt64 fun i => (cellValue vlo[i.toNat]! vhi[i.toNat]! mlo[i.toNat]!
        mhi[i.toNat]! vlo[(i + 1).toNat]! vhi[(i + 1).toNat]!).lo,
      LeanExe.build mlo.size.toUInt64 fun i => (cellValue vlo[i.toNat]! vhi[i.toNat]! mlo[i.toNat]!
        mhi[i.toNat]! vlo[(i + 1).toNat]! vhi[(i + 1).toNat]!).hi, a, b)
    simp only [LeanExe.Dialect.build_size] at hp
    have := toNat_toUInt64_le mlo.size
    simp only [Verified.blockCost_eq]
    omega
  · simp
  · simp

open scoped Classical in
/-- The allocation of `integrateSimpson`: nothing on invalid input, `32 N + 224` bytes for `N`
cells otherwise. -/
theorem integrateSimpson_alloc
    (x : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
      Float × Float) :
    compiled.integrateSimpson.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidSimpson x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
            x.2.2.2.2.2.2.2 then 0
      else 32 * x.2.2.2.1.size + 224 := by
  split_ifs with h
  · obtain ⟨xs, vlo, vhi, mlo, mhi, d4, a, b⟩ := x
    obtain ⟨h1, h2, h3, h4, h5, h6, hn⟩ := h
    have hv : validSimpson xs vlo vhi mlo mhi d4 a b = false := by
      cases e : validSimpson xs vlo vhi mlo mhi d4 a b
      · rfl
      · exact absurd ((validSimpson_iff h1 h2 h3 h4 h5 h6).mp e) hn
    rw [compiled.integrateSimpson.bound_eq, hv]
    simp
  · exact integrateSimpson_bound_le x

theorem simpsonPolynomial_bound_le (x : Array Float × Array Float × Float × Float) :
    compiled.simpsonPolynomial.bound x ≤ 72 * (x.2.1.size - 1) + 520 := by
  obtain ⟨c, xs, a, b⟩ := x
  rw [compiled.simpsonPolynomial.bound_eq]
  split_ifs with hv hok
  · have hne : xs.size.toUInt64 ≠ 0 := by
      intro e
      simp [Library.Numerics.Integration.validNodes, e] at hv
    have hpos : 1 ≤ xs.size.toUInt64.toNat := by
      rcases Nat.eq_zero_or_pos xs.size.toUInt64.toNat with h | h
      · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hne
      · exact h
    have h1 : (xs.size.toUInt64 - 1).toNat = xs.size.toUInt64.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hpos)]
      rfl
    have h2 : (xs.size.toUInt64 - 1 + 1).toNat = xs.size.toUInt64.toNat := by
      rw [UInt64.toNat_add, h1, UInt64.toNat_one, Nat.sub_add_cancel hpos,
        Nat.mod_eq_of_lt xs.size.toUInt64.toNat_lt]
    have h3 := toNat_toUInt64_le xs.size
    simp only [Verified.blockCost_eq, h1, h2]
    calc _ ≤ 8 * xs.size.toUInt64.toNat + 56 + (8 * xs.size.toUInt64.toNat + 56 +
          (8 * (xs.size.toUInt64.toNat - 1) + 56 + (8 * (xs.size.toUInt64.toNat - 1) + 56 +
            (8 * (xs.size.toUInt64.toNat - 1) + 56 +
              (32 * (xs.size.toUInt64.toNat - 1) + 224))))) := by
          gcongr
          refine (integrateSimpson_bound_le _).trans_eq ?_
          simp only [LeanExe.Dialect.build_size, h1]
      _ ≤ _ := by omega
  · simp
  · simp

open scoped Classical in
/-- The allocation of `simpsonPolynomial`: nothing on invalid input, `72 (n - 1) + 520` bytes for
a mesh of `n` points otherwise. -/
theorem simpsonPolynomial_alloc (x : Array Float × Array Float × Float × Float) :
    compiled.simpsonPolynomial.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧
          ¬ValidPolySimpson x.1 x.2.1 x.2.2.1 x.2.2.2 then 0
      else 72 * (x.2.1.size - 1) + 520 := by
  split_ifs with h
  · obtain ⟨c, xs, a, b⟩ := x
    obtain ⟨hc, h1, hn⟩ := h
    have hv : (Library.Numerics.Integration.validNodes xs a b &&
        Library.Numerics.Integration.coeffsFinite c && decide (c.size.toUInt64 ≤ 4096)) =
        false := by
      cases e : (Library.Numerics.Integration.validNodes xs a b &&
          Library.Numerics.Integration.coeffsFinite c && decide (c.size.toUInt64 ≤ 4096))
      · rfl
      · exact absurd ((validPolySimpson_iff hc h1).mp e) hn
    rw [compiled.simpsonPolynomial.bound_eq, hv]
    simp
  · exact simpsonPolynomial_bound_le x

/-! ### Simpson's rule -/

/-- The relation of `integrateSimpson_master` between the input and the result `res`.  Write `A`
and `B` for the values of `a` and `b`, `N` for the number of cells, `E = ruleError` for the
remainder bound `Σᵢ d4[i] hᵢ⁵ / 2880`, `S = ruleMag` and `Z = valMag` for the magnitudes of the
rule's values with and without the widths.  The status is 0, 1, or 3, and 3 exactly when the input
is not `ValidSimpson`.  An accepted result comes from valid input, has finite ordered ends, contains
`∫ₐᵇ f` for every `f` with `SimpsonBounds` (`f` at the points and at the exact midpoints in the
given intervals, and `f` continuous on each closed cell of positive length and four times
differentiable inside it with `|f⁗| ≤ d4[i]`), and brackets `[ruleLow - E, ruleHigh + E]`,
the least and greatest values of the composite rule that the intervals allow widened by the
remainder bound; within `SimpsonLimits` (`|A|`, `|B|`, and every `d4[i]` at most `2^100`, every
interval's ends at most `2^700`) its lower end lies within
`D = (N + 3) ((S + E) 2^-47 + 2^-960) + E 2^-20 + N 2^-568 + Z 2^-1070` of `ruleLow - E` and its
upper end within `D` of `ruleHigh + E`.  Valid input within `SimpsonLimits` is accepted, and
status 1 comes only from valid input outside them. -/
def SimpsonSpec (xs vlo vhi mlo mhi d4 : Array Float) (a b : Float) (res : Interval) : Prop :=
  let A := value a.toBits
  let B := value b.toBits
  let N : ℝ := mlo.size
  let S := ruleMag xs vlo vhi mlo mhi
  let Z := valMag vlo vhi mlo mhi
  let E := ruleError xs d4
  let D := (N + 3) * ((S + E) / 2 ^ 47 + 1 / 2 ^ 960) + E / 2 ^ 20 + N / 2 ^ 568 + Z / 2 ^ 1070
  (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
  (res.status = 3 ↔ ¬ValidSimpson xs vlo vhi mlo mhi d4 a b) ∧
  (res.status = 0 → ValidSimpson xs vlo vhi mlo mhi d4 a b ∧ Finite res.lo.toBits ∧
    Finite res.hi.toBits ∧ value res.lo.toBits ≤ value res.hi.toBits ∧
    (∀ f : ℝ → ℝ, SimpsonBounds f xs vlo vhi mlo mhi d4 → Contains res (∫ t in A..B, f t)) ∧
    value res.lo.toBits ≤ ruleLow xs vlo mlo - E ∧ ruleHigh xs vhi mhi + E ≤ value res.hi.toBits ∧
    (SimpsonLimits xs vlo vhi mlo mhi d4 a b →
      |value res.lo.toBits - (ruleLow xs vlo mlo - E)| ≤ D ∧
      |value res.hi.toBits - (ruleHigh xs vhi mhi + E)| ≤ D)) ∧
  (res.status = 1 → ValidSimpson xs vlo vhi mlo mhi d4 a b ∧
    ¬SimpsonLimits xs vlo vhi mlo mhi d4 a b) ∧
  (ValidSimpson xs vlo vhi mlo mhi d4 a b → SimpsonLimits xs vlo vhi mlo mhi d4 a b →
    res.status = 0)

/-- `SimpsonSpec` holds of the native function for arrays of fewer than `2^29` elements. -/
theorem integrateSimpson_spec (xs vlo vhi mlo mhi d4 : Array Float) (a b : Float)
    (g1 : xs.size < 2 ^ 29) (g2 : vlo.size < 2 ^ 29) (g3 : vhi.size < 2 ^ 29)
    (g4 : mlo.size < 2 ^ 29) (g5 : mhi.size < 2 ^ 29) (g6 : d4.size < 2 ^ 29) :
    SimpsonSpec xs vlo vhi mlo mhi d4 a b (integrateSimpson xs vlo vhi mlo mhi d4 a b) := by
  have h1 : xs.size < 2 ^ 64 := g1.trans (by norm_num)
  have h2 : vlo.size < 2 ^ 64 := g2.trans (by norm_num)
  have h3 : vhi.size < 2 ^ 64 := g3.trans (by norm_num)
  have h4 : mlo.size < 2 ^ 64 := g4.trans (by norm_num)
  have h5 : mhi.size < 2 ^ 64 := g5.trans (by norm_num)
  have h6 : d4.size < 2 ^ 64 := g6.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := integrateSimpson_status (a := a) (b := b) h1 h2 h3 h4 h5 h6
  have hacc : ValidSimpson xs vlo vhi mlo mhi d4 a b → SimpsonLimits xs vlo vhi mlo mhi d4 a b →
      (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 0 := fun hV hL =>
    integrateSimpson_accepts h1 g4 h5 hV hL
  refine ⟨hs, h3s, fun h0 => ?_, fun h1' => ?_, hacc⟩
  · obtain ⟨hV, hc⟩ := integrateSimpson_sound h1 h2 h3 h4 h5 h6 h0
    obtain ⟨f1, f2, o, b1, b2⟩ := integrateSimpson_ends h1 h2 h3 h4 h5 h6 h0
    exact ⟨hV, f1, f2, o, hc, b1, b2, fun hL => integrateSimpson_near h1 h2 h3 g4 h5 h6 h0 hL⟩
  · have hV : ValidSimpson xs vlo vhi mlo mhi d4 a b := by
      by_contra hn
      have := h3s.mpr hn
      rw [h1'] at this
      exact absurd this (by decide)
    refine ⟨hV, fun hL => ?_⟩
    have := hacc hV hL
    rw [h1'] at this
    exact absurd this (by decide)

open scoped Classical in
/-- **Simpson's rule with a checked remainder.**  The export `integrateSimpson`, called from a
ready store on any arrays `xs`, `vlo`, `vhi`, `mlo`, `mhi`, `d4` and words `a`, `b`, returns
without a trap, raising the allocator's top by at most `32 N + 224` bytes for `N = mlo.size` cells
and by nothing on invalid input, an interval that satisfies `SimpsonSpec`. -/
theorem integrateSimpson_master :
    Verified.Master compiled.module compiled.tables "integrateSimpson"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidSimpson x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
            x.2.2.2.2.2.2.2 then 0
        else 32 * x.2.2.2.1.size + 224)
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float ×
          Array Float × Float × Float => True)
      (fun x (res : Interval) => SimpsonSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 res) :=
  .of_trapFree (.ofA compiled.integrateSimpson.trapFree) nofun integrateSimpson_export
    (fun x _ _ _ h => h.mono (integrateSimpson_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (integrateSimpson_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, ⟨_, _, _, ⟨_, _, h5⟩, ⟨_, _, _, ⟨_, _, h6⟩, _⟩⟩⟩⟩⟩⟩ _ =>
      integrateSimpson_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32)
        (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32)
        (by simpa using h4.values.size_lt_memory32)
        (by simpa using h5.values.size_lt_memory32)
        (by simpa using h6.values.size_lt_memory32)

/-! ### The polynomial integrand -/

/-- The relation of `simpsonPolynomial_master`.  The status is 0, 1, or 3, and 3 exactly when the
input is not `ValidPolySimpson` (a mesh of `[a, b]` and at most `2^12` finite coefficients).  An
accepted result comes from valid input, has finite ordered ends, and contains `∫ₐᵇ p` for the
polynomial `p(x) = Σₖ c[k] xᵏ`, with no premise on the integrand. -/
def PolySimpsonSpec (c xs : Array Float) (a b : Float) (res : Interval) : Prop :=
  (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
  (res.status = 3 ↔ ¬ValidPolySimpson c xs a b) ∧
  (res.status = 0 → ValidPolySimpson c xs a b ∧ Finite res.lo.toBits ∧ Finite res.hi.toBits ∧
    value res.lo.toBits ≤ value res.hi.toBits ∧
    Contains res (∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t))

theorem simpsonPolynomial_spec (c xs : Array Float) (a b : Float) (gc : c.size < 2 ^ 29)
    (g1 : xs.size < 2 ^ 29) :
    PolySimpsonSpec c xs a b (simpsonPolynomial c xs a b) := by
  have hc : c.size < 2 ^ 64 := gc.trans (by norm_num)
  have h1 : xs.size < 2 ^ 64 := g1.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := simpsonPolynomial_status (a := a) (b := b) hc h1
  refine ⟨hs, h3s, fun h0 => ?_⟩
  obtain ⟨hV, hcont⟩ := simpsonPolynomial_sound hc h1 h0
  exact ⟨hV, hcont.2.1, hcont.2.2.1, hcont.2.2.2.1.trans hcont.2.2.2.2, hcont⟩

/-- **The polynomial form and its certificate.**  For the Lean function, on valid input with
fewer than `2^29` points and coefficients, `simpsonPolynomial` is `integrateSimpson` on the
certificate that it computes when every interval of the certificate is accepted, so `SimpsonSpec`
holds of its result with that certificate, and its status is 1 otherwise. -/
theorem simpsonPolynomial_certificate (c xs : Array Float) (a b : Float) (gc : c.size < 2 ^ 29)
    (g1 : xs.size < 2 ^ 29) (hV : ValidPolySimpson c xs a b) :
    let n := xs.size.toUInt64 - 1
    (polyOk c xs n = true →
      SimpsonSpec xs (pvLo c xs n) (pvHi c xs n) (pmLo c xs n) (pmHi c xs n) (pd c xs n) a b
        (simpsonPolynomial c xs a b)) ∧
    (polyOk c xs n = false → (simpsonPolynomial c xs a b).status = 1) := by
  intro n
  have hc : c.size < 2 ^ 64 := gc.trans (by norm_num)
  have h1 : xs.size < 2 ^ 64 := g1.trans (by norm_num)
  have hv := (validPolySimpson_iff hc h1).mpr hV
  refine ⟨fun hok => ?_, fun hok => ?_⟩
  · obtain ⟨z1, z2, z3, z4, z5, -, -, -⟩ := poly_arrays c xs h1 hV.1.1
    rw [simpsonPolynomial_eq, ite_eq_left hv, ite_eq_left hok]
    exact integrateSimpson_spec _ _ _ _ _ _ a b g1 (by rw [z1]; exact g1) (by rw [z2]; exact g1)
      (by rw [z3]; omega) (by rw [z4]; omega) (by rw [z5]; omega)
  · rw [simpsonPolynomial_eq, ite_eq_left hv,
      ite_eq_right (fun h => Bool.noConfusion (h.symm.trans hok))]

open scoped Classical in
/-- **Simpson's rule for a polynomial integrand.**  The export `simpsonPolynomial`, called from a
ready store on any arrays `c`, `xs` and words `a`, `b`, returns without a trap, raising the
allocator's top by at most `72 (n - 1) + 520` bytes for a mesh of `n` points and by nothing on
invalid input, an interval that satisfies `PolySimpsonSpec`. -/
theorem simpsonPolynomial_master :
    Verified.Master compiled.module compiled.tables "simpsonPolynomial"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧
          ¬ValidPolySimpson x.1 x.2.1 x.2.2.1 x.2.2.2 then 0
        else 72 * (x.2.1.size - 1) + 520)
      (fun _ : Array Float × Array Float × Float × Float => True)
      (fun x (res : Interval) => PolySimpsonSpec x.1 x.2.1 x.2.2.1 x.2.2.2 res) :=
  .of_trapFree (.ofA compiled.simpsonPolynomial.trapFree) nofun simpsonPolynomial_export
    (fun x _ _ _ h => h.mono (simpsonPolynomial_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (simpsonPolynomial_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, _⟩⟩ _ =>
      simpsonPolynomial_spec x.1 x.2.1 x.2.2.1 x.2.2.2
        (by simpa using h1.values.size_lt_memory32)
        (by simpa using h2.values.size_lt_memory32)

#print axioms integrateSimpson_master
#print axioms simpsonPolynomial_master
#print axioms integrateSimpson_sound
#print axioms integrateSimpson_ends
#print axioms simpsonPolynomial_sound
#print axioms simpson_remainder
#print axioms simpson_lip
#print axioms simpson_mesh
#print axioms integral_mem_rule
#print axioms integrateSimpson_near
#print axioms integrateSimpson_accepts
#print axioms integrateSimpson_status
#print axioms simpsonPolynomial_status
#print axioms simpsonPolynomial_certificate

end Library.Numerics.Integration.Simpson
