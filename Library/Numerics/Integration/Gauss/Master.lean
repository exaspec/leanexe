module

public import Library.Numerics.Integration.Gauss.Compiled
public import Library.Numerics.Integration.Gauss.Poly
public import Library.Numerics.Integration.Gauss.Near
public import Verified.Master

@[expose] public section

/-!
The master theorems of the two-point Gauss–Legendre rule: the exports `gaussNodes`,
`gaussLegendre2`, and `gaussPolynomial` of `compiled.module`, called from a ready store on any
arguments, return without a trap the results that `NodesSpec`, `GaussSpec`, and `GaussPolySpec`
relate to the remainder theorem of `Kernel.lean` and bound by the node widths of `Near.lean` and
the distance `gaussDist` of `Spec.lean`, and raise the allocator's top by at most the bytes of the
arrays that they build.  An array in memory has fewer than `2^29` elements, which gives the size
conditions of the soundness, acceptance, and distance theorems.
-/

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Interval Library.Numerics.Integration Library.Numerics.Polynomial
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)
open CodeLib.IEEE64 (value Finite)
open MeasureTheory Set

theorem gaussNodes_export :
    ({ name := "gaussNodes", funcIdx := 30 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem gaussLegendre2_export :
    ({ name := "gaussLegendre2", funcIdx := 36 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem gaussPolynomial_export :
    ({ name := "gaussPolynomial", funcIdx := 37 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-! ### Allocation -/

theorem toNat_toUInt64_le (n : ℕ) : n.toUInt64.toNat ≤ n := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_le _ _

theorem gaussLegendre2_bound_le (x : Array Float × Array Float × Array Float × Array Float ×
    Float × Float) : compiled.gaussLegendre2.bound x ≤ 56 * x.2.2.2.1.size + 280 := by
  obtain ⟨xs, flo, fhi, m4, a, b⟩ := x
  have := toNat_toUInt64_le m4.size
  rw [compiled.gaussLegendre2.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq] <;> omega

open scoped Classical in
/-- The allocation of `gaussLegendre2`: nothing on invalid input, `56 N + 280` bytes otherwise. -/
theorem gaussLegendre2_alloc (x : Array Float × Array Float × Array Float × Array Float ×
    Float × Float) :
    compiled.gaussLegendre2.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidGauss x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 then 0
      else 56 * x.2.2.2.1.size + 280 := by
  split_ifs with h
  · obtain ⟨xs, flo, fhi, m4, a, b⟩ := x
    obtain ⟨h1, h2, h3, h4, hn⟩ := h
    have hv : validGauss xs flo fhi m4 a b = false := by
      cases e : validGauss xs flo fhi m4 a b
      · rfl
      · exact absurd ((validGauss_iff h1 h2 h3 h4).mp e) hn
    rw [compiled.gaussLegendre2.bound_eq, hv]
    simp
  · exact gaussLegendre2_bound_le x

theorem gaussNodes_bound_le (xs : Array Float) :
    compiled.gaussNodes.bound xs ≤ 80 * (xs.size - 1) + 168 := by
  rw [compiled.gaussNodes.bound_eq]
  have hlt : (2 * (xs.size.toUInt64 - 1)).toNat < 2 ^ 64 := UInt64.toNat_lt _
  by_cases hs : xs.size < 2 ^ 64
  · rcases Nat.eq_zero_or_pos xs.size with h0 | h0
    · have hv : validNodes xs xs[(0 : UInt64).toNat]! xs[(xs.size.toUInt64 - 1).toNat]! = false := by
        cases e : validNodes xs xs[(0 : UInt64).toNat]! xs[(xs.size.toUInt64 - 1).toNat]!
        · rfl
        · exact absurd ((validPoints_iff hs).mp e).1 (by omega)
      rw [hv]
      simp [Verified.blockCost_eq]
    · have hk : (2 * (xs.size.toUInt64 - 1)).toNat ≤ 2 * (xs.size - 1) := by
        rw [UInt64.toNat_mul, toNat_sub_one hs h0]
        simp
        omega
      split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega
  · split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- The allocation of `gaussNodes`: 112 bytes for the empty arrays on invalid input, and
`80 (n - 1) + 168` bytes for a mesh of `n` points otherwise. -/
theorem gaussNodes_alloc (xs : Array Float) :
    compiled.gaussNodes.bound xs ≤
      if xs.size < 2 ^ 64 ∧ ¬ValidPoints xs then 112 else 80 * (xs.size - 1) + 168 := by
  split_ifs with h
  · obtain ⟨hs, hn⟩ := h
    have hv : validNodes xs xs[(0 : UInt64).toNat]! xs[(xs.size.toUInt64 - 1).toNat]! = false := by
      cases e : validNodes xs xs[(0 : UInt64).toNat]! xs[(xs.size.toUInt64 - 1).toNat]!
      · rfl
      · exact absurd ((validPoints_iff hs).mp e) hn
    rw [compiled.gaussNodes.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact gaussNodes_bound_le xs

theorem gaussPolynomial_bound_le (x : Array Float × Array Float × Array Float × Float × Float) :
    compiled.gaussPolynomial.bound x ≤ 136 * x.2.2.1.size + 448 := by
  obtain ⟨c, xs, m4, a, b⟩ := x
  have h0 := toNat_toUInt64_le m4.size
  have hk : (2 * m4.size.toUInt64).toNat ≤ 2 * m4.size := by
    rw [UInt64.toNat_mul]; simp; omega
  rw [compiled.gaussPolynomial.bound_eq]
  split_ifs
  · refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (gaussLegendre2_bound_le _) _) _) _) ?_
    dsimp only
    simp only [Verified.blockCost_eq]
    omega
  · simp only [Verified.blockCost_eq]; omega
  · omega

open scoped Classical in
/-- The allocation of `gaussPolynomial`: nothing on invalid input, `136 N + 448` bytes otherwise. -/
theorem gaussPolynomial_alloc (x : Array Float × Array Float × Array Float × Float × Float) :
    compiled.gaussPolynomial.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidGaussPoly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 then 0
      else 136 * x.2.2.1.size + 448 := by
  split_ifs with h
  · obtain ⟨c, xs, m4, a, b⟩ := x
    obtain ⟨hc, h1, h4, hn⟩ := h
    rw [compiled.gaussPolynomial.bound_eq, ite_eq_right (fun e => hn
      ((validGaussPoly_iff h1 hc h4).mp e))]
  · exact gaussPolynomial_bound_le x

/-! ### The specifications -/

/-- The statement of `gaussNodes_master`. -/
def NodesSpec (xs : Array Float) (r : IntervalVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧ (r.status = 3 ↔ ¬ValidPoints xs) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
    (r.status = 0 → r.lo.size = 2 * (xs.size - 1) ∧ r.hi.size = 2 * (xs.size - 1) ∧
      ∀ i < xs.size - 1,
        Contains ⟨0, r.lo[2 * i]!, r.hi[2 * i]!⟩ (node1 (node xs i) (node xs (i + 1))) ∧
        Contains ⟨0, r.lo[2 * i + 1]!, r.hi[2 * i + 1]!⟩ (node2 (node xs i) (node xs (i + 1)))) ∧
    (r.status = 0 → ∀ i < xs.size - 1,
      value r.hi[2 * i]!.toBits - value r.lo[2 * i]!.toBits ≤
          (|node xs i| + |node xs (i + 1)|) / 2 ^ 48 + 1 / 2 ^ 1066 ∧
        value r.hi[2 * i + 1]!.toBits - value r.lo[2 * i + 1]!.toBits ≤
          (|node xs i| + |node xs (i + 1)|) / 2 ^ 48 + 1 / 2 ^ 1066)

/-- The statement of `gaussLegendre2_master`. -/
def GaussSpec (xs flo fhi m4 : Array Float) (a b : Float) (r : Interval) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧ (r.status = 3 ↔ ¬ValidGauss xs flo fhi m4 a b) ∧
    (r.status = 0 → ValidGauss xs flo fhi m4 a b ∧ Finite r.lo.toBits ∧ Finite r.hi.toBits ∧
      value r.lo.toBits ≤ value r.hi.toBits ∧
      ∀ f : ℝ → ℝ, GaussBounds f xs flo fhi m4 →
        Contains r (∫ t in (value a.toBits)..(value b.toBits), f t)) ∧
    (ValidGauss xs flo fhi m4 a b → |value a.toBits| ≤ 2 ^ 100 → |value b.toBits| ≤ 2 ^ 100 →
      (∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100) →
      (∀ j < 2 * m4.size, |value flo[j]!.toBits| ≤ 2 ^ 400 ∧ |value fhi[j]!.toBits| ≤ 2 ^ 400) →
      r.status = 0) ∧
    (r.status = 0 →
      value r.lo.toBits ≤ gaussLow xs flo m4.size - gaussRemainderReal xs m4 m4.size ∧
      gaussHigh xs fhi m4.size + gaussRemainderReal xs m4 m4.size ≤ value r.hi.toBits ∧
      (|value a.toBits| ≤ 2 ^ 100 → |value b.toBits| ≤ 2 ^ 100 →
        (∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100) →
        |value r.lo.toBits - (gaussLow xs flo m4.size - gaussRemainderReal xs m4 m4.size)| ≤
          gaussDist xs flo fhi m4 ∧
        |value r.hi.toBits - (gaussHigh xs fhi m4.size + gaussRemainderReal xs m4 m4.size)| ≤
          gaussDist xs flo fhi m4))

/-- The statement of `gaussPolynomial_master`. -/
def GaussPolySpec (c xs m4 : Array Float) (a b : Float) (r : Interval) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧ (r.status = 3 ↔ ¬ValidGaussPoly c xs m4 a b) ∧
    (r.status = 0 → ValidGaussPoly c xs m4 a b ∧ Finite r.lo.toBits ∧ Finite r.hi.toBits ∧
      value r.lo.toBits ≤ value r.hi.toBits ∧
      ((∀ i < m4.size, ∀ t ∈ Icc (node xs i) (node xs (i + 1)),
          |(Polynomial.derivative^[4] (poly c)).eval t| ≤ value m4[i]!.toBits) →
        Contains r (∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t)) ∧
      (c.size ≤ 4 → Contains r (∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t))) ∧
    (ValidGaussPoly c xs m4 a b → ∀ B : ℝ, 1 ≤ B → B ≤ 2 ^ 100 → |value a.toBits| ≤ B →
      |value b.toBits| ≤ B → (∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100) →
      (1 + 1 / 2 ^ 51) ^ (2 * degree c) * raisedSum c (16 * B) ≤ 2 ^ 399 → r.status = 0) ∧
    (r.status = 0 →
      value r.lo.toBits ≤ gaussLow xs (polyNodesLo c xs m4.size.toUInt64) m4.size -
        gaussRemainderReal xs m4 m4.size ∧
      gaussHigh xs (polyNodesHi c xs m4.size.toUInt64) m4.size +
        gaussRemainderReal xs m4 m4.size ≤ value r.hi.toBits ∧
      (|value a.toBits| ≤ 2 ^ 100 → |value b.toBits| ≤ 2 ^ 100 →
        (∀ i < m4.size, value m4[i]!.toBits ≤ 2 ^ 100) →
        |value r.lo.toBits - (gaussLow xs (polyNodesLo c xs m4.size.toUInt64) m4.size -
            gaussRemainderReal xs m4 m4.size)| ≤
          gaussDist xs (polyNodesLo c xs m4.size.toUInt64) (polyNodesHi c xs m4.size.toUInt64) m4 ∧
        |value r.hi.toBits - (gaussHigh xs (polyNodesHi c xs m4.size.toUInt64) m4.size +
            gaussRemainderReal xs m4 m4.size)| ≤
          gaussDist xs (polyNodesLo c xs m4.size.toUInt64) (polyNodesHi c xs m4.size.toUInt64) m4))

theorem gaussLegendre2_spec (xs flo fhi m4 : Array Float) (a b : Float) (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64) (hn : m4.size < 2 ^ 29) :
    GaussSpec xs flo fhi m4 a b (gaussLegendre2 xs flo fhi m4 a b) := by
  have h4 : m4.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := gaussLegendre2_status (a := a) (b := b) h1 h2 h3 h4
  refine ⟨hs, h3s, fun h => ?_,
    fun hV ha hb hm hf => gaussLegendre2_accepts h1 h2 h3 hn hV ha hb hm hf,
    fun h => ⟨(gaussLegendre2_bracket h1 h2 h3 h4 h).1, (gaussLegendre2_bracket h1 h2 h3 h4 h).2,
      fun ha hb hm => gaussLegendre2_near h1 h2 h3 hn h ha hb hm⟩⟩
  obtain ⟨hV, hc⟩ := gaussLegendre2_sound h1 h2 h3 h4 h
  obtain ⟨f1, f2, l⟩ := gaussLegendre2_ends h1 h2 h3 h4 h
  exact ⟨hV, f1, f2, l, hc⟩

theorem gaussPolynomial_spec (c xs m4 : Array Float) (a b : Float) (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) (hn : m4.size < 2 ^ 29) :
    GaussPolySpec c xs m4 a b (gaussPolynomial c xs m4 a b) := by
  have h4 : m4.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := gaussPolynomial_status (a := a) (b := b) h1 hc h4
  refine ⟨hs, h3s, fun h => ?_,
    fun hV B hB1 hB ha hb hm hT => gaussPolynomial_accepts h1 hc hn hV hB1 hB ha hb hm hT,
    fun h => gaussPolynomial_near h1 hc hn h⟩
  obtain ⟨hV, hsnd⟩ := gaussPolynomial_sound h1 hc h4 h
  have ends : Finite (gaussPolynomial c xs m4 a b).lo.toBits ∧
      Finite (gaussPolynomial c xs m4 a b).hi.toBits ∧
      value (gaussPolynomial c xs m4 a b).lo.toBits ≤
        value (gaussPolynomial c xs m4 a b).hi.toBits := by
    rw [gaussPolynomial_eq] at h ⊢
    split_ifs at h ⊢ with hv ha
    · obtain ⟨s1, s2, -⟩ := polyNodes_facts hc hV ha
      have hn := hV.1
      exact gaussLegendre2_ends h1 (by rw [s1]; omega) (by rw [s2]; omega) h4 h
    · simp at h
    · simp at h
  exact ⟨hV, ends.1, ends.2.1, ends.2.2, hsnd, fun hd => gaussPolynomial_cubic h1 hd h4 h⟩

theorem nodesSpec_of (xs : Array Float) (h1 : xs.size < 2 ^ 32) :
    NodesSpec xs (gaussNodes xs) := by
  obtain ⟨a1, a2, a3, a4⟩ := gaussNodes_spec xs h1
  exact ⟨a1, a2, a3, a4, fun h => gaussNodes_width h1 h⟩

/-! ### The masters -/

open scoped Classical in
/-- **The export `gaussNodes`.**  Called from a ready store on any array `xs`, it returns without
a trap a vector of intervals that satisfies `NodesSpec`: status 3 exactly unless `xs` has a point,
every point finite and each at most the next; empty arrays unless the status is 0; and for status 0,
`2N` intervals for the `N = xs.size - 1` cells, whose entries `2i` and `2i + 1` contain the exact
nodes `cᵢ ∓ (hᵢ/2)/√3` of cell `i` and are at most `(|xᵢ| + |xᵢ₊₁|) 2^-48 + 2^-1066` wide.  The
call raises the allocator's top by at most
`80 N + 168` bytes, and by at most 112 bytes on invalid input. -/
theorem gaussNodes_master :
    Verified.Master compiled.module compiled.tables "gaussNodes"
      (fun xs => if xs.size < 2 ^ 64 ∧ ¬ValidPoints xs then 112 else 80 * (xs.size - 1) + 168)
      (fun _ : Array Float => True) (fun xs (r : IntervalVec) => NodesSpec xs r) :=
  .of_trapFree (.ofA compiled.gaussNodes.trapFree) nofun gaussNodes_export
    (fun x _ _ _ h => h.mono (gaussNodes_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (gaussNodes_alloc x) _))
    fun _ _ _ x ⟨_, _, h1⟩ _ =>
      nodesSpec_of x (lt_of_lt_of_le (by simpa using h1.values.size_lt_memory32) (by norm_num))

open scoped Classical in
/-- **The export `gaussLegendre2`.**  Called from a ready store on a mesh `xs`, the arrays `flo` and
`fhi` of the intervals of `f` at the two nodes of each cell, the array `m4` of the bounds of
`|f⁗|` on the cells, and words `a` and `b`, it returns without a trap an interval that satisfies
`GaussSpec`: status 0, 1, or 3; status 3 exactly for input that is not `ValidGauss`; for status 0,
finite ordered ends and the inclusion of `∫ₐᵇ f` for every `f` that meets `GaussBounds`, which
asks of each cell of positive length four derivatives on the open cell, continuous on the closed
cell, the fourth at most `m4[i]` in magnitude, and the values at the exact nodes in the given
intervals; acceptance for `|a|`, `|b|`, `m4[i]` at most `2^100` and the node intervals at most
`2^400` in magnitude; and for status 0, ends at or beyond `gaussLow - R` and `gaussHigh + R`, the
rule on the lower and the upper ends of the node intervals widened by the remainder
`R = Σᵢ m4[i] hᵢ⁵/4320`, and for `|a|`, `|b|`, `m4[i]` at most `2^100` within `gaussDist` of them.
The call raises the allocator's top by at most `56 N + 280` bytes for `N` cells, and by nothing on
invalid input. -/
theorem gaussLegendre2_master :
    Verified.Master compiled.module compiled.tables "gaussLegendre2"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidGauss x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 then 0
        else 56 * x.2.2.2.1.size + 280)
      (fun _ : Array Float × Array Float × Array Float × Array Float × Float × Float => True)
      (fun x (r : Interval) => GaussSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.gaussLegendre2.trapFree) nofun gaussLegendre2_export
    (fun x _ _ _ h => h.mono (gaussLegendre2_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (gaussLegendre2_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      gaussLegendre2_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        (lt_of_lt_of_le (by simpa using h1.values.size_lt_memory32) (by norm_num))
        (lt_of_lt_of_le (by simpa using h2.values.size_lt_memory32) (by norm_num))
        (lt_of_lt_of_le (by simpa using h3.values.size_lt_memory32) (by norm_num))
        (by simpa using h4.values.size_lt_memory32)

open scoped Classical in
/-- **The export `gaussPolynomial`.**  Called from a ready store on coefficients `c`, a mesh `xs`,
bounds `m4`, and words `a` and `b`, it returns without a trap an interval that satisfies
`GaussPolySpec`: status 0, 1, or 3; status 3 exactly for input that is not `ValidGaussPoly`; and
for status 0, finite ordered ends, the inclusion of `∫ₐᵇ p` for `p(x) = Σₖ c[k] xᵏ` whenever
`|p⁗| ≤ m4[i]` on each cell, and its inclusion with no premise when `p` has at most four
coefficients; and acceptance of valid input with `|a|` and `|b|` at most some `B` in
`[1, 2^100]`, every `m4[i]` at most `2^100`, and coefficients with
`(1 + 2^-51)^(2d) Σᵢ (|cᵢ| + 2^-1072) (16 B)^i ≤ 2^399` for the degree `d = c.size - 1`; and for
status 0, the bracket and the distance of `gaussLegendre2_master` with the polynomial's intervals
on the node enclosures, `polyNodesLo` and `polyNodesHi`, as the node intervals.  The call raises
the allocator's top by at most `136 N + 448` bytes for `N` cells, and by nothing on invalid
input. -/
theorem gaussPolynomial_master :
    Verified.Master compiled.module compiled.tables "gaussPolynomial"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidGaussPoly x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 then 0
        else 136 * x.2.2.1.size + 448)
      (fun _ : Array Float × Array Float × Array Float × Float × Float => True)
      (fun x (r : Interval) => GaussPolySpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.gaussPolynomial.trapFree) nofun gaussPolynomial_export
    (fun x _ _ _ h => h.mono (gaussPolynomial_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (gaussPolynomial_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩, _⟩⟩⟩ _ =>
      gaussPolynomial_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (lt_of_lt_of_le (by simpa using h1.values.size_lt_memory32) (by norm_num))
        (lt_of_lt_of_le (by simpa using h2.values.size_lt_memory32) (by norm_num))
        (by simpa using h3.values.size_lt_memory32)

#print axioms gaussNodes_master
#print axioms gaussLegendre2_master
#print axioms gaussPolynomial_master
#print axioms gauss2_remainder
#print axioms gauss2_remainder_of_contDiff
#print axioms gqI_contains
#print axioms gaussLegendre2_sound
#print axioms gaussLegendre2_accepts
#print axioms gaussNodes_spec
#print axioms gaussPolynomial_sound
#print axioms gaussPolynomial_cubic
#print axioms gaussPolynomial_accepts
#print axioms gaussNodes_width
#print axioms gaussLegendre2_bracket
#print axioms gaussLegendre2_near
#print axioms gaussPolynomial_near

end Library.Numerics.Integration.Gauss
