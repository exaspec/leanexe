module

public import Library.Numerics.Integration.Compiled
public import Library.Numerics.Integration.Poly
public import Library.Numerics.Integration.Midpoint
public import Verified.Master

@[expose] public section

/-!
The master theorems of the panel integrator: the exports of `compiled.module`, called from a ready
store on any arrays and endpoints, return without a trap an interval whose status and ends
`PanelsSpec`, `PolySpec`, and `MidpointSpec` relate to the specifications of `Spec.lean` and
`Midpoint.lean`, and raise the allocator's top by at most the bytes of the arrays that they build:
two arrays of `N` words for `integratePanels` and `integrateMidpoint`, four for
`integratePolynomial`, and none on invalid input.  An array in memory
has fewer than `2^29` elements, which gives the size conditions of the distance and acceptance
theorems.
-/

namespace Library.Numerics.Integration

open Library.Numerics.Interval Library.Numerics.Polynomial
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

set_option exponentiation.threshold 4096

theorem integratePanels_export :
    ({ name := "integratePanels", funcIdx := 28 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem integratePolynomial_export :
    ({ name := "integratePolynomial", funcIdx := 32 } : Wasm.Export) ∈
      compiled.module.exports := by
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

open scoped Classical in
/-- The allocation of `integratePanels`: nothing on invalid input, `16 N + 112` bytes otherwise. -/
theorem integratePanels_alloc (x : Array Float × Array Float × Array Float × Float × Float) :
    compiled.integratePanels.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMesh x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 then 0
      else 16 * x.2.1.size + 112 := by
  split_ifs with h
  · obtain ⟨xs, flo, fhi, a, b⟩ := x
    obtain ⟨h1, h2, h3, hn⟩ := h
    have hv : validMesh xs flo fhi a b = false := by
      cases e : validMesh xs flo fhi a b
      · rfl
      · exact absurd ((validMesh_iff h1 h2 h3).mp e) hn
    rw [compiled.integratePanels.bound_eq, hv]
    simp
  · exact integratePanels_bound_le x

theorem integratePolynomial_bound_le (x : Array Float × Array Float × Float × Float) :
    compiled.integratePolynomial.bound x ≤ 32 * (x.2.1.size - 1) + 224 := by
  obtain ⟨c, xs, a, b⟩ := x
  rw [compiled.integratePolynomial.bound_eq]
  split_ifs with hv hok
  · have hp := integratePanels_bound_le (xs,
      LeanExe.build (xs.size.toUInt64 - 1) fun i => (polyCell c xs[i.toNat]! xs[(i + 1).toNat]!).lo,
      LeanExe.build (xs.size.toUInt64 - 1) fun i => (polyCell c xs[i.toNat]! xs[(i + 1).toNat]!).hi,
      a, b)
    simp only [LeanExe.Dialect.build_size] at hp
    have hne : xs.size.toUInt64 ≠ 0 := by
      intro e
      simp [validNodes, e] at hv
    have hpos : 1 ≤ xs.size.toUInt64.toNat := by
      rcases Nat.eq_zero_or_pos xs.size.toUInt64.toNat with h | h
      · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hne
      · exact h
    have h1 : (xs.size.toUInt64 - 1).toNat = xs.size.toUInt64.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hpos)]
      rfl
    have h2 := toNat_toUInt64_le xs.size
    simp only [Verified.blockCost_eq]
    omega
  · simp
  · simp

open scoped Classical in
/-- The allocation of `integratePolynomial`: nothing on invalid input, `32 (n - 1) + 224` bytes for
a mesh of `n` points otherwise. -/
theorem integratePolynomial_alloc (x : Array Float × Array Float × Float × Float) :
    compiled.integratePolynomial.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ ¬ValidPoly x.1 x.2.1 x.2.2.1 x.2.2.2 then 0
      else 32 * (x.2.1.size - 1) + 224 := by
  split_ifs with h
  · obtain ⟨c, xs, a, b⟩ := x
    obtain ⟨hc, h1, hn⟩ := h
    have hv : (validNodes xs a b && coeffsFinite c) = false := by
      cases e : (validNodes xs a b && coeffsFinite c)
      · rfl
      · exact absurd ((validPoly_iff hc h1).mp e) hn
    rw [compiled.integratePolynomial.bound_eq, hv]
    simp
  · exact integratePolynomial_bound_le x

/-! ### The panel integrator -/

/-- The relation of `integratePanels_master` between the input and the result `res`.  Write `A`
and `B` for the values of `a` and `b`, `N` for the number of cells, `S = panelMag` and
`Z = valueMag`.  The status is 0, 1, or 3, and 3 exactly when the input is not `ValidMesh`.  An
accepted result comes from valid input, has finite ordered ends, contains `∫ₐᵇ f` for every `f`
that is integrable on `[A, B]` and lies in the cells' intervals on each cell of positive length,
brackets `[panelLow, panelHigh]`, and has its lower end within
`D = (N + 2) (S 2^-48 + 2^-1071) + Z 2^-1073` of `panelLow` and its upper end within `D` of
`panelHigh`.  Status 1 comes from valid input with `B - A > 2^899` or `S + Z 2^-1073 > 2^897`, and
valid input with `B - A ≤ 2^899` and `S + Z 2^-1073 ≤ 2^897` is accepted. -/
def PanelsSpec (xs flo fhi : Array Float) (a b : Float) (res : Interval) : Prop :=
  let A := value a.toBits
  let B := value b.toBits
  let N := flo.size
  let S := panelMag xs flo fhi
  let Z := valueMag flo fhi
  let D := (N + 2) * (S / 2 ^ 48 + 1 / 2 ^ 1071) + Z / 2 ^ 1073
  (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
  (res.status = 3 ↔ ¬ValidMesh xs flo fhi a b) ∧
  (res.status = 0 → ValidMesh xs flo fhi a b ∧ Finite res.lo.toBits ∧ Finite res.hi.toBits ∧
    value res.lo.toBits ≤ value res.hi.toBits ∧
    (∀ f : ℝ → ℝ, IntervalIntegrable f volume A B → CellBounds f xs flo fhi →
      Contains res (∫ t in A..B, f t)) ∧
    value res.lo.toBits ≤ panelLow xs flo ∧ panelHigh xs flo fhi ≤ value res.hi.toBits ∧
    |value res.lo.toBits - panelLow xs flo| ≤ D ∧
    |value res.hi.toBits - panelHigh xs flo fhi| ≤ D) ∧
  (res.status = 1 → ValidMesh xs flo fhi a b ∧ (2 ^ 899 < B - A ∨ 2 ^ 897 < S + Z / 2 ^ 1073)) ∧
  (ValidMesh xs flo fhi a b → B - A ≤ 2 ^ 899 → S + Z / 2 ^ 1073 ≤ 2 ^ 897 → res.status = 0)

/-- `PanelsSpec` holds of the native function for arrays of fewer than `2^29` elements. -/
theorem integratePanels_spec (xs flo fhi : Array Float) (a b : Float) (h1 : xs.size < 2 ^ 29)
    (h2 : flo.size < 2 ^ 29) (h3 : fhi.size < 2 ^ 29) :
    PanelsSpec xs flo fhi a b (integratePanels xs flo fhi a b) := by
  have g : ∀ {m : ℕ}, m < 2 ^ 29 → m < 2 ^ 64 := fun h => h.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := integratePanels_status (g h1) (g h2) (g h3) (a := a) (b := b)
  have hacc : ValidMesh xs flo fhi a b → value b.toBits - value a.toBits ≤ 2 ^ 899 →
      panelMag xs flo fhi + valueMag flo fhi / 2 ^ 1073 ≤ 2 ^ 897 →
        (integratePanels xs flo fhi a b).status = 0 :=
    fun hV hb hm => integratePanels_accepts (g h1) h2 (g h3) hV hb hm
  refine ⟨hs, h3s, fun h0 => ?_, fun h1' => ?_, hacc⟩
  · obtain ⟨hV, hc⟩ := integratePanels_sound (g h1) (g h2) (g h3) h0
    obtain ⟨f1, f2, o, l, u⟩ := integratePanels_ends (g h1) (g h2) (g h3) h0
    obtain ⟨d1, d2⟩ := integratePanels_near (g h1) h2 (g h3) h0
    exact ⟨hV, f1, f2, o, hc, l, u, d1, d2⟩
  · have hV : ValidMesh xs flo fhi a b := by
      by_contra hn
      have := h3s.mpr hn
      rw [h1'] at this
      exact absurd this (by decide)
    refine ⟨hV, ?_⟩
    by_contra hn
    push_neg at hn
    have := hacc hV hn.1 hn.2
    rw [h1'] at this
    exact absurd this (by decide)

open scoped Classical in
/-- **The validated panel integrator.**  The export `integratePanels`, called on a mesh `xs`, the
arrays `flo` and `fhi` of the cells' intervals, and binary64 endpoints `a` and `b`, returns without
a trap an interval that satisfies `PanelsSpec`: an accepted result encloses the Mathlib interval
integral `∫ₐᵇ f` of every integrand that is integrable on `[a, b]` and lies in the cells' intervals
on each cell of positive length.  The call raises the allocator's top by at most `16 N + 112`
bytes for `N` cells, and by nothing on invalid input. -/
theorem integratePanels_master :
    Verified.Master compiled.module compiled.tables "integratePanels"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMesh x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 then 0
        else 16 * x.2.1.size + 112)
      (fun _ : Array Float × Array Float × Array Float × Float × Float => True)
      (fun x (res : Interval) => PanelsSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 res) :=
  .of_trapFree (.ofA compiled.integratePanels.trapFree) nofun integratePanels_export
    (fun x _ _ _ h => h.mono (integratePanels_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (integratePanels_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩, _⟩⟩⟩ _ =>
      integratePanels_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32)

/-! ### The polynomial integrator -/

/-- The relation of `integratePolynomial_master` between the input and the result `res`, for the
polynomial `p(x) = Σₖ c[k] x^k`.  Write `A` and `B` for the values of `a` and `b`, `N` for the
number of cells, and `T = polyBound c a b`.  The status is 0, 1, or 3, and 3 exactly when the input
is not `ValidPoly`.  An accepted result comes from valid input and contains `∫ₐᵇ p`; when
`T ≤ 2^899` its ends lie within `E = 2 (B - A) T + (N + 2) ((B - A) T 2^-48 + 2^-1071) + N T 2^-1073`
of `∫ₐᵇ p`, a bound measured against the magnitude `T` of `p` on `[A, B]` that does not shrink as
the mesh is refined.  Status 1 comes from valid input with `T > 2^899`, `B - A > 2^899`, or
`(B - A + N 2^-1073) T > 2^897`, and valid input with none of these is accepted. -/
def PolySpec (c xs : Array Float) (a b : Float) (res : Interval) : Prop :=
  let A := value a.toBits
  let B := value b.toBits
  let N := xs.size - 1
  let T := polyBound c a b
  let I := ∫ t in A..B, (poly c).eval t
  let E := 2 * ((B - A) * T) + (N + 2) * ((B - A) * T / 2 ^ 48 + 1 / 2 ^ 1071) + N * T / 2 ^ 1073
  (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
  (res.status = 3 ↔ ¬ValidPoly c xs a b) ∧
  (res.status = 0 → ValidPoly c xs a b ∧ Contains res I ∧
    (T ≤ 2 ^ 899 → |value res.lo.toBits - I| ≤ E ∧ |value res.hi.toBits - I| ≤ E)) ∧
  (res.status = 1 → ValidPoly c xs a b ∧
    (2 ^ 899 < T ∨ 2 ^ 899 < B - A ∨ 2 ^ 897 < (B - A + N / 2 ^ 1073) * T)) ∧
  (ValidPoly c xs a b → T ≤ 2 ^ 899 → B - A ≤ 2 ^ 899 → (B - A + N / 2 ^ 1073) * T ≤ 2 ^ 897 →
    res.status = 0)

/-- `PolySpec` holds of the native function for arrays of fewer than `2^29` elements. -/
theorem integratePolynomial_spec (c xs : Array Float) (a b : Float) (hc : c.size < 2 ^ 29)
    (h1 : xs.size < 2 ^ 29) :
    PolySpec c xs a b (integratePolynomial c xs a b) := by
  have hc' : c.size < 2 ^ 64 := hc.trans (by norm_num)
  have h1' : xs.size < 2 ^ 64 := h1.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := integratePolynomial_status hc' h1' (a := a) (b := b)
  have hacc : ValidPoly c xs a b → polyBound c a b ≤ 2 ^ 899 →
      value b.toBits - value a.toBits ≤ 2 ^ 899 →
      (value b.toBits - value a.toBits + (xs.size - 1 : ℕ) / 2 ^ 1073) * polyBound c a b ≤
        2 ^ 897 → (integratePolynomial c xs a b).status = 0 :=
    fun hP hT hb hm => integratePolynomial_accepts hc' h1 hP hT hb hm
  refine ⟨hs, h3s, fun h0 => ?_, fun h1'' => ?_, hacc⟩
  · obtain ⟨hP, hC⟩ := integratePolynomial_sound hc' h1' h0
    exact ⟨hP, hC, fun hT => integratePolynomial_near hc' h1 h0 hT⟩
  · have hP : ValidPoly c xs a b := by
      by_contra hn
      have := h3s.mpr hn
      rw [h1''] at this
      exact absurd this (by decide)
    refine ⟨hP, ?_⟩
    by_contra hn
    push_neg at hn
    have := hacc hP hn.1 hn.2.1 hn.2.2
    rw [h1''] at this
    exact absurd this (by decide)

open scoped Classical in
/-- **The polynomial integrator.**  The export `integratePolynomial`, called on an array `c` of
coefficients, a mesh `xs`, and binary64 endpoints `a` and `b`, returns without a trap an interval
that satisfies `PolySpec`: an accepted result encloses the Mathlib interval integral of the
polynomial `Σₖ c[k] x^k` over `[a, b]`, with the cells' intervals that the polynomial library's
`hornerI` computes as the discharged certificates.  The call raises the allocator's top by at most
`32 (n - 1) + 224` bytes for a mesh of `n` points, and by nothing on invalid input. -/
theorem integratePolynomial_master :
    Verified.Master compiled.module compiled.tables "integratePolynomial"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ ¬ValidPoly x.1 x.2.1 x.2.2.1 x.2.2.2
        then 0 else 32 * (x.2.1.size - 1) + 224)
      (fun _ : Array Float × Array Float × Float × Float => True)
      (fun x (res : Interval) => PolySpec x.1 x.2.1 x.2.2.1 x.2.2.2 res) :=
  .of_trapFree (.ofA compiled.integratePolynomial.trapFree) nofun integratePolynomial_export
    (fun x _ _ _ h => h.mono (integratePolynomial_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (integratePolynomial_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, _⟩⟩ _ =>
      integratePolynomial_spec x.1 x.2.1 x.2.2.1 x.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)

/-! ### The midpoint rule -/

theorem integrateMidpoint_export :
    ({ name := "integrateMidpoint", funcIdx := 36 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem integrateMidpoint_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × Array Float × Float × Float) :
    compiled.integrateMidpoint.bound x ≤ 16 * x.2.2.1.size + 112 := by
  obtain ⟨xs, ts, flo, fhi, lip, a, b⟩ := x
  have := toNat_toUInt64_le flo.size
  rw [compiled.integrateMidpoint.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq] <;> omega

open scoped Classical in
/-- The allocation of `integrateMidpoint`: nothing on invalid input, `16 N + 112` bytes
otherwise. -/
theorem integrateMidpoint_alloc
    (x : Array Float × Array Float × Array Float × Array Float × Array Float × Float × Float) :
    compiled.integrateMidpoint.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMidpoint x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 then 0
      else 16 * x.2.2.1.size + 112 := by
  split_ifs with h
  · obtain ⟨xs, ts, flo, fhi, lip, a, b⟩ := x
    obtain ⟨h1, h4, h2, h3, h5, hn⟩ := h
    have hv : validMidpoint xs ts flo fhi lip a b = false := by
      cases e : validMidpoint xs ts flo fhi lip a b
      · rfl
      · exact absurd ((validMidpoint_iff h1 h2 h3 h4 h5).mp e) hn
    rw [compiled.integrateMidpoint.bound_eq, hv]
    simp
  · exact integrateMidpoint_bound_le x

/-- The relation of `integrateMidpoint_master` between the input and the result `res`.  Write `A`
and `B` for the values of `a` and `b`, `Rm = sampleRemainder`, the sum over the cells of
`lip[i] ((tᵢ - xᵢ)² + (xᵢ₊₁ - tᵢ)²) / 2`, which is `Σᵢ lip[i] hᵢ² / 4` when every `tᵢ` is its cell's
midpoint, `S = panelMag`, and `Z = valueMag`.  The status is 0, 1, or 3, and 3 exactly when the
input is not `ValidMidpoint`.  An accepted result comes from valid input, has finite ordered ends at
or beyond `panelLow - Rm` and `panelHigh + Rm`, and contains `∫ₐᵇ f` for every `f` that has
`f(ts[i])` in `[flo[i], fhi[i]]` and the Lipschitz constant `lip[i]` on each cell of positive
length; when `|A|`, `|B|`, and every `lip[i]` are at most `2^100`, its lower end lies within
`Dm = (N + 2) ((S + 2 Rm) 2^-48 + 2^-1071) + Z 2^-1073 + Rm 2^-20 + N 2^-850` of `panelLow - Rm` and
its upper end within `Dm` of `panelHigh + Rm`.  Valid input with `|A|`, `|B|`, and every `lip[i]` at most `2^100` and
`S + Z 2^-1073 ≤ 2^896` is accepted, and status 1 comes only from valid input that violates one of
these bounds. -/
def MidpointSpec (xs ts flo fhi lip : Array Float) (a b : Float) (res : Interval) : Prop :=
  let A := value a.toBits
  let B := value b.toBits
  let Rm := sampleRemainder xs ts lip flo.size
  let N := flo.size
  let S := panelMag xs flo fhi
  let Z := valueMag flo fhi
  let Dm := (N + 2) * ((S + 2 * Rm) / 2 ^ 48 + 1 / 2 ^ 1071) + Z / 2 ^ 1073 + Rm / 2 ^ 20 +
    N / 2 ^ 850
  let bounds := |A| ≤ 2 ^ 100 ∧ |B| ≤ 2 ^ 100 ∧ (∀ i < flo.size, value lip[i]!.toBits ≤ 2 ^ 100) ∧
    S + Z / 2 ^ 1073 ≤ 2 ^ 896
  (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
  (res.status = 3 ↔ ¬ValidMidpoint xs ts flo fhi lip a b) ∧
  (res.status = 0 → ValidMidpoint xs ts flo fhi lip a b ∧ Finite res.lo.toBits ∧
    Finite res.hi.toBits ∧ value res.lo.toBits ≤ value res.hi.toBits ∧
    (∀ f : ℝ → ℝ, SampleBounds f xs ts flo fhi lip → Contains res (∫ t in A..B, f t)) ∧
    value res.lo.toBits ≤ panelLow xs flo - Rm ∧ panelHigh xs flo fhi + Rm ≤ value res.hi.toBits ∧
    (|A| ≤ 2 ^ 100 → |B| ≤ 2 ^ 100 → (∀ i < flo.size, value lip[i]!.toBits ≤ 2 ^ 100) →
      |value res.lo.toBits - (panelLow xs flo - Rm)| ≤ Dm ∧
      |value res.hi.toBits - (panelHigh xs flo fhi + Rm)| ≤ Dm)) ∧
  (res.status = 1 → ValidMidpoint xs ts flo fhi lip a b ∧ ¬bounds) ∧
  (ValidMidpoint xs ts flo fhi lip a b → bounds → res.status = 0)

/-- `MidpointSpec` holds of the native function for arrays of fewer than `2^29` elements. -/
theorem integrateMidpoint_spec (xs ts flo fhi lip : Array Float) (a b : Float)
    (h1 : xs.size < 2 ^ 29) (h4 : ts.size < 2 ^ 29) (h2 : flo.size < 2 ^ 29)
    (h3 : fhi.size < 2 ^ 29) (h5 : lip.size < 2 ^ 29) :
    MidpointSpec xs ts flo fhi lip a b (integrateMidpoint xs ts flo fhi lip a b) := by
  have g : ∀ {m : ℕ}, m < 2 ^ 29 → m < 2 ^ 64 := fun h => h.trans (by norm_num)
  obtain ⟨hs, h3s⟩ := integrateMidpoint_status (g h1) (g h2) (g h3) (g h4) (g h5)
    (a := a) (b := b)
  have hacc : ValidMidpoint xs ts flo fhi lip a b →
      (|value a.toBits| ≤ 2 ^ 100 ∧ |value b.toBits| ≤ 2 ^ 100 ∧
        (∀ i < flo.size, value lip[i]!.toBits ≤ 2 ^ 100) ∧
        panelMag xs flo fhi + valueMag flo fhi / 2 ^ 1073 ≤ 2 ^ 896) →
      (integrateMidpoint xs ts flo fhi lip a b).status = 0 :=
    fun hV ⟨ha, hb, hl, hm⟩ => integrateMidpoint_accepts (g h1) h2 (g h3) (g h4) (g h5) hV ha hb hl hm
  refine ⟨hs, h3s, fun h0 => ?_, fun h1' => ?_, hacc⟩
  · obtain ⟨hV, hc⟩ := integrateMidpoint_sound (g h1) (g h2) (g h3) (g h4) (g h5) h0
    obtain ⟨f1, f2, o, l, u⟩ := integrateMidpoint_ends (g h1) (g h2) (g h3) (g h4) (g h5) h0
    exact ⟨hV, f1, f2, o, hc, l, u, fun ha hb hl =>
      integrateMidpoint_near (g h1) h2 (g h3) (g h4) (g h5) h0 ha hb hl⟩
  · have hV : ValidMidpoint xs ts flo fhi lip a b := by
      by_contra hn
      have := h3s.mpr hn
      rw [h1'] at this
      exact absurd this (by decide)
    refine ⟨hV, fun hbd => ?_⟩
    have := hacc hV hbd
    rw [h1'] at this
    exact absurd this (by decide)

open scoped Classical in
/-- **The midpoint rule.**  The export `integrateMidpoint`, called on a mesh `xs`, sample points
`ts`, the arrays `flo` and `fhi` of intervals of the integrand at the sample points, the Lipschitz
constants `lip`, and binary64 endpoints `a` and `b`, returns without a trap an interval that
satisfies `MidpointSpec`: an accepted result encloses the Mathlib interval integral `∫ₐᵇ f` of every
integrand with those values and Lipschitz constants on the cells of positive length, through the
remainder `Σᵢ lip[i] ((tᵢ - xᵢ)² + (xᵢ₊₁ - tᵢ)²) / 2`, which is `Σᵢ lip[i] hᵢ² / 4` at the
midpoints.  The call raises the allocator's top by at most `16 N + 112` bytes for `N` cells, and by
nothing on invalid input. -/
theorem integrateMidpoint_master :
    Verified.Master compiled.module compiled.tables "integrateMidpoint"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMidpoint x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 then 0
        else 16 * x.2.2.1.size + 112)
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Float ×
          Float => True)
      (fun x (res : Interval) =>
        MidpointSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 res) :=
  .of_trapFree (.ofA compiled.integrateMidpoint.trapFree) nofun integrateMidpoint_export
    (fun x _ _ _ h => h.mono (integrateMidpoint_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (integrateMidpoint_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, ⟨_, _, _, ⟨_, _, h5⟩, _⟩⟩⟩⟩⟩ _ =>
      integrateMidpoint_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)
        (by simpa using h5.values.size_lt_memory32)

#print axioms integratePanels_master
#print axioms integratePanels_sound
#print axioms integratePanels_ends
#print axioms integratePanels_near
#print axioms integratePanels_accepts
#print axioms integratePolynomial_master
#print axioms integratePolynomial_sound
#print axioms integratePolynomial_near
#print axioms integratePolynomial_accepts
#print axioms integral_eq_width_mul
#print axioms mesh_mean
#print axioms panel_contains
#print axioms loop_panels_contains
#print axioms integral_panels
#print axioms integral_mem_panels
#print axioms integrateMidpoint_master
#print axioms integrateMidpoint_sound
#print axioms integrateMidpoint_ends
#print axioms integrateMidpoint_accepts
#print axioms integrateMidpoint_near
#print axioms sample_remainder
#print axioms sample_mesh

end Library.Numerics.Integration
