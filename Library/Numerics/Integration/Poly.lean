module

public import Library.Numerics.Integration.Accept
public import Library.Numerics.Polynomial.IntervalProof
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
The integral of a polynomial with discharged cell certificates.  `integratePolynomial` computes the
interval of the polynomial `p(x) = Σₖ c[k] x^k` on each cell with the polynomial library's
`hornerI`, whose theorem `hornerI_encloses` states that the interval contains `p(t)` for every `t`
of the cell (`polyCell_contains`).  These intervals are therefore a valid mesh's intervals with
`p` within them on every cell, so `integratePanels_sound` applies with no premise on the integrand:
an accepted result contains `∫ₐᵇ p` (`integratePolynomial_sound`).  `hornerI_bounded` restates the
bound that the proof of `hornerI_accepts` establishes on the ends of `hornerI`'s result, which the
acceptance theorem `integratePolynomial_accepts` passes to `integratePanels_accepts`.
-/

namespace Library.Numerics.Integration

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.Polynomial
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

set_option exponentiation.threshold 4096

/-! ### The interval Horner rule -/

/-- The ends of `hornerI a X` are bounded by `(1 + 2^-51)^(2n) Σᵢ (|aᵢ| + 2^-1072) w^i` with
`w = max(1, |X.lo|, |X.hi|)`, when that bound is at most `2^899`: the bound that the proof of
`Library.Numerics.Polynomial.hornerI_accepts` establishes. -/
theorem hornerI_bounded (a : Array Float) (X : Interval) (hs : a.size < 2 ^ 64)
    (hX : X.status = 0) (hlo : Finite X.lo.toBits) (hhi : Finite X.hi.toBits)
    (ha : ∀ w ∈ a, Finite w.toBits)
    (hT : (1 + 1 / 2 ^ 51) ^ (2 * degree a) *
      raisedSum a (max 1 (max |value X.lo.toBits| |value X.hi.toBits|)) ≤ 2 ^ 899) :
    Bounded (hornerI a X) ((1 + 1 / 2 ^ 51) ^ (2 * degree a) *
      raisedSum a (max 1 (max |value X.lo.toBits| |value X.hi.toBits|))) := by
  rcases Nat.eq_zero_or_pos a.size with h0 | h0
  · have hz : a.size.toUInt64 = 0 := by rw [h0]; rfl
    have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
    simp only [hornerI, hX', hz, beq_self_eq_true, ite_true]
    have hr : raisedSum a (max 1 (max |value X.lo.toBits| |value X.hi.toBits|)) = 0 := by
      simp [raisedSum, h0]
    rw [hr, mul_zero]
    have := point_bounded (f := 0.0) zero_lit_value.1
    rwa [zero_lit_value.2, abs_zero] at this
  set W := max |value X.lo.toBits| |value X.hi.toBits|
  have hW : 0 ≤ W := (abs_nonneg _).trans (le_max_left _ _)
  have hXb : Bounded X W := ⟨hX, hlo, hhi, le_max_left _ _, le_max_right _ _⟩
  have hget : ∀ i ≤ a.size - 1, Finite a[i]!.toBits := fun i hi => by
    rw [getElem!_pos a i (by omega)]; exact ha _ (Array.getElem_mem (by omega))
  have hk : ∀ k ≤ a.size - 1, rho ^ (2 * k) * hseq (raised a) (a.size - 1) W k ≤
      (1 + 1 / 2 ^ 51) ^ (2 * degree a) * raisedSum a (max 1 W) := fun k hk => by
    have h1 := hseq_raised_le a h0 hW hk
    have h2 : rho ^ (2 * k) ≤ (1 + 1 / 2 ^ 51) ^ (2 * degree a) :=
      (pow_le_pow_right₀ one_le_rho (by unfold degree; omega)).trans (rho_pow_le _)
    have h3 := hseq_raised_nonneg a (a.size - 1) hW k
    exact mul_le_mul h2 h1 h3 (by positivity)
  rw [hornerI_eq a X hX h0 hs]
  exact (hIstate_bounded a X hXb hget (fun k hk' => (hk k hk').trans hT) _ le_rfl).mono
    (hk _ le_rfl)

theorem raisedSum_mono (a : Array Float) {w w' : ℝ} (hw : 0 ≤ w) (h : w ≤ w') :
    raisedSum a w ≤ raisedSum a w' :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h i)
    (by positivity)

/-! ### The cells -/

theorem coeffsFinite_iff {c : Array Float} (h : c.size < 2 ^ 64) :
    coeffsFinite c = true ↔ ∀ i < c.size, Finite c[i]!.toBits := by
  unfold coeffsFinite
  rw [LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [ofNat_toNat (hk.trans h), finite_iff]

theorem cellsOk_iff {c xs : Array Float} {n : UInt64} :
    cellsOk c xs n = true ↔ ∀ k < n.toNat, (polyCell c xs[k]! xs[k + 1]!).status = 0 := by
  unfold cellsOk
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [ofNat_toNat (by omega), ofNat_succ_toNat (by omega), beq_iff_eq]

/-- An accepted interval of the polynomial on a cell `[x, y]` of finite ends contains `p(t)` for
every `t` of the cell. -/
theorem polyCell_contains {c : Array Float} {x y : Float} (hc : c.size < 2 ^ 64)
    (hx : Finite x.toBits) (hy : Finite y.toBits) (h : (polyCell c x y).status = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (value x.toBits) (value y.toBits)) :
    Contains (polyCell c x y) ((poly c).eval t) :=
  hornerI_encloses c ⟨0, x, y⟩ hc (fun _ => ⟨rfl, hx, hy, ht.1, ht.2⟩) h

/-- The array of the lower ends of the polynomial's intervals on the first `n` cells. -/
abbrev polyLo (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (polyCell c xs[i.toNat]! xs[(i + 1).toNat]!).lo

/-- The array of the upper ends of the polynomial's intervals on the first `n` cells. -/
abbrev polyHi (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (polyCell c xs[i.toNat]! xs[(i + 1).toNat]!).hi

theorem polyLo_get {c xs : Array Float} {n : UInt64} {j : ℕ} (hj : j < n.toNat) :
    (polyLo c xs n)[j]! = (polyCell c xs[j]! xs[j + 1]!).lo := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [polyLo, LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]

theorem polyHi_get {c xs : Array Float} {n : UInt64} {j : ℕ} (hj : j < n.toNat) :
    (polyHi c xs n)[j]! = (polyCell c xs[j]! xs[j + 1]!).hi := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [polyHi, LeanExe.Dialect.build_get hj, ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]

/-- For a mesh whose cells' polynomial intervals are accepted, those intervals form valid input of
`integratePanels`, and the polynomial lies within them on every cell. -/
theorem poly_mesh {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) (hN : ValidNodes xs a b)
    (hok : ∀ k < xs.size - 1, (polyCell c xs[k]! xs[k + 1]!).status = 0) :
    let n := xs.size.toUInt64 - 1
    ValidMesh xs (polyLo c xs n) (polyHi c xs n) a b ∧
      CellBounds (fun t => (poly c).eval t) xs (polyLo c xs n) (polyHi c xs n) := by
  intro n
  have h0 := hN.1
  have hn : n.toNat = xs.size - 1 := Library.Numerics.Polynomial.toNat_sub_one h1 h0
  have hs1 : (polyLo c xs n).size = xs.size - 1 := by
    rw [polyLo, LeanExe.Dialect.build_size, hn]
  have hs2 : (polyHi c xs n).size = xs.size - 1 := by
    rw [polyHi, LeanExe.Dialect.build_size, hn]
  have cont : ∀ k < xs.size - 1, ∀ t ∈ Set.Icc (node xs k) (node xs (k + 1)),
      Contains (polyCell c xs[k]! xs[k + 1]!) ((poly c).eval t) := fun k hk t ht =>
    polyCell_contains hc (hN.2.2.2.1 k (by omega)) (hN.2.2.2.1 (k + 1) (by omega)) (hok k hk) ht
  have hget : ∀ k < xs.size - 1, (polyLo c xs n)[k]! = (polyCell c xs[k]! xs[k + 1]!).lo ∧
      (polyHi c xs n)[k]! = (polyCell c xs[k]! xs[k + 1]!).hi := fun k hk =>
    ⟨polyLo_get (by rw [hn]; exact hk), polyHi_get (by rw [hn]; exact hk)⟩
  refine ⟨⟨by rw [hs1]; omega, by rw [hs1, hs2], hN, fun i hi => ?_⟩, fun i hi _ t ht => ?_⟩
  · rw [hs1] at hi
    obtain ⟨e1, e2⟩ := hget i hi
    have hle := hN.2.2.2.2.2.2 i (by omega)
    obtain ⟨-, f1, f2, l1, l2⟩ := cont i hi (node xs i) ⟨le_rfl, hle⟩
    rw [e1, e2]
    exact ⟨f1, f2, l1.trans l2⟩
  · rw [hs1] at hi
    obtain ⟨e1, e2⟩ := hget i hi
    obtain ⟨-, -, -, l1, l2⟩ := cont i hi t ht
    rw [e1, e2]
    exact ⟨l1, l2⟩

/-! ### The result -/

/-- Valid input of the polynomial integrator: a mesh of `[a, b]` and finite coefficients. -/
def ValidPoly (c xs : Array Float) (a b : Float) : Prop :=
  ValidNodes xs a b ∧ ∀ i < c.size, Finite c[i]!.toBits

theorem validPoly_iff {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) :
    (validNodes xs a b && coeffsFinite c) = true ↔ ValidPoly c xs a b := by
  rw [Bool.and_eq_true, validNodes_iff h1, coeffsFinite_iff hc]
  rfl

theorem integratePolynomial_eq (c xs : Array Float) (a b : Float) :
    integratePolynomial c xs a b =
      if validNodes xs a b && coeffsFinite c then
        if cellsOk c xs (xs.size.toUInt64 - 1) then
          integratePanels xs (polyLo c xs (xs.size.toUInt64 - 1))
            (polyHi c xs (xs.size.toUInt64 - 1)) a b
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

/-- On valid input whose cells' intervals are accepted, the result is `integratePanels` on a valid
mesh with the polynomial within the cells' intervals. -/
theorem integratePolynomial_of_cells {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) (hv : (validNodes xs a b && coeffsFinite c) = true)
    (hok : cellsOk c xs (xs.size.toUInt64 - 1) = true) :
    let n := xs.size.toUInt64 - 1
    integratePolynomial c xs a b = integratePanels xs (polyLo c xs n) (polyHi c xs n) a b ∧
      ValidMesh xs (polyLo c xs n) (polyHi c xs n) a b ∧
      CellBounds (fun t => (poly c).eval t) xs (polyLo c xs n) (polyHi c xs n) := by
  intro n
  have hP := (validPoly_iff hc h1).mp hv
  have hn : n.toNat = xs.size - 1 := Library.Numerics.Polynomial.toNat_sub_one h1 hP.1.1
  have hok' := cellsOk_iff.mp hok
  rw [hn] at hok'
  exact ⟨by rw [integratePolynomial_eq, ite_eq_left hv, ite_eq_left hok], poly_mesh hc h1 hP.1 hok'⟩

theorem poly_sizes (c xs : Array Float) :
    (polyLo c xs (xs.size.toUInt64 - 1)).size < 2 ^ 64 ∧
      (polyHi c xs (xs.size.toUInt64 - 1)).size < 2 ^ 64 := by
  have := (xs.size.toUInt64 - 1).toNat_lt
  exact ⟨by rw [polyLo, LeanExe.Dialect.build_size]; exact this,
    by rw [polyHi, LeanExe.Dialect.build_size]; exact this⟩

/-- The status of `integratePolynomial` is 0, 1, or 3, and it is 3 exactly for input that is not
`ValidPoly`, for arrays of fewer than `2^64` elements. -/
theorem integratePolynomial_status {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) :
    let res := integratePolynomial c xs a b
    (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧ (res.status = 3 ↔ ¬ValidPoly c xs a b) := by
  dsimp only
  rw [← validPoly_iff hc h1]
  cases hv : (validNodes xs a b && coeffsFinite c)
  · rw [integratePolynomial_eq, hv]; simp
  · cases hok : cellsOk c xs (xs.size.toUInt64 - 1)
    · rw [integratePolynomial_eq, hv, hok]; simp
    · obtain ⟨e, hM, -⟩ := integratePolynomial_of_cells hc h1 hv hok
      rw [e]
      obtain ⟨s1, s2⟩ := poly_sizes c xs
      obtain ⟨hs, h3⟩ := integratePanels_status h1 s1 s2 (a := a) (b := b)
      simp only [not_true_eq_false, iff_false]
      rcases hs with h | h | h
      · exact ⟨.inl h, by rw [h]; decide⟩
      · exact ⟨.inr (.inl h), by rw [h]; decide⟩
      · exact absurd hM (h3.mp h)

/-- **Soundness with a discharged certificate.**  An accepted result comes from valid input and
contains `∫ₐᵇ p` for the polynomial `p(x) = Σₖ c[k] x^k`, with no premise on the integrand. -/
theorem integratePolynomial_sound {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) (h : (integratePolynomial c xs a b).status = 0) :
    ValidPoly c xs a b ∧
      Contains (integratePolynomial c xs a b)
        (∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t) := by
  cases hv : (validNodes xs a b && coeffsFinite c)
  · rw [integratePolynomial_eq, hv] at h; simp at h
  · cases hok : cellsOk c xs (xs.size.toUInt64 - 1)
    · rw [integratePolynomial_eq, hv, hok] at h; simp at h
    · obtain ⟨e, -, hcb⟩ := integratePolynomial_of_cells hc h1 hv hok
      obtain ⟨s1, s2⟩ := poly_sizes c xs
      rw [e] at h ⊢
      obtain ⟨-, hs⟩ := integratePanels_sound h1 s1 s2 h
      exact ⟨(validPoly_iff hc h1).mp hv,
        hs _ ((Polynomial.continuous _).intervalIntegrable _ _) hcb⟩

/-- `(1 + 2^-51)^(2n) Σᵢ (|c[i]| + 2^-1072) w^i` with `w = max(1, |a|, |b|)`: a bound on the ends of
the polynomial's interval on every cell of a mesh of `[a, b]`. -/
noncomputable def polyBound (c : Array Float) (a b : Float) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ (2 * degree c) *
    raisedSum c (max 1 (max |value a.toBits| |value b.toBits|))

/-- On a mesh of valid input with `T = polyBound ≤ 2^899`, the polynomial's interval on every cell
is accepted, with ends of magnitude at most `T`. -/
theorem poly_cell_bounds {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (hP : ValidPoly c xs a b) (hT : polyBound c a b ≤ 2 ^ 899) :
    ∀ k < xs.size - 1, Bounded (polyCell c xs[k]! xs[k + 1]!) (polyBound c a b) := by
  obtain ⟨hN, hcf⟩ := hP
  have hmono : ∀ i < xs.size - 1, node xs i ≤ node xs (i + 1) := nodes_mono hN
  have hA : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hB : node xs (xs.size - 1) = value b.toBits := hN.2.2.2.2.2.1
  intro k hk
  have fk := hN.2.2.2.1 k (by omega)
  have fk1 := hN.2.2.2.1 (k + 1) (by omega)
  have l1 : value a.toBits ≤ node xs k := hA ▸ seq_mono hmono (Nat.zero_le k) (by omega)
  have l2 : node xs (k + 1) ≤ value b.toBits := hB ▸ seq_mono hmono (by omega) le_rfl
  have l3 := hmono k hk
  have hw : max 1 (max |node xs k| |node xs (k + 1)|) ≤
      max 1 (max |value a.toBits| |value b.toBits|) := by
    have e1 : |node xs k| ≤ max |value a.toBits| |value b.toBits| :=
      abs_le_max_abs_abs l1 (l3.trans l2)
    have e2 : |node xs (k + 1)| ≤ max |value a.toBits| |value b.toBits| :=
      abs_le_max_abs_abs (l1.trans l3) l2
    exact max_le_max le_rfl (max_le e1 e2)
  have hle : (1 + 1 / 2 ^ 51) ^ (2 * degree c) *
      raisedSum c (max 1 (max |node xs k| |node xs (k + 1)|)) ≤ polyBound c a b :=
    mul_le_mul_of_nonneg_left (raisedSum_mono c (by positivity) hw) (by positivity)
  have hcw : ∀ w ∈ c, Finite w.toBits := fun w hw' => by
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hw'
    have := hcf i hi
    rwa [getElem!_pos c i hi] at this
  exact (hornerI_bounded c ⟨0, xs[k]!, xs[k + 1]!⟩ hc rfl fk fk1 hcw (hle.trans hT)).mono hle

/-- With the cells' intervals bounded by `T`, the sum's magnitudes are at most `(b - a) T` and
`N T`, and `panelHigh - panelLow` at most `2 (b - a) T`. -/
theorem poly_mags {c xs : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hN : ValidNodes xs a b)
    (hcell : ∀ k < xs.size - 1, Bounded (polyCell c xs[k]! xs[k + 1]!) (polyBound c a b)) :
    let n := xs.size.toUInt64 - 1
    let L := polyLo c xs n
    let U := polyHi c xs n
    panelMag xs L U ≤ (value b.toBits - value a.toBits) * polyBound c a b ∧
      valueMag L U ≤ (xs.size - 1 : ℕ) * polyBound c a b ∧
      panelHigh xs L U - panelLow xs L ≤ 2 * ((value b.toBits - value a.toBits) * polyBound c a b) := by
  intro n L U
  have h0 := hN.1
  have hmono : ∀ i < xs.size - 1, node xs i ≤ node xs (i + 1) := nodes_mono hN
  have hA : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hB : node xs (xs.size - 1) = value b.toBits := hN.2.2.2.2.2.1
  have hn : n.toNat = xs.size - 1 := Library.Numerics.Polynomial.toNat_sub_one h1 h0
  have hsz : L.size = xs.size - 1 := by
    show (polyLo c xs n).size = _
    rw [polyLo, LeanExe.Dialect.build_size, hn]
  have hget : ∀ k < xs.size - 1, |value L[k]!.toBits| ≤ polyBound c a b ∧
      |value U[k]!.toBits| ≤ polyBound c a b := fun k hk => by
    show |value (polyLo c xs n)[k]!.toBits| ≤ _ ∧ |value (polyHi c xs n)[k]!.toBits| ≤ _
    rw [polyLo_get (by rw [hn]; exact hk), polyHi_get (by rw [hn]; exact hk)]
    exact ⟨(hcell k hk).2.2.2.1, (hcell k hk).2.2.2.2⟩
  have tele : ∑ i ∈ Finset.range (xs.size - 1), width xs i = value b.toBits - value a.toBits := by
    rw [show (∑ i ∈ Finset.range (xs.size - 1), width xs i) =
        ∑ i ∈ Finset.range (xs.size - 1), (node xs (i + 1) - node xs i) from rfl,
      Finset.sum_range_sub (node xs), hA, hB]
  have hwid : ∀ i ∈ Finset.range (xs.size - 1), 0 ≤ width xs i := fun i hi =>
    sub_nonneg.mpr (hmono i (Finset.mem_range.mp hi))
  refine ⟨?_, ?_, ?_⟩
  · unfold panelMag
    rw [hsz]
    calc _ ≤ ∑ i ∈ Finset.range (xs.size - 1), width xs i * polyBound c a b :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (max_le (hget i (Finset.mem_range.mp hi)).1 (hget i (Finset.mem_range.mp hi)).2)
            (hwid i hi)
      _ = _ := by rw [← Finset.sum_mul, tele]
  · unfold valueMag
    rw [hsz]
    calc _ ≤ ∑ i ∈ Finset.range (xs.size - 1), polyBound c a b :=
          Finset.sum_le_sum fun i hi =>
            max_le (hget i (Finset.mem_range.mp hi)).1 (hget i (Finset.mem_range.mp hi)).2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · unfold panelHigh panelLow
    rw [hsz, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.range (xs.size - 1), width xs i * (2 * polyBound c a b) :=
          Finset.sum_le_sum fun i hi => by
            have g := hget i (Finset.mem_range.mp hi)
            rw [← mul_sub]
            refine mul_le_mul_of_nonneg_left ?_ (hwid i hi)
            have := abs_le.mp g.1
            have := abs_le.mp g.2
            linarith
      _ = _ := by rw [← Finset.sum_mul, tele]; ring

/-- **Acceptance.**  Valid input with fewer than `2^29` points, `T = polyBound ≤ 2^899`,
`b - a ≤ 2^899`, and `(b - a + N 2^-1073) T ≤ 2^897` for `N` cells is accepted. -/
theorem integratePolynomial_accepts {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 29) (hP : ValidPoly c xs a b) (hT : polyBound c a b ≤ 2 ^ 899)
    (hb : value b.toBits - value a.toBits ≤ 2 ^ 899)
    (hm : (value b.toBits - value a.toBits + (xs.size - 1 : ℕ) / 2 ^ 1073) * polyBound c a b ≤
      2 ^ 897) :
    (integratePolynomial c xs a b).status = 0 := by
  have h1' : xs.size < 2 ^ 64 := h1.trans (by norm_num)
  have hcell := poly_cell_bounds hc hP hT
  obtain ⟨hN, hcf⟩ := hP
  have h0 := hN.1
  have hok : cellsOk c xs (xs.size.toUInt64 - 1) = true := by
    rw [cellsOk_iff, Library.Numerics.Polynomial.toNat_sub_one h1' h0]
    exact fun k hk => (hcell k hk).1
  have hv : (validNodes xs a b && coeffsFinite c) = true := (validPoly_iff hc h1').mpr ⟨hN, hcf⟩
  obtain ⟨e, hM, -⟩ := integratePolynomial_of_cells hc h1' hv hok
  obtain ⟨-, s2⟩ := poly_sizes c xs
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 :=
    Library.Numerics.Polynomial.toNat_sub_one h1' h0
  have hsz : (polyLo c xs (xs.size.toUInt64 - 1)).size = xs.size - 1 := by
    rw [polyLo, LeanExe.Dialect.build_size, hn]
  obtain ⟨hS, hZ, -⟩ := poly_mags h1' hN hcell
  rw [e]
  refine integratePanels_accepts h1' (by rw [hsz]; omega) s2 hM hb ?_
  have : valueMag (polyLo c xs (xs.size.toUInt64 - 1)) (polyHi c xs (xs.size.toUInt64 - 1)) /
      2 ^ 1073 ≤ (xs.size - 1 : ℕ) / 2 ^ 1073 * polyBound c a b := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hZ (by norm_num)
  nlinarith

/-- **Distance.**  For fewer than `2^29` points and `T = polyBound ≤ 2^899`, the ends of an
accepted result lie within `2 (b - a) T + (N + 2) ((b - a) T 2^-48 + 2^-1071) + N T 2^-1073` of
`∫ₐᵇ p`, for `N` cells.  The bound is measured against the magnitude `T` of `p` on `[a, b]` and
does not shrink as the mesh is refined; it excludes only results much wider than `(b - a) T`. -/
theorem integratePolynomial_near {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 29) (h : (integratePolynomial c xs a b).status = 0)
    (hT : polyBound c a b ≤ 2 ^ 899) :
    let res := integratePolynomial c xs a b
    let I := ∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t
    let BA := value b.toBits - value a.toBits
    let T := polyBound c a b
    let N := xs.size - 1
    let E := 2 * (BA * T) + (N + 2) * (BA * T / 2 ^ 48 + 1 / 2 ^ 1071) + N * T / 2 ^ 1073
    |value res.lo.toBits - I| ≤ E ∧ |value res.hi.toBits - I| ≤ E := by
  dsimp only
  have h1' : xs.size < 2 ^ 64 := h1.trans (by norm_num)
  obtain ⟨hP, -⟩ := integratePolynomial_sound hc h1' h
  have hcell := poly_cell_bounds hc hP hT
  obtain ⟨hN, hcf⟩ := hP
  have h0 := hN.1
  have hok : cellsOk c xs (xs.size.toUInt64 - 1) = true := by
    rw [cellsOk_iff, Library.Numerics.Polynomial.toNat_sub_one h1' h0]
    exact fun k hk => (hcell k hk).1
  have hv : (validNodes xs a b && coeffsFinite c) = true := (validPoly_iff hc h1').mpr ⟨hN, hcf⟩
  obtain ⟨e, hM, hcb⟩ := integratePolynomial_of_cells hc h1' hv hok
  obtain ⟨-, s2⟩ := poly_sizes c xs
  have hn : (xs.size.toUInt64 - 1).toNat = xs.size - 1 :=
    Library.Numerics.Polynomial.toNat_sub_one h1' h0
  have hsz : (polyLo c xs (xs.size.toUInt64 - 1)).size = xs.size - 1 := by
    rw [polyLo, LeanExe.Dialect.build_size, hn]
  obtain ⟨hS, hZ, hW⟩ := poly_mags h1' hN hcell
  rw [e] at h ⊢
  obtain ⟨dl, dh⟩ := integratePanels_near h1' (by rw [hsz]; omega) s2 h
  obtain ⟨il, ih⟩ := integral_mem_panels hM ((Polynomial.continuous _).intervalIntegrable _ _) hcb
  obtain ⟨-, -, -, el, eh⟩ := integratePanels_ends h1' (poly_sizes c xs).1 s2 h
  rw [hsz] at dl dh
  have hT0 : 0 ≤ polyBound c a b := by
    unfold polyBound raisedSum
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)
  set L := panelLow xs (polyLo c xs (xs.size.toUInt64 - 1))
  set U := panelHigh xs (polyLo c xs (xs.size.toUInt64 - 1)) (polyHi c xs (xs.size.toUInt64 - 1))
  set S := panelMag xs (polyLo c xs (xs.size.toUInt64 - 1)) (polyHi c xs (xs.size.toUInt64 - 1))
  set Z := valueMag (polyLo c xs (xs.size.toUInt64 - 1)) (polyHi c xs (xs.size.toUInt64 - 1))
  set I := ∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t
  set BA := value b.toBits - value a.toBits
  set T := polyBound c a b
  have hNn : (0 : ℝ) ≤ ((xs.size - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD : ((xs.size - 1 : ℕ) + 2 : ℝ) * (S / 2 ^ 48 + 1 / 2 ^ 1071) + Z / 2 ^ 1073 ≤
      ((xs.size - 1 : ℕ) + 2 : ℝ) * (BA * T / 2 ^ 48 + 1 / 2 ^ 1071) +
        (xs.size - 1 : ℕ) * T / 2 ^ 1073 := by
    have t1 : S / 2 ^ 48 ≤ BA * T / 2 ^ 48 := div_le_div_of_nonneg_right hS (by norm_num)
    have t2 : Z / 2 ^ 1073 ≤ (xs.size - 1 : ℕ) * T / 2 ^ 1073 :=
      div_le_div_of_nonneg_right hZ (by norm_num)
    have t3 : (0 : ℝ) ≤ ((xs.size - 1 : ℕ) + 2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right t1 (1 / 2 ^ 1071)) t3]
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [abs_le.mp dl]
  · rw [abs_le]
    constructor <;> nlinarith [abs_le.mp dh]

end Library.Numerics.Integration
