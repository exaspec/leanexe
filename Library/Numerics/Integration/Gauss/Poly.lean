module

public import Library.Numerics.Integration.Gauss.Proof

@[expose] public section

/-!
The node enclosures and the polynomial form of the two-point rule.  `gaussNodes_spec` states the
statuses of `gaussNodes` and that its intervals contain the exact nodes of every cell, so that
intervals of an integrand on them discharge the premise on the values in `GaussBounds`.
`gaussPolynomial_sound` discharges that premise for a polynomial with `hornerI`, leaving only the
bound of the fourth derivative, and `gaussPolynomial_cubic` removes that bound for a polynomial of
degree at most 3, whose fourth derivative is 0.
-/

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)
open CodeLib.IEEE64 (value Finite)
open MeasureTheory Set

/-! ### Indices of the nodes -/

theorem node_index {i : ℕ} (hi : i < 2 ^ 32) (s : Bool) :
    (UInt64.ofNat (2 * i + if s then 1 else 0) / 2).toNat = i ∧
      (UInt64.ofNat (2 * i + if s then 1 else 0) / 2 + 1).toNat = i + 1 ∧
      (UInt64.ofNat (2 * i + if s then 1 else 0) % 2 == 1) = s := by
  have hj : (UInt64.ofNat (2 * i + if s then 1 else 0)).toNat = 2 * i + if s then 1 else 0 :=
    ofNat_toNat (by split_ifs <;> omega)
  have hd : (UInt64.ofNat (2 * i + if s then 1 else 0) / 2).toNat = i := by
    rw [UInt64.toNat_div, hj]; simp; split_ifs <;> omega
  refine ⟨hd, ?_, ?_⟩
  · rw [UInt64.toNat_add, hd]; simp; omega
  · have hm : (UInt64.ofNat (2 * i + if s then 1 else 0) % 2).toNat = if s then 1 else 0 := by
      rw [UInt64.toNat_mod, hj]; simp; split_ifs <;> omega
    cases s
    · simp only [Bool.false_eq_true, ite_false] at hm ⊢
      rw [beq_eq_false_iff_ne]
      intro he
      rw [he] at hm
      simp at hm
    · simp only [ite_true] at hm ⊢
      rw [beq_iff_eq]
      exact UInt64.toNat_inj.mp (by rw [hm]; rfl)

/-! ### The node enclosures -/

/-- At least one point, every point finite, and each at most the next. -/
def ValidPoints (xs : Array Float) : Prop :=
  0 < xs.size ∧ (∀ i < xs.size, Finite xs[i]!.toBits) ∧
    ∀ i, i + 1 < xs.size → node xs i ≤ node xs (i + 1)

theorem validPoints_iff {xs : Array Float} (h1 : xs.size < 2 ^ 64) :
    validNodes xs xs[(0 : UInt64).toNat]! xs[(xs.size.toUInt64 - 1).toNat]! = true ↔
      ValidPoints xs := by
  rw [validNodes_iff h1]
  constructor
  · rintro ⟨h0, -, -, hF, -, -, hm⟩
    exact ⟨h0, hF, hm⟩
  · rintro ⟨h0, hF, hm⟩
    have hk : (xs.size.toUInt64 - 1).toNat = xs.size - 1 := toNat_sub_one h1 h0
    refine ⟨h0, hF 0 h0, by rw [hk]; exact hF _ (by omega), hF, rfl, ?_, hm⟩
    rw [hk]
    rfl

theorem gaussNodes_eq (xs : Array Float) :
    gaussNodes xs =
      if validNodes xs xs[(0 : UInt64).toNat]! xs[(xs.size.toUInt64 - 1).toNat]! then
        if allAccepted (LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
            gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1))
            (2 * (xs.size.toUInt64 - 1)) then
          ⟨0, LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
              (LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
                gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1))[j.toNat]!.lo,
            LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
              (LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
                gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1))[j.toNat]!.hi⟩
        else ⟨1, #[], #[]⟩
      else ⟨3, #[], #[]⟩ := rfl

/-- **The node enclosures.**  `gaussNodes` has status 0, 1, or 3; status 3 exactly unless `xs` is
`ValidPoints`; empty arrays unless the status is 0; and for status 0, arrays of `2N` floats for the
`N = xs.size - 1` cells whose entries `2i` and `2i + 1` are intervals that contain the first and the
second node of cell `i`. -/
theorem gaussNodes_spec (xs : Array Float) (h1 : xs.size < 2 ^ 32) :
    let r := gaussNodes xs
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧ (r.status = 3 ↔ ¬ValidPoints xs) ∧
      (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
      (r.status = 0 → r.lo.size = 2 * (xs.size - 1) ∧ r.hi.size = 2 * (xs.size - 1) ∧
        ∀ i < xs.size - 1,
          Contains ⟨0, r.lo[2 * i]!, r.hi[2 * i]!⟩ (node1 (node xs i) (node xs (i + 1))) ∧
          Contains ⟨0, r.lo[2 * i + 1]!, r.hi[2 * i + 1]!⟩ (node2 (node xs i) (node xs (i + 1)))) := by
  intro r
  have h64 : xs.size < 2 ^ 64 := h1.trans (by norm_num)
  simp only [r]
  rw [gaussNodes_eq, ← (validPoints_iff h64).not]
  split_ifs with hv ha
  · have hP := (validPoints_iff h64).mp hv
    have hn : (2 * (xs.size.toUInt64 - 1)).toNat = 2 * (xs.size - 1) := by
      rw [UInt64.toNat_mul, toNat_sub_one h64 hP.1]; simp; omega
    refine ⟨.inl rfl, ⟨fun h => by simp at h, fun h => absurd hv h⟩, by simp, fun _ => ?_⟩
    simp only [LeanExe.Dialect.build_size, hn]
    refine ⟨trivial, trivial, fun i hi => ?_⟩
    have hacc := allAccepted_iff.mp ha
    rw [hn] at hacc
    have hc : ∀ s : Bool, Contains ⟨0,
        (LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
          (LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
            gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1))[j.toNat]!.lo)[2 * i + if s then 1 else 0]!,
        (LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
          (LeanExe.build (2 * (xs.size.toUInt64 - 1)) fun j =>
            gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1))[j.toNat]!.hi)[2 * i + if s then 1 else 0]!⟩
        (if s then node2 (node xs i) (node xs (i + 1)) else node1 (node xs i) (node xs (i + 1))) :=
      fun s => by
        have hj : 2 * i + (if s then 1 else 0) < (2 * (xs.size.toUInt64 - 1)).toNat := by
          rw [hn]; split_ifs <;> omega
        obtain ⟨d1, d2, d3⟩ := node_index (i := i) (by omega) s
        have hs := hacc _ (by rw [← hn]; exact hj)
        rw [LeanExe.Dialect.build_get hj, LeanExe.Dialect.build_get hj,
          ofNat_toNat (by rw [hn] at hj; omega), LeanExe.Dialect.build_get hj, d1, d2, d3]
        rw [LeanExe.Dialect.build_get hj, d1, d2, d3] at hs
        obtain ⟨-, f1, f2, l1, l2⟩ := gaussNode_contains (hP.2.1 i (by omega))
          (hP.2.1 (i + 1) (by omega)) s hs
        exact ⟨rfl, f1, f2, l1, l2⟩
    exact ⟨by simpa using hc false, by simpa using hc true⟩
  · exact ⟨.inr (.inl rfl), ⟨fun h => by simp at h, fun h => absurd hv h⟩, by simp,
      by simp⟩
  · exact ⟨.inr (.inr rfl), ⟨fun _ => hv, fun _ => rfl⟩, by simp, by simp⟩

/-! ### The polynomial form -/

/-- Valid input of the polynomial form. -/
def ValidGaussPoly (c xs m4 : Array Float) (a b : Float) : Prop :=
  m4.size < 2 ^ 32 ∧ xs.size = m4.size + 1 ∧ ValidNodes xs a b ∧
    (∀ i < c.size, Finite c[i]!.toBits) ∧
    ∀ i < m4.size, Finite m4[i]!.toBits ∧ 0 ≤ value m4[i]!.toBits

/-- The intervals of the polynomial on the node enclosures. -/
abbrev polyNodes (c xs : Array Float) (n : UInt64) : Array Interval :=
  LeanExe.build (2 * n) fun j =>
    hornerI c (gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1))

abbrev polyNodesLo (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build (2 * n) fun j => (polyNodes c xs n)[j.toNat]!.lo

abbrev polyNodesHi (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build (2 * n) fun j => (polyNodes c xs n)[j.toNat]!.hi

theorem gaussPolynomial_eq (c xs m4 : Array Float) (a b : Float) :
    gaussPolynomial c xs m4 a b =
      if decide (m4.size.toUInt64 < 4294967296) && xs.size.toUInt64 == m4.size.toUInt64 + 1 &&
          validNodes xs a b && coeffsFinite c &&
          LeanExe.loop m4.size.toUInt64 true
            (fun i ok => ok && (finite m4[i.toNat]! && 0.0 ≤ m4[i.toNat]!)) then
        if allAccepted (polyNodes c xs m4.size.toUInt64) (2 * m4.size.toUInt64) then
          gaussLegendre2 xs (polyNodesLo c xs m4.size.toUInt64)
            (polyNodesHi c xs m4.size.toUInt64) m4 a b
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

theorem validGaussPoly_iff {c xs m4 : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hc : c.size < 2 ^ 64) (h4 : m4.size < 2 ^ 64) :
    (decide (m4.size.toUInt64 < 4294967296) && xs.size.toUInt64 == m4.size.toUInt64 + 1 &&
        validNodes xs a b && coeffsFinite c &&
        LeanExe.loop m4.size.toUInt64 true
          (fun i ok => ok && (finite m4[i.toNat]! && 0.0 ≤ m4[i.toNat]!))) = true ↔
      ValidGaussPoly c xs m4 a b := by
  unfold ValidGaussPoly
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [validNodes_iff h1, coeffsFinite_iff hc, LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h4,
    UInt64.lt_iff_toNat_lt, toNat_toUInt64 h4]
  have m4i : ∀ i < m4.size, ((finite m4[(UInt64.ofNat i).toNat]! &&
      decide (0.0 ≤ m4[(UInt64.ofNat i).toNat]!)) = true ↔
      Finite m4[i]!.toBits ∧ 0 ≤ value m4[i]!.toBits) := fun i hi => by
    rw [ofNat_toNat (by omega), Bool.and_eq_true, finite_iff]
    constructor
    · rintro ⟨f, l⟩
      have := (float_le_of zero_lit_value.1 f).mp l
      rw [zero_lit_value.2] at this
      exact ⟨f, this⟩
    · rintro ⟨f, l⟩
      refine ⟨f, (float_le_of zero_lit_value.1 f).mpr ?_⟩
      rw [zero_lit_value.2]; exact l
  constructor
  · rintro ⟨⟨⟨⟨hn, e1⟩, hN⟩, hC⟩, hM⟩
    have hn' : m4.size < 2 ^ 32 := by simpa using hn
    refine ⟨hn', ?_, hN, hC, fun i hi => (m4i i hi).mp (hM i hi)⟩
    have := congrArg UInt64.toNat e1
    rwa [toNat_toUInt64 h1, uint_toNat_succ hn'] at this
  · rintro ⟨hn, e1, hN, hC, hM⟩
    refine ⟨⟨⟨⟨by simpa using hn, ?_⟩, hN⟩, hC⟩, fun i hi => (m4i i hi).mpr (hM i hi)⟩
    apply UInt64.toNat_inj.mp
    rw [toNat_toUInt64 h1, uint_toNat_succ hn, e1]

/-- On valid input with accepted intervals of the polynomial, those intervals contain the
polynomial at the exact nodes, and the rule's input is valid. -/
theorem polyNodes_facts {c xs m4 : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (hV : ValidGaussPoly c xs m4 a b)
    (ha : allAccepted (polyNodes c xs m4.size.toUInt64) (2 * m4.size.toUInt64) = true) :
    (polyNodesLo c xs m4.size.toUInt64).size = 2 * m4.size ∧
      (polyNodesHi c xs m4.size.toUInt64).size = 2 * m4.size ∧
      ∀ i < m4.size, ∀ s : Bool,
        Contains ⟨0, (polyNodesLo c xs m4.size.toUInt64)[2 * i + if s then 1 else 0]!,
          (polyNodesHi c xs m4.size.toUInt64)[2 * i + if s then 1 else 0]!⟩
          ((poly c).eval (if s then node2 (node xs i) (node xs (i + 1))
            else node1 (node xs i) (node xs (i + 1)))) := by
  obtain ⟨hn, hxs, hN, -, -⟩ := hV
  have hm : (2 * m4.size.toUInt64).toNat = 2 * m4.size := uint_toNat_two_mul hn
  refine ⟨by rw [polyNodesLo, LeanExe.Dialect.build_size, hm],
    by rw [polyNodesHi, LeanExe.Dialect.build_size, hm], fun i hi s => ?_⟩
  have hj : 2 * i + (if s then 1 else 0) < (2 * m4.size.toUInt64).toNat := by
    rw [hm]; split_ifs <;> omega
  obtain ⟨d1, d2, d3⟩ := node_index (i := i) (by omega) s
  have hacc := allAccepted_iff.mp ha _ hj
  have e1 : (polyNodesLo c xs m4.size.toUInt64)[2 * i + if s then 1 else 0]! =
      (hornerI c (gaussNode xs[i]! xs[i + 1]! s)).lo := by
    rw [polyNodesLo, LeanExe.Dialect.build_get hj, ofNat_toNat (by rw [hm] at hj; omega),
      polyNodes, LeanExe.Dialect.build_get hj, d1, d2, d3]
  have e2 : (polyNodesHi c xs m4.size.toUInt64)[2 * i + if s then 1 else 0]! =
      (hornerI c (gaussNode xs[i]! xs[i + 1]! s)).hi := by
    rw [polyNodesHi, LeanExe.Dialect.build_get hj, ofNat_toNat (by rw [hm] at hj; omega),
      polyNodes, LeanExe.Dialect.build_get hj, d1, d2, d3]
  rw [polyNodes, LeanExe.Dialect.build_get hj, d1, d2, d3] at hacc
  have fx := hN.2.2.2.1 i (by omega)
  have fy := hN.2.2.2.1 (i + 1) (by omega)
  have hn' := hornerI_encloses c _ hc (fun h => gaussNode_contains fx fy s h) hacc
  rw [e1, e2]
  obtain ⟨-, a1, a2, a3, a4⟩ := hn'
  refine ⟨rfl, a1, a2, ?_, ?_⟩ <;> cases s <;> simpa [node] using (by assumption)

/-- A polynomial meets `Smooth4` on every cell with its derivatives. -/
theorem poly_smooth4 (p : Polynomial ℝ) (x y : ℝ) :
    Smooth4 (fun t => p.eval t) (fun t => (Polynomial.derivative^[1] p).eval t)
      (fun t => (Polynomial.derivative^[2] p).eval t) (fun t => (Polynomial.derivative^[3] p).eval t)
      (fun t => (Polynomial.derivative^[4] p).eval t) x y := by
  have d : ∀ k : ℕ, ∀ t : ℝ, HasDerivAt (fun t => (Polynomial.derivative^[k] p).eval t)
      ((Polynomial.derivative^[k + 1] p).eval t) t := fun k t => by
    rw [Function.iterate_succ_apply']
    exact (Polynomial.derivative^[k] p).hasDerivAt t
  refine ⟨(Polynomial.continuous p).continuousOn, (Polynomial.continuous _).continuousOn,
    (Polynomial.continuous _).continuousOn, (Polynomial.continuous _).continuousOn,
    (Polynomial.continuous _).continuousOn, fun t _ => ⟨?_, d 1 t, d 2 t, d 3 t⟩⟩
  simpa using d 0 t

theorem polyNodes_ends {c xs m4 : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (hV : ValidGaussPoly c xs m4 a b)
    (ha : allAccepted (polyNodes c xs m4.size.toUInt64) (2 * m4.size.toUInt64) = true) :
    ValidGauss xs (polyNodesLo c xs m4.size.toUInt64) (polyNodesHi c xs m4.size.toUInt64) m4 a b := by
  obtain ⟨s1, s2, hf⟩ := polyNodes_facts hc hV ha
  obtain ⟨hn, hxs, hN, -, hM⟩ := hV
  refine ⟨hn, hxs, s1, s2, hN, fun j hj => ?_, hM⟩
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · have := hf i (by omega) false
    simp only [Bool.false_eq_true, ite_false, add_zero] at this
    obtain ⟨-, a1, a2, a3, a4⟩ := this
    exact ⟨a1, a2, a3.trans a4⟩
  · have := hf i (by omega) true
    simp only [ite_true] at this
    obtain ⟨-, a1, a2, a3, a4⟩ := this
    exact ⟨a1, a2, a3.trans a4⟩

/-- The status of `gaussPolynomial` is 0, 1, or 3, and it is 3 exactly for input that is not
`ValidGaussPoly`. -/
theorem gaussPolynomial_status {c xs m4 : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hc : c.size < 2 ^ 64) (h4 : m4.size < 2 ^ 64) :
    let r := gaussPolynomial c xs m4 a b
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧ (r.status = 3 ↔ ¬ValidGaussPoly c xs m4 a b) := by
  intro r
  simp only [r]
  rw [gaussPolynomial_eq, ← (validGaussPoly_iff h1 hc h4).not]
  split_ifs with hv ha
  · have hV := (validGaussPoly_iff h1 hc h4).mp hv
    have hG := polyNodes_ends hc hV ha
    obtain ⟨s1, s2, -⟩ := polyNodes_facts hc hV ha
    have hn := hV.1
    obtain ⟨hs, h3⟩ := gaussLegendre2_status (xs := xs) (flo := polyNodesLo c xs m4.size.toUInt64)
      (fhi := polyNodesHi c xs m4.size.toUInt64) (m4 := m4) (a := a) (b := b) h1
      (by rw [s1]; omega) (by rw [s2]; omega) h4
    have n3 : ¬(gaussLegendre2 xs (polyNodesLo c xs m4.size.toUInt64)
        (polyNodesHi c xs m4.size.toUInt64) m4 a b).status = 3 := fun h => h3.mp h hG
    refine ⟨?_, ⟨fun h => absurd h n3, fun h => absurd hv h⟩⟩
    rcases hs with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h n3
  · exact ⟨.inr (.inl rfl), ⟨fun h => by simp at h, fun h => absurd hv h⟩⟩
  · exact ⟨.inr (.inr rfl), ⟨fun _ => hv, fun _ => rfl⟩⟩

/-- **Soundness of the polynomial form.**  An accepted `gaussPolynomial` comes from valid input
and contains `∫ₐᵇ p` for the polynomial `p(x) = Σₖ c[k] xᵏ` whenever `|p⁗| ≤ m4[i]` on each cell. -/
theorem gaussPolynomial_sound {c xs m4 : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hc : c.size < 2 ^ 64) (h4 : m4.size < 2 ^ 64)
    (h : (gaussPolynomial c xs m4 a b).status = 0) :
    ValidGaussPoly c xs m4 a b ∧
      ((∀ i < m4.size, ∀ t ∈ Icc (node xs i) (node xs (i + 1)),
          |(Polynomial.derivative^[4] (poly c)).eval t| ≤ value m4[i]!.toBits) →
        Contains (gaussPolynomial c xs m4 a b)
          (∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t)) := by
  rw [gaussPolynomial_eq] at h ⊢
  split_ifs at h ⊢ with hv ha
  · have hV := (validGaussPoly_iff h1 hc h4).mp hv
    obtain ⟨s1, s2, hf⟩ := polyNodes_facts hc hV ha
    have hn := hV.1
    obtain ⟨-, hs⟩ := gaussLegendre2_sound h1 (by rw [s1]; omega) (by rw [s2]; omega) h4 h
    refine ⟨hV, fun hd => hs _ fun i hi _ => ?_⟩
    have e0 := hf i hi false
    have e1 := hf i hi true
    simp only [Bool.false_eq_true, ite_false, add_zero, ite_true] at e0 e1
    obtain ⟨-, -, -, l1, u1⟩ := e0
    obtain ⟨-, -, -, l2, u2⟩ := e1
    exact ⟨⟨l1, u1⟩, ⟨l2, u2⟩, _, _, _, _, poly_smooth4 (poly c) _ _, hd i hi⟩
  · simp at h
  · simp at h

theorem poly_natDegree_lt {c : Array Float} (h : c.size ≤ 4) : (poly c).natDegree < 4 := by
  unfold poly
  have : (∑ i ∈ Finset.range c.size,
      Polynomial.C (value c[i]!.toBits) * Polynomial.X ^ i).natDegree ≤ 3 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hi; omega)
  omega

/-- **The certified example.**  For a polynomial of degree at most 3, an accepted
`gaussPolynomial` contains `∫ₐᵇ p` with no premise: its fourth derivative is 0. -/
theorem gaussPolynomial_cubic {c xs m4 : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hc : c.size ≤ 4) (h4 : m4.size < 2 ^ 64) (h : (gaussPolynomial c xs m4 a b).status = 0) :
    Contains (gaussPolynomial c xs m4 a b)
      (∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t) := by
  obtain ⟨hV, hs⟩ := gaussPolynomial_sound h1 (by omega) h4 h
  refine hs fun i hi t _ => ?_
  rw [Polynomial.iterate_derivative_eq_zero (poly_natDegree_lt hc)]
  simpa using (hV.2.2.2.2 i hi).2

end Library.Numerics.Integration.Gauss
