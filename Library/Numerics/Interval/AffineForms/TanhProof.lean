module

public import Library.Numerics.Interval.AffineForms.TanhSpec
public import Library.Numerics.Interval.AffineForms.RangeProof
public import Library.Numerics.Interval.Relaxation.Proof

@[expose] public section

/-!
The forms through tanh against their relation.  `formRange_sound` places the values of each
represented function in an interval `[lⱼ, uⱼ]`, `tanhRelax_spec` gives lines
`α z + βᴸ ≤ tanh z ≤ α z + βᵁ` on it, so `|tanh z - (α z + b)|` is at most the bound of the offset
of `b` in `[βᴸ, βᵁ]` (`offset_sound`), and `formAffine_sound` with the diagonal matrix of the slopes
represents `t ↦ α F t + b` (`affineImage_slopes`); `represents_tanh` adds the two.  The
acceptance proof bounds the magnitudes of each step with `formRange_accepts`, `tanhRelax_spec`,
`offset_accepts`, `formAffine_accepts`, and `outAdd_close`.
-/

namespace Library.Numerics.Interval.AffineForms

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine Library.Numerics.Interval.Relaxation
open Library.Numerics.Polynomial (Bounded point_bounded)
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

/-! ### Real facts -/

/-- **The tanh step of the forms.**  If a form represents `t ↦ α f t + b` and
`|tanh (f t) - (α f t + b)| ≤ e` on the box, the form with the residual radius `r + e` or more
represents `t ↦ tanh (f t)`. -/
theorem represents_tanh {p : ℕ} {h : Fin p → ℝ} {c r r' α b e : ℝ} {g : Fin p → ℝ}
    {f : (Fin p → ℝ) → ℝ} (hf : Represents h c g r fun t => α * f t + b)
    (he : ∀ t : Fin p → ℝ, (∀ i, |t i| ≤ h i) → |Real.tanh (f t) - (α * f t + b)| ≤ e)
    (hr : r + e ≤ r') : Represents h c g r' fun t => Real.tanh (f t) := by
  intro t ht
  have h1 := hf t ht
  have h2 := he t ht
  have := abs_sub_le (Real.tanh (f t)) (α * f t + b) (c + ∑ i, g i * t i)
  linarith

/-! ### The arrays of the program -/

theorem slopes_get {T : Array Relax} {m : UInt64} (hm : m.toNat < 2 ^ 29) {j k : ℕ}
    (hj : j < m.toNat) (hk : k < m.toNat) :
    (slopes T m)[j * m.toNat + k]! = if j = k then T[j]!.aL else 0.0 := by
  have hmm : (m * m).toNat = m.toNat * m.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hidx : j * m.toNat + k < m.toNat * m.toNat := by nlinarith
  have h64 : j * m.toNat + k < 2 ^ 64 := by nlinarith
  unfold slopes
  rw [LeanExe.Dialect.build_get (by rw [hmm]; exact hidx)]
  obtain ⟨hmod, hdiv⟩ := Library.Numerics.Interval.AffineForms.divmod_ofNat (N' := m) rfl hk h64
  have heq : (UInt64.ofNat (j * m.toNat + k) / m == UInt64.ofNat (j * m.toNat + k) % m) = true ↔
      j = k := by
    rw [beq_iff_eq]
    constructor
    · intro h'
      have := congrArg UInt64.toNat h'
      rw [hdiv, hmod] at this
      exact this
    · intro h'; apply UInt64.toNat_inj.mp; rw [hdiv, hmod, h']
  by_cases hjk : j = k
  · rw [ite_eq_left (heq.mpr hjk), ite_eq_left hjk, hdiv]
  · rw [ite_eq_right (fun h' => hjk (heq.mp h')), ite_eq_right hjk]

theorem mat_slopes {T : Array Relax} {m : UInt64} (hm : m.toNat < 2 ^ 29) (j k : Fin m.toNat) :
    mat m.toNat m.toNat (slopes T m) j k = if j = k then value T[j.val]!.aL.toBits else 0 := by
  unfold mat
  rw [slopes_get hm j.isLt k.isLt]
  by_cases hjk : j = k
  · rw [ite_eq_left (congrArg Fin.val hjk), ite_eq_left hjk]
  · rw [ite_eq_right (fun h' => hjk (Fin.ext h')), ite_eq_right hjk, zero_lit_value.2]

/-- The affine image under the diagonal matrix of the slopes is `α_j F j t + b_j`. -/
theorem affineImage_slopes {T : Array Relax} {b : Array Float} {m : UInt64} {p : ℕ}
    (hm : m.toNat < 2 ^ 29) (F : Fin m.toNat → (Fin p → ℝ) → ℝ) (j : Fin m.toNat) :
    affineImage (slopes T m) b m.toNat m.toNat F j =
      fun t => value T[j.val]!.aL.toBits * F j t + vec m.toNat b j := by
  funext t
  unfold affineImage
  simp only [mat_slopes hm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Sums over a row of the diagonal matrix keep only the diagonal term. -/
theorem sum_slopes {T : Array Relax} {m : UInt64} (hm : m.toNat < 2 ^ 29) (j : Fin m.toNat)
    (v : Fin m.toNat → ℝ) :
    ∑ k, |mat m.toNat m.toNat (slopes T m) j k| * v k = |value T[j.val]!.aL.toBits| * v j := by
  rw [Finset.sum_eq_single j (fun k _ hk => by
    rw [mat_slopes hm, ite_eq_right (fun h => hk h.symm), abs_zero, zero_mul]) (by simp)]
  rw [mat_slopes hm, ite_eq_left rfl]

theorem relaxations_get {R : IntervalVec} {m : UInt64} {j : ℕ} (hj : j < m.toNat) :
    (relaxations R m)[j]! = tanhRelax R.lo[j]! R.hi[j]! := by
  unfold relaxations
  rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)]

theorem intercepts_get {T : Array Relax} {m : UInt64} {j : ℕ} (hj : j < m.toNat) :
    (intercepts T m)[j]! = mid T[j]!.bL T[j]!.bU := by
  unfold intercepts
  rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)]

theorem gaps_get {T : Array Relax} {b : Array Float} {m : UInt64} {j : ℕ} (hj : j < m.toNat) :
    (gaps T b m)[j]! = offset T[j]!.bL T[j]!.bU b[j]! := by
  unfold gaps
  rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)]

theorem allRelaxed_iff {T : Array Relax} {m : UInt64} :
    allRelaxed T m = true ↔ ∀ j < m.toNat, T[j]!.status = 0 := by
  unfold allRelaxed
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall₂_congr fun j hj => ?_
  rw [ofNat_toNat (hj.trans m.toNat_lt), beq_iff_eq]

theorem allChecked_iff {E : Array Checked} {m : UInt64} :
    allChecked E m = true ↔ ∀ j < m.toNat, E[j]!.status = 0 := by
  unfold allChecked
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall₂_congr fun j hj => ?_
  rw [ofNat_toNat (hj.trans m.toNat_lt), beq_iff_eq]

/-! ### The shape of the result -/

theorem formTanhWith_cases (A : FormVec) (D : Array Interval) (m : UInt64) :
    (A.status = 0 ∧ (∀ j < m.toNat, (outAdd true A.r[j]! (bound D[j]!)).status = 0) ∧
        formTanhWith A D m = ⟨0, A.c, A.g,
          LeanExe.build m fun j => (outAdd true A.r[j.toNat]! (bound D[j.toNat]!)).value⟩) ∨
      formTanhWith A D m = ⟨1, #[], #[], #[]⟩ := by
  unfold formTanhWith
  by_cases hA : (A.status == 0) = true
  · rw [ite_eq_left hA]
    dsimp only
    by_cases hE : allChecked (LeanExe.build m fun j => outAdd true A.r[j.toNat]! (bound D[j.toNat]!))
        m = true
    · rw [ite_eq_left hE]
      refine Or.inl ⟨beq_iff_eq.mp hA, fun j hj => ?_, ?_⟩
      · have := allChecked_iff.mp hE j hj
        rwa [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)] at this
      · congr 1
        apply LeanExe.Dialect.build_congr
        intro j hj
        rw [LeanExe.Dialect.build_get hj, UInt64.ofNat_toNat]
    · exact Or.inr (by rw [ite_eq_right hE])
  · exact Or.inr (by rw [ite_eq_right hA])

theorem formTanhOf_cases (c g r h : Array Float) (m p : UInt64) (R : IntervalVec) :
    (allRelaxed (relaxations R m) m = true ∧
        allAccepted (gaps (relaxations R m) (intercepts (relaxations R m) m) m) m = true ∧
        formTanhOf c g r h m p R = formTanhWith (formAffine (slopes (relaxations R m) m)
          (intercepts (relaxations R m) m) c g r h m m p)
          (gaps (relaxations R m) (intercepts (relaxations R m) m) m) m) ∨
      formTanhOf c g r h m p R = ⟨1, #[], #[], #[]⟩ := by
  unfold formTanhOf
  dsimp only
  by_cases h1 : allRelaxed (relaxations R m) m = true
  · rw [ite_eq_left h1]
    by_cases h2 : allAccepted (gaps (relaxations R m) (intercepts (relaxations R m) m) m) m = true
    · rw [ite_eq_left h2]; exact Or.inl ⟨h1, h2, rfl⟩
    · exact Or.inr (by rw [ite_eq_right h2])
  · exact Or.inr (by rw [ite_eq_right h1])

theorem formTanh_cases (c g r h : Array Float) (m p : UInt64) :
    (validForms c g r h m p = true ∧ (formRange c g r h m p).status = 0 ∧
        formTanh c g r h m p = formTanhOf c g r h m p (formRange c g r h m p)) ∨
      (validForms c g r h m p = true ∧ formTanh c g r h m p = ⟨1, #[], #[], #[]⟩) ∨
      (validForms c g r h m p = false ∧ formTanh c g r h m p = ⟨3, #[], #[], #[]⟩) := by
  unfold formTanh
  by_cases hv : validForms c g r h m p = true
  · rw [ite_eq_left hv]
    dsimp only
    by_cases hR : ((formRange c g r h m p).status == 0) = true
    · rw [ite_eq_left hR]; exact Or.inl ⟨hv, beq_iff_eq.mp hR, rfl⟩
    · exact Or.inr (Or.inl ⟨hv, by rw [ite_eq_right hR]⟩)
  · rw [ite_eq_right hv]
    exact Or.inr (Or.inr ⟨by simpa using hv, rfl⟩)

/-! ### Soundness -/

/-- The facts of the relaxation of row `j`: finite coefficients, `βᴸ ≤ b ≤ βᵁ`, and the bound of
`|tanh z - (α z + b)|` for every `z` of the row's interval. -/
theorem row_relax {l u : Float} (hle : value l.toBits ≤ value u.toBits) (hT : (tanhRelax l u).status = 0)
    (hD : (offset (tanhRelax l u).bL (tanhRelax l u).bU
      (mid (tanhRelax l u).bL (tanhRelax l u).bU)).status = 0) :
    Finite (tanhRelax l u).aL.toBits ∧ Finite (mid (tanhRelax l u).bL (tanhRelax l u).bU).toBits ∧
      Finite (bound (offset (tanhRelax l u).bL (tanhRelax l u).bU
        (mid (tanhRelax l u).bL (tanhRelax l u).bU))).toBits ∧
      ∀ z, value l.toBits ≤ z → z ≤ value u.toBits →
        |Real.tanh z - (value (tanhRelax l u).aL.toBits * z +
          value (mid (tanhRelax l u).bL (tanhRelax l u).bU).toBits)| ≤
        value (bound (offset (tanhRelax l u).bL (tanhRelax l u).bU
          (mid (tanhRelax l u).bL (tanhRelax l u).bU))).toBits := by
  obtain ⟨-, -, h0, -⟩ := tanhRelax_spec l u
  obtain ⟨fa, fbl, fbu, eU, -, hrel⟩ := h0 hT
  obtain ⟨-, -, -, -, fb, hy⟩ := offset_sound hD
  refine ⟨fa, ?_, fb, fun z z1 z2 => ?_⟩
  · have := hrel _ le_rfl hle
    rw [eU] at this
    exact (mid_mem fbl fbu (by linarith [this.1, this.2])).1
  · obtain ⟨r1, r2⟩ := hrel z z1 z2
    rw [eU] at r2
    have := hy (Real.tanh z - value (tanhRelax l u).aL.toBits * z) (by linarith) (by linarith)
    rw [show Real.tanh z - (value (tanhRelax l u).aL.toBits * z +
        value (mid (tanhRelax l u).bL (tanhRelax l u).bU).toBits) =
      Real.tanh z - value (tanhRelax l u).aL.toBits * z -
        value (mid (tanhRelax l u).bL (tanhRelax l u).bU).toBits by ring]
    exact this

/-- The clauses of an accepted result. -/
theorem formTanh_accepted {c g r h : Array Float} {m p : UInt64} (hc : c.size < 2 ^ 29)
    (hg : g.size < 2 ^ 29) (hr : r.size < 2 ^ 29) (hh : h.size < 2 ^ 29)
    (hs : (formTanh c g r h m p).status = 0) :
    let out := formTanh c g r h m p
    ValidForms c g r h m.toNat p.toNat ∧ out.c.size = m.toNat ∧ out.g.size = p.toNat * m.toNat ∧
      out.r.size = m.toNat ∧
      (∀ j < m.toNat, Finite out.c[j]!.toBits ∧ Finite out.r[j]!.toBits ∧
        0 ≤ value out.r[j]!.toBits) ∧
      (∀ e < p.toNat * m.toNat, Finite out.g[e]!.toBits) ∧
      ∀ F, RepresentsVec c g r h m.toNat p.toNat F →
        RepresentsVec out.c out.g out.r h m.toNat p.toNat fun j t => Real.tanh (F j t) := by
  intro out
  rcases formTanh_cases c g r h m p with ⟨hv, hR, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  swap
  · rw [e] at hs; exact absurd hs (by decide)
  swap
  · rw [e] at hs; exact absurd hs (by decide)
  have h64 : ∀ k : ℕ, k < 2 ^ 29 → k < 2 ^ 64 := fun k hk => hk.trans (by norm_num)
  have hV := (validForms_iff (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh)).mp hv
  have hm : m.toNat < 2 ^ 29 := by have := hV.1; omega
  set R := formRange c g r h m p with hRdef
  obtain ⟨-, Rls, Rhs, Rfin, Rsound, Rnear⟩ :=
    formRange_sound (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh) hR
  rcases formTanhOf_cases c g r h m p R with ⟨hT, hD, e2⟩ | e2
  swap
  · rw [e, e2] at hs; exact absurd hs (by decide)
  set T := relaxations R m with hTdef
  set b := intercepts T m with hbdef
  set D := gaps T b m with hDdef
  set A := formAffine (slopes T m) b c g r h m m p with hAdef
  rcases formTanhWith_cases A D m with ⟨hA, hE, e3⟩ | e3
  swap
  · rw [e, e2, e3] at hs; exact absurd hs (by decide)
  have hout : out = ⟨0, A.c, A.g,
      LeanExe.build m fun j => (outAdd true A.r[j.toNat]! (bound D[j.toNat]!)).value⟩ := by
    show formTanh c g r h m p = _
    rw [e, e2, e3]
  rw [allRelaxed_iff] at hT
  rw [allAccepted_iff] at hD
  -- the rows
  have row : ∀ j < m.toNat, T[j]! = tanhRelax R.lo[j]! R.hi[j]! ∧ b[j]! = mid T[j]!.bL T[j]!.bU ∧
      D[j]! = offset T[j]!.bL T[j]!.bU b[j]! := fun j hj =>
    ⟨relaxations_get hj, intercepts_get hj, gaps_get hj⟩
  have rel : ∀ j : Fin m.toNat, Finite T[j.val]!.aL.toBits ∧ Finite b[j.val]!.toBits ∧
      Finite (bound D[j.val]!).toBits ∧
      ∀ z, value R.lo[j.val]!.toBits ≤ z → z ≤ value R.hi[j.val]!.toBits →
        |Real.tanh z - (value T[j.val]!.aL.toBits * z + value b[j.val]!.toBits)| ≤
          value (bound D[j.val]!).toBits := fun j => by
    obtain ⟨eT, eb, eD⟩ := row j j.isLt
    have hTj := hT j j.isLt
    have hDj := hD j j.isLt
    rw [eD, eb, eT] at hDj ⊢
    rw [eT] at hTj
    exact row_relax (Rnear j).1 hTj hDj
  -- the affine step
  have hbs : b.size < 2 ^ 64 := by
    rw [hbdef, intercepts, LeanExe.Dialect.build_size]; omega
  have hWs : (slopes T m).size < 2 ^ 64 := by
    rw [slopes, LeanExe.Dialect.build_size, UInt64.toNat_mul]
    exact (Nat.mod_le _ _).trans_lt (by nlinarith)
  obtain ⟨-, Acs, Ags, Ars, Afin, Agfin, Arep, -⟩ :=
    formAffine_sound hWs hbs (h64 _ hc) hg (h64 _ hr) (h64 _ hh) hA
  rw [hout]
  dsimp only
  have Eget : ∀ j < m.toNat, (LeanExe.build m fun j =>
      (outAdd true A.r[j.toNat]! (bound D[j.toNat]!)).value)[j]! =
        (outAdd true A.r[j]! (bound D[j]!)).value := fun j hj => by
    rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)]
  have Efacts : ∀ j < m.toNat, Finite (outAdd true A.r[j]! (bound D[j]!)).value.toBits ∧
      value A.r[j]!.toBits + value (bound D[j]!).toBits ≤
        value (outAdd true A.r[j]! (bound D[j]!)).value.toBits := fun j hj => by
    have hs' := hE j hj
    refine ⟨?_, (outAdd_outward true _ _).upper.2 hs'⟩
    obtain ⟨e', -⟩ := (outAdd_outward true A.r[j]! (bound D[j]!)).2 hs'
    rw [e']; exact ((outAdd_outward true _ _).1.mp hs').2.2
  refine ⟨hV, Acs, Ags, LeanExe.Dialect.build_size _ _, fun j hj => ?_, Agfin, fun F hF k => ?_⟩
  · obtain ⟨fc, fr, r0⟩ := Afin j hj
    obtain ⟨fE, lE⟩ := Efacts j hj
    obtain ⟨-, -, -, hbd⟩ := rel ⟨j, hj⟩
    have hb0 : 0 ≤ value (bound D[j]!).toBits := (abs_nonneg _).trans
      (hbd _ le_rfl (Rnear ⟨j, hj⟩).1)
    rw [Eget j hj]
    exact ⟨fc, fE, by linarith⟩
  · have hA' := Arep F hF k
    rw [affineImage_slopes hm F k] at hA'
    obtain ⟨-, -, -, hbd⟩ := rel k
    refine represents_tanh hA' (fun t ht => hbd _ ((Rsound F hF t ht k).1)
      ((Rsound F hF t ht k).2)) ?_
    show value A.r[k.val]!.toBits + value (bound D[k.val]!).toBits ≤ value (LeanExe.build m
      fun j => (outAdd true A.r[j.toNat]! (bound D[j.toNat]!)).value)[k.val]!.toBits
    rw [Eget k k.isLt]
    exact (Efacts k k.isLt).2

/-! ### Acceptance -/

theorem gapAt_mag {α x : Float} (fα : Finite α.toBits) (fx : Finite x.toBits)
    (hα : |value α.toBits| ≤ 1) (hx : |value x.toBits| ≤ 2 ^ 500) : Bounded (gapAt α x) (2 ^ 503) := by
  obtain ⟨hy, -⟩ := tanhVal_bounded (point_sound (by rw [point_eq_of fx])).2
  have hm := Library.Numerics.Interval.Jets.bmul ((point_bounded fα).mono hα)
    ((point_bounded fx).mono hx) (by norm_num)
  exact (Library.Numerics.Interval.Jets.bsub hy hm (by norm_num)).mono (by norm_num)

/-- The relaxation of an interval of ends at most `2^500` in magnitude is accepted, with a slope of
magnitude at most 1 and intercepts at most `2^503`, and the offset of their `mid` is accepted with a
bound of at most `2^505`. -/
theorem relax_small {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hle : value l.toBits ≤ value u.toBits) (hl : |value l.toBits| ≤ 2 ^ 500)
    (hu : |value u.toBits| ≤ 2 ^ 500) :
    (tanhRelax l u).status = 0 ∧ |value (tanhRelax l u).aL.toBits| ≤ 1 ∧
      |value (mid (tanhRelax l u).bL (tanhRelax l u).bU).toBits| ≤ 2 ^ 503 ∧
      (offset (tanhRelax l u).bL (tanhRelax l u).bU
        (mid (tanhRelax l u).bL (tanhRelax l u).bU)).status = 0 ∧
      value (bound (offset (tanhRelax l u).bL (tanhRelax l u).bU
        (mid (tanhRelax l u).bL (tanhRelax l u).bU))).toBits ≤ 2 ^ 505 := by
  obtain ⟨-, -, h0, hacc⟩ := tanhRelax_spec l u
  have hT := hacc fl fu hle hl hu
  obtain ⟨fa, fbl, fbu, eU, -, hrel⟩ := h0 hT
  obtain ⟨ea, -, eb, ec⟩ := tanhRelax_parts hT
  have hs := slopeOn_bounded fl fu hle
  have hα : |value (tanhRelax l u).aL.toBits| ≤ 1 := by rw [ea]; exact hs.2.2.2.1
  have gL := gapAt_mag hs.2.1 fl hs.2.2.2.1 hl
  have gU := gapAt_mag hs.2.1 fu hs.2.2.2.1 hu
  have bL : |value (tanhRelax l u).bL.toBits| ≤ 2 ^ 503 := by rw [eb]; exact gL.2.2.2.1
  have bU : |value (tanhRelax l u).bU.toBits| ≤ 2 ^ 503 := by rw [ec]; exact gU.2.2.2.2
  have hb := hrel _ le_rfl hle
  rw [eU] at hb
  have hLU : value (tanhRelax l u).bL.toBits ≤ value (tanhRelax l u).bU.toBits := by
    linarith [hb.1, hb.2]
  obtain ⟨fm, m1, m2⟩ := mid_mem fbl fbu hLU
  rw [abs_le] at bL bU
  have hD := offset_accepts fbl fbu fm m1 m2 (by linarith)
  refine ⟨hT, hα, by rw [abs_le]; constructor <;> linarith, hD, ?_⟩
  have := offset_near hD m1 m2
  have hw : value (tanhRelax l u).bU.toBits - value (tanhRelax l u).bL.toBits ≤ 2 ^ 504 := by
    linarith
  have hw0 : 0 ≤ value (tanhRelax l u).bU.toBits - value (tanhRelax l u).bL.toBits := by linarith
  have : (value (tanhRelax l u).bU.toBits - value (tanhRelax l u).bL.toBits) * (1 / 2 ^ 51) ≤
      2 ^ 504 * (1 / 2 ^ 51) := mul_le_mul_of_nonneg_right hw (by norm_num)
  nlinarith

theorem radius_nonneg {c g r h : Array Float} {m p : ℕ} (hV : ValidForms c g r h m p)
    (j : Fin m) : 0 ≤ radius g r h m p j ∧ vec m r j ≤ radius g r h m p j := by
  obtain ⟨-, -, -, -, -, hcr, -, hfh⟩ := hV
  unfold radius
  have := Finset.sum_nonneg fun (i : Fin p) (_ : i ∈ Finset.univ) =>
    mul_nonneg (abs_nonneg (coef m p g j i)) (hfh i i.isLt).2
  have := (hcr j j.isLt).2.2
  constructor <;> simp only [vec] at * <;> linarith

/-- The budget of the affine step through the diagonal matrix of the slopes is below `2^897` for
forms of moderate magnitude. -/
theorem budget_slopes_le {T : Array Relax} {b c g r h : Array Float} {m p : UInt64}
    (hm : m.toNat < 2 ^ 29) (hp : p.toNat < 2 ^ 29) (j : Fin m.toNat)
    (hα : |value T[j.val]!.aL.toBits| ≤ 1) (hb : |vec m.toNat b j| ≤ 2 ^ 503)
    (hc : |vec m.toNat c j| ≤ 2 ^ 400) (hr0 : 0 ≤ vec m.toNat r j) (hr : vec m.toNat r j ≤ 2 ^ 400)
    (hg : ∀ i : Fin p.toNat, |coef m.toNat p.toNat g j i| ≤ 2 ^ 400)
    (hh : ∀ i : Fin p.toNat, 0 ≤ vec p.toNat h i ∧ vec p.toNat h i ≤ 2 ^ 400) :
    budget (slopes T m) b c g r h m.toNat m.toNat p.toNat j ≤ 2 ^ 897 := by
  unfold budget propagated centerDist coefDist
  rw [sum_slopes hm, sum_slopes hm]
  simp only [sum_slopes hm j (fun k => |coef m.toNat p.toNat g k _|)]
  have hm1 : (m.toNat : ℝ) + 1 ≤ 2 ^ 29 := by exact_mod_cast (show m.toNat + 1 ≤ 2 ^ 29 by omega)
  have a0 := abs_nonneg (value T[j.val]!.aL.toBits)
  have e1 : |value T[j.val]!.aL.toBits| * vec m.toNat r j ≤ 2 ^ 400 := by nlinarith
  have e2 : (m.toNat + 1 : ℝ) * ((|value T[j.val]!.aL.toBits| * |vec m.toNat c j| +
      |vec m.toNat b j|) / 2 ^ 49 + 1 / 2 ^ 1071) ≤ 2 ^ 29 * (2 ^ 455 + 1) := by
    have : |value T[j.val]!.aL.toBits| * |vec m.toNat c j| ≤ 2 ^ 400 := by
      nlinarith [abs_nonneg (vec m.toNat c j)]
    have h1 : (|value T[j.val]!.aL.toBits| * |vec m.toNat c j| + |vec m.toNat b j|) / 2 ^ 49 +
        1 / 2 ^ 1071 ≤ 2 ^ 455 + 1 := by
      have : (|value T[j.val]!.aL.toBits| * |vec m.toNat c j| + |vec m.toNat b j|) / 2 ^ 49 ≤
          (2 ^ 400 + 2 ^ 503) / 2 ^ 49 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
      have : ((2 : ℝ) ^ 400 + 2 ^ 503) / 2 ^ 49 ≤ 2 ^ 455 := by norm_num
      have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
      linarith
    exact mul_le_mul hm1 h1 (by positivity) (by norm_num)
  have e3 : ∑ i : Fin p.toNat, 3 * ((m.toNat + 1 : ℝ) * ((|value T[j.val]!.aL.toBits| *
      |coef m.toNat p.toNat g j i|) / 2 ^ 49 + 1 / 2 ^ 1071)) * vec p.toNat h i ≤
      ∑ _i : Fin p.toNat, (2 ^ 783 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have g1 : |value T[j.val]!.aL.toBits| * |coef m.toNat p.toNat g j i| ≤ 2 ^ 400 := by
      nlinarith [abs_nonneg (coef m.toNat p.toNat g j i), hg i]
    have g2 : (|value T[j.val]!.aL.toBits| * |coef m.toNat p.toNat g j i|) / 2 ^ 49 +
        1 / 2 ^ 1071 ≤ 2 ^ 352 := by
      have : (|value T[j.val]!.aL.toBits| * |coef m.toNat p.toNat g j i|) / 2 ^ 49 ≤
          2 ^ 400 / 2 ^ 49 := div_le_div_of_nonneg_right g1 (by norm_num)
      have : (2 : ℝ) ^ 400 / 2 ^ 49 + 1 ≤ 2 ^ 352 := by norm_num
      have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
      linarith
    have g3 : (m.toNat + 1 : ℝ) * ((|value T[j.val]!.aL.toBits| *
        |coef m.toNat p.toNat g j i|) / 2 ^ 49 + 1 / 2 ^ 1071) ≤ 2 ^ 29 * 2 ^ 352 :=
      mul_le_mul hm1 g2 (by positivity) (by norm_num)
    obtain ⟨h0, h1⟩ := hh i
    have g4 : 3 * ((m.toNat + 1 : ℝ) * ((|value T[j.val]!.aL.toBits| *
        |coef m.toNat p.toNat g j i|) / 2 ^ 49 + 1 / 2 ^ 1071)) ≤ 2 ^ 383 := by
      have : (3 : ℝ) * (2 ^ 29 * 2 ^ 352) ≤ 2 ^ 383 := by norm_num
      linarith
    calc _ ≤ (2 : ℝ) ^ 383 * 2 ^ 400 :=
          mul_le_mul g4 h1 h0 (by norm_num)
      _ = 2 ^ 783 := by norm_num
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
  have hp' : (p.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hp.le
  have e4 : (p.toNat : ℝ) * 2 ^ 783 ≤ 2 ^ 812 := by
    calc (p.toNat : ℝ) * 2 ^ 783 ≤ 2 ^ 29 * 2 ^ 783 :=
          mul_le_mul_of_nonneg_right hp' (by norm_num)
      _ = 2 ^ 812 := by norm_num
  have e5 : (2 : ℝ) ^ 400 + 3 * (2 ^ 29 * (2 ^ 455 + 1)) + 2 ^ 812 ≤ 2 ^ 897 := by norm_num
  linarith

/-- The ends of the interval of a form with `|cⱼ| + ρⱼ ≤ 2^400` have magnitude at most `2^500`. -/
theorem ends_small {c g r h : Array Float} {m p : UInt64} (hc : c.size < 2 ^ 29)
    (hg : g.size < 2 ^ 29) (hr : r.size < 2 ^ 29) (hh : h.size < 2 ^ 29)
    (hV : ValidForms c g r h m.toNat p.toNat) (hR : (formRange c g r h m p).status = 0)
    (j : Fin m.toNat) (hcj : |vec m.toNat c j| + radius g r h m.toNat p.toNat j ≤ 2 ^ 400) :
    |value (formRange c g r h m p).lo[j.val]!.toBits| ≤ 2 ^ 500 ∧
      |value (formRange c g r h m p).hi[j.val]!.toBits| ≤ 2 ^ 500 := by
  have h64 : ∀ k : ℕ, k < 2 ^ 29 → k < 2 ^ 64 := fun k hk => hk.trans (by norm_num)
  have hp : p.toNat < 2 ^ 29 := by have := hV.1; omega
  obtain ⟨-, -, -, -, -, Rnear⟩ := formRange_sound (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh) hR
  obtain ⟨-, dl, dh⟩ := Rnear j
  obtain ⟨ρ0, -⟩ := radius_nonneg hV j
  have hd : rangeDist c g r h m.toNat p.toNat j ≤ 2 ^ 400 := by
    unfold rangeDist
    have hp2 : (p.toNat : ℝ) + 2 ≤ 2 ^ 30 := by
      exact_mod_cast (show p.toNat + 2 ≤ 2 ^ 30 by omega)
    have : (|vec m.toNat c j| + radius g r h m.toNat p.toNat j) / 2 ^ 49 + 1 / 2 ^ 1071 ≤
        2 ^ 352 := by
      have : (|vec m.toNat c j| + radius g r h m.toNat p.toNat j) / 2 ^ 49 ≤ 2 ^ 400 / 2 ^ 49 :=
        div_le_div_of_nonneg_right hcj (by norm_num)
      have : (2 : ℝ) ^ 400 / 2 ^ 49 + 1 ≤ 2 ^ 352 := by norm_num
      have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
      linarith
    calc _ ≤ (2 : ℝ) ^ 30 * 2 ^ 352 := mul_le_mul hp2 this (by positivity) (by norm_num)
      _ ≤ 2 ^ 400 := by norm_num
  have hcabs := abs_nonneg (vec m.toNat c j)
  have hcl := le_abs_self (vec m.toNat c j)
  have hcn := neg_abs_le (vec m.toNat c j)
  rw [abs_le] at dl dh ⊢
  rw [abs_le]
  simp only [vec] at dl dh hcl hcn hcj hcabs
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The intercepts of `tanhRelax` on an interval with ends of magnitude at most `2^500` have
magnitude at most `2^503`. -/
theorem intercepts_small {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hle : value l.toBits ≤ value u.toBits) (hl : |value l.toBits| ≤ 2 ^ 500)
    (hu : |value u.toBits| ≤ 2 ^ 500) :
    |value (tanhRelax l u).bL.toBits| ≤ 2 ^ 503 ∧ |value (tanhRelax l u).bU.toBits| ≤ 2 ^ 503 := by
  obtain ⟨-, -, -, hacc⟩ := tanhRelax_spec l u
  obtain ⟨-, -, eb, ec⟩ := tanhRelax_parts (hacc fl fu hle hl hu)
  have hs := slopeOn_bounded fl fu hle
  exact ⟨by rw [eb]; exact (gapAt_mag hs.2.1 fl hs.2.2.2.1 hl).2.2.2.1,
    by rw [ec]; exact (gapAt_mag hs.2.1 fu hs.2.2.2.1 hu).2.2.2.2⟩

/-- **Acceptance of `formTanh`.**  Valid forms with `|cⱼ| + ρⱼ ≤ 2^400` and coefficients and
half-widths at most `2^400` in magnitude are accepted. -/
theorem formTanh_accepts {c g r h : Array Float} {m p : UInt64} (hc : c.size < 2 ^ 29)
    (hg : g.size < 2 ^ 29) (hr : r.size < 2 ^ 29) (hh : h.size < 2 ^ 29)
    (hV : ValidForms c g r h m.toNat p.toNat)
    (hcr : ∀ j : Fin m.toNat, |vec m.toNat c j| + radius g r h m.toNat p.toNat j ≤ 2 ^ 400)
    (hgs : ∀ e < p.toNat * m.toNat, |value g[e]!.toBits| ≤ 2 ^ 400)
    (hhs : ∀ i : Fin p.toNat, vec p.toNat h i ≤ 2 ^ 400) :
    (formTanh c g r h m p).status = 0 := by
  have h64 : ∀ k : ℕ, k < 2 ^ 29 → k < 2 ^ 64 := fun k hk => hk.trans (by norm_num)
  have hv := (validForms_iff (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh)).mpr hV
  have hm : m.toNat < 2 ^ 29 := by have := hV.1; omega
  have hp : p.toNat < 2 ^ 29 := by have := hV.1; omega
  obtain ⟨-, -, -, -, -, hcrf, hfg, hfh⟩ := id hV
  set R := formRange c g r h m p with hRdef
  have hR : R.status = 0 := formRange_accepts hV fun j => (hcr j).trans (by norm_num)
  obtain ⟨-, Rls, Rhs, Rfin, -, Rnear⟩ :=
    formRange_sound (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh) hR
  -- the ends of the ranges
  have ends : ∀ j : Fin m.toNat, |value R.lo[j.val]!.toBits| ≤ 2 ^ 500 ∧
      |value R.hi[j.val]!.toBits| ≤ 2 ^ 500 := fun j => ends_small hc hg hr hh hV hR j (hcr j)
  have small : ∀ j : Fin m.toNat, _ := fun j =>
    relax_small (Rfin j j.isLt).1 (Rfin j j.isLt).2 (Rnear j).1 (ends j).1 (ends j).2
  set T := relaxations R m with hTdef
  set b := intercepts T m with hbdef
  set D := gaps T b m with hDdef
  have rowT : ∀ j : Fin m.toNat, T[j.val]! = tanhRelax R.lo[j.val]! R.hi[j.val]! := fun j =>
    relaxations_get j.isLt
  have rowb : ∀ j : Fin m.toNat, b[j.val]! = mid T[j.val]!.bL T[j.val]!.bU := fun j =>
    intercepts_get j.isLt
  have rowD : ∀ j : Fin m.toNat, D[j.val]! = offset T[j.val]!.bL T[j.val]!.bU b[j.val]! := fun j =>
    gaps_get j.isLt
  have hT : allRelaxed T m = true := allRelaxed_iff.mpr fun j hj => by
    rw [rowT ⟨j, hj⟩]; exact (small ⟨j, hj⟩).1
  have hD : allAccepted D m = true := allAccepted_iff.mpr fun j hj => by
    rw [rowD ⟨j, hj⟩, rowb ⟨j, hj⟩, rowT ⟨j, hj⟩]; exact (small ⟨j, hj⟩).2.2.2.1
  have rel : ∀ j : Fin m.toNat, _ := fun j => by
    have hDj := hD
    rw [allAccepted_iff] at hDj
    have := hDj j j.isLt
    rw [rowD j, rowb j, rowT j] at this
    exact row_relax (Rnear j).1 (small j).1 this
  -- the affine step
  set A := formAffine (slopes T m) b c g r h m m p with hAdef
  have hmm : (m * m).toNat = m.toNat * m.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by nlinarith)
  have hWs : (slopes T m).size = m.toNat * m.toNat := by
    rw [slopes, LeanExe.Dialect.build_size, hmm]
  have hbs : b.size = m.toNat := by rw [hbdef, intercepts, LeanExe.Dialect.build_size]
  have hVA : ValidFormAffine (slopes T m) b c g r h m.toNat m.toNat p.toNat := by
    refine ⟨hm, hWs, hbs, fun k hk => ?_, fun j hj => ?_, hV⟩
    · have hm0 : 0 < m.toNat := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hk; simp at hk
      have hj : k / m.toNat < m.toNat := (Nat.div_lt_iff_lt_mul hm0).mpr hk
      have hk' : k % m.toNat < m.toNat := Nat.mod_lt _ hm0
      rw [show k = k / m.toNat * m.toNat + k % m.toNat from (Nat.div_add_mod' k _).symm,
        slopes_get hm hj hk']
      split_ifs
      · rw [rowT ⟨_, hj⟩]
        have := (rel ⟨_, hj⟩).1
        simpa [rowT ⟨_, hj⟩] using this
      · exact zero_lit_value.1
    · have := (rel ⟨j, hj⟩).2.1
      rw [rowb ⟨j, hj⟩, rowT ⟨j, hj⟩]
      exact this
  have hbud : ∀ j : Fin m.toNat, budget (slopes T m) b c g r h m.toNat m.toNat p.toNat j ≤
      2 ^ 897 := fun j => by
    obtain ⟨ρ0, rρ⟩ := radius_nonneg hV j
    have hcj := hcr j
    have hca := abs_nonneg (vec m.toNat c j)
    refine budget_slopes_le hm hp j ?_ ?_ (by linarith) (hcrf j j.isLt).2.2 (by linarith)
      (fun i => ?_) (fun i => ⟨(hfh i i.isLt).2, hhs i⟩)
    · rw [rowT j]; exact (small j).2.1
    · show |value b[j.val]!.toBits| ≤ 2 ^ 503
      rw [rowb j, rowT j]; exact (small j).2.2.1
    · exact hgs _ (by have := i.isLt; have := j.isLt; nlinarith)
  have hA : A.status = 0 := by
    refine formAffine_accepts hg hVA fun j => ⟨?_, fun i => ?_, hbud j⟩
    · rw [sum_slopes hm]
      have hα : |value T[j.val]!.aL.toBits| ≤ 1 := by rw [rowT j]; exact (small j).2.1
      have hbj : |vec m.toNat b j| ≤ 2 ^ 503 := by
        show |value b[j.val]!.toBits| ≤ 2 ^ 503
        rw [rowb j, rowT j]; exact (small j).2.2.1
      obtain ⟨ρ0, -⟩ := radius_nonneg hV j
      have hcj : |vec m.toNat c j| ≤ 2 ^ 400 := by linarith [hcr j]
      have : |value T[j.val]!.aL.toBits| * |vec m.toNat c j| ≤ 2 ^ 400 := by
        nlinarith [abs_nonneg (value T[j.val]!.aL.toBits), abs_nonneg (vec m.toNat c j)]
      have : (2 : ℝ) ^ 400 + 2 ^ 503 ≤ 2 ^ 897 := by norm_num
      linarith
    · rw [sum_slopes hm j (fun k => |coef m.toNat p.toNat g k i|)]
      have hα : |value T[j.val]!.aL.toBits| ≤ 1 := by rw [rowT j]; exact (small j).2.1
      have hgi : |coef m.toNat p.toNat g j i| ≤ 2 ^ 400 :=
        hgs _ (by have := i.isLt; have := j.isLt; nlinarith)
      have : |value T[j.val]!.aL.toBits| * |coef m.toNat p.toNat g j i| ≤ 2 ^ 400 := by
        nlinarith [abs_nonneg (value T[j.val]!.aL.toBits), abs_nonneg (coef m.toNat p.toNat g j i)]
      have : (2 : ℝ) ^ 400 ≤ 2 ^ 897 := by norm_num
      linarith
  have hWs64 : (slopes T m).size < 2 ^ 64 := by rw [hWs]; nlinarith
  obtain ⟨-, -, -, Ars, Afin, -, -, Anear⟩ :=
    formAffine_sound hWs64 (by rw [hbs]; omega) (h64 _ hc) hg (h64 _ hr) (h64 _ hh) hA
  -- the residual sums
  have hE : ∀ j < m.toNat, (outAdd true A.r[j]! (bound D[j]!)).status = 0 := fun j hj => by
    obtain ⟨-, fr, r0⟩ := Afin j hj
    have hrb := (Anear ⟨j, hj⟩).2.2
    have hb := hbud ⟨j, hj⟩
    have hbd : value (bound D[j]!).toBits ≤ 2 ^ 505 := by
      rw [rowD ⟨j, hj⟩, rowb ⟨j, hj⟩, rowT ⟨j, hj⟩]; exact (small ⟨j, hj⟩).2.2.2.2
    obtain ⟨-, -, fb, hy⟩ := rel ⟨j, hj⟩
    have hb0 : 0 ≤ value (bound D[j]!).toBits := by
      rw [rowD ⟨j, hj⟩, rowb ⟨j, hj⟩, rowT ⟨j, hj⟩]
      exact (abs_nonneg _).trans (hy _ le_rfl (Rnear ⟨j, hj⟩).1)
    rw [rowD ⟨j, hj⟩, rowb ⟨j, hj⟩, rowT ⟨j, hj⟩] at hbd hb0 ⊢
    have hr1 : vec m.toNat A.r ⟨j, hj⟩ ≤ 2 ^ 898 := by
      have : budget (slopes T m) b c g r h m.toNat m.toNat p.toNat ⟨j, hj⟩ * (1 + 1 / 2 ^ 20) ≤
          2 ^ 897 * (1 + 1 / 2 ^ 20) := mul_le_mul_of_nonneg_right hb (by norm_num)
      have : (2 : ℝ) ^ 897 * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 1042 ≤ 2 ^ 898 := by norm_num
      linarith
    simp only [vec] at hr1
    refine (outAdd_close true fr fb ?_).1
    rw [abs_le]
    constructor <;> nlinarith
  -- the program
  unfold formTanh
  rw [ite_eq_left hv]
  dsimp only
  rw [ite_eq_left (by rw [beq_iff_eq]; exact hR)]
  unfold formTanhOf
  dsimp only
  rw [ite_eq_left hT, ite_eq_left hD]
  unfold formTanhWith
  rw [ite_eq_left (by rw [beq_iff_eq]; exact hA)]
  dsimp only
  rw [ite_eq_left (allChecked_iff.mpr fun j hj => by
    rw [LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans m.toNat_lt)]; exact hE j hj)]

/-! ### The half gap -/

/-- The float `mid lo hi` lies within `(|lo| + |hi|)/2^52 + 2^-1073` of the midpoint, for finite
`lo ≤ hi` of magnitude at most `2^1000`. -/
theorem mid_near {lo hi : Float} (fl : Finite lo.toBits) (fh : Finite hi.toBits)
    (hle : value lo.toBits ≤ value hi.toBits) (bl : |value lo.toBits| ≤ 2 ^ 1000)
    (bh : |value hi.toBits| ≤ 2 ^ 1000) :
    |value (mid lo hi).toBits - (value lo.toBits + value hi.toBits) / 2| ≤
      (|value lo.toBits| + |value hi.toBits|) / 2 ^ 52 + 1 / 2 ^ 1073 := by
  open Library.Numerics.Polynomial.Rounding in
  obtain ⟨f5, v5⟩ := Library.Numerics.Polynomial.half_value
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have m1 : Finite (0.5 * lo).toBits := fmul_finite f5 fl (by
    simp only [v]; rw [v5, abs_mul]; norm_num; linarith)
  have m2 : Finite (0.5 * hi).toBits := fmul_finite f5 fh (by
    simp only [v]; rw [v5, abs_mul]; norm_num; linarith)
  have e1 := fmul_rel f5 fl m1
  have e2 := fmul_rel f5 fh m2
  simp only [v] at e1 e2
  rw [v5, hu, hη, abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at e1 e2
  set a := value (0.5 * lo).toBits
  set b := value (0.5 * hi).toBits
  set L := value lo.toBits
  set H := value hi.toBits
  have ba : |a| ≤ 2 ^ 1000 := by
    have t := abs_sub_abs_le_abs_sub a (1 / 2 * L)
    rw [abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at t
    have : (1 : ℝ) / 2 ^ 53 * (1 / 2 * |L|) ≤ 1 / 4 * |L| := by nlinarith [abs_nonneg L]
    have : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    linarith
  have bb : |b| ≤ 2 ^ 1000 := by
    have t := abs_sub_abs_le_abs_sub b (1 / 2 * H)
    rw [abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at t
    have : (1 : ℝ) / 2 ^ 53 * (1 / 2 * |H|) ≤ 1 / 4 * |H| := by nlinarith [abs_nonneg H]
    have : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    linarith
  have mf : Finite (0.5 * lo + 0.5 * hi).toBits := fadd_finite m1 m2 (by
    simp only [v]
    have := abs_add_le a b
    linarith [show (2 : ℝ) ^ 1000 + 2 ^ 1000 < 2 ^ 1024 - 2 ^ 970 by norm_num])
  have e3 := fadd_rel m1 m2 mf
  simp only [v] at e3
  rw [hu] at e3
  set x := value (0.5 * lo + 0.5 * hi).toBits
  have hab : |a + b| ≤ (|L| + |H|) / 2 + (|L| + |H|) / 2 ^ 54 + 2 / 2 ^ 1075 := by
    have := abs_add_le (a - 1 / 2 * L) (b - 1 / 2 * H)
    have := abs_add_le (1 / 2 * L) (1 / 2 * H)
    rw [abs_mul, abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at this
    have e : a + b = (a - 1 / 2 * L) + (b - 1 / 2 * H) + (1 / 2 * L + 1 / 2 * H) := by ring
    have := abs_add_le ((a - 1 / 2 * L) + (b - 1 / 2 * H)) (1 / 2 * L + 1 / 2 * H)
    rw [← e] at this
    linarith
  have hx : |x - (L + H) / 2| ≤ (|L| + |H|) / 2 ^ 52 + 1 / 2 ^ 1073 := by
    have t1 := abs_sub_le x (a + b) ((L + H) / 2)
    have t2 : |a + b - (L + H) / 2| ≤ |a - 1 / 2 * L| + |b - 1 / 2 * H| := by
      rw [show a + b - (L + H) / 2 = (a - 1 / 2 * L) + (b - 1 / 2 * H) by ring]
      exact abs_add_le _ _
    have hLH := add_nonneg (abs_nonneg L) (abs_nonneg H)
    have t3 : 1 / 2 ^ 53 * |a + b| ≤ 1 / 2 ^ 53 *
        ((|L| + |H|) / 2 + (|L| + |H|) / 2 ^ 54 + 2 / 2 ^ 1075) :=
      mul_le_mul_of_nonneg_left hab (by norm_num)
    nlinarith
  unfold mid
  dsimp only
  by_cases hc : (finite (0.5 * lo + 0.5 * hi) && lo ≤ 0.5 * lo + 0.5 * hi &&
      0.5 * lo + 0.5 * hi ≤ hi) = true
  · rw [ite_eq_left hc]; exact hx
  · rw [ite_eq_right hc]
    have hor : x < L ∨ H < x := by
      by_contra hn
      have hn : L ≤ x ∧ x ≤ H := ⟨not_lt.mp fun h' => hn (Or.inl h'),
        not_lt.mp fun h' => hn (Or.inr h')⟩
      apply hc
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨of_decide_eq_true ((finite_iff _).mpr mf), (le_iff_value fl mf).mpr hn.1⟩,
        (le_iff_value mf fh).mpr hn.2⟩
    rw [abs_le] at hx ⊢
    rcases hor with h1 | h1 <;> constructor <;> linarith [abs_nonneg L, abs_nonneg H]

/-- The bound of the offset of a float `x` of `[lo, hi]` exceeds `max (hi - x) (x - lo)` by at most
one outward rounding. -/
theorem offset_near_max {lo hi x : Float} (h : (offset lo hi x).status = 0)
    (h1 : value lo.toBits ≤ value x.toBits) (h2 : value x.toBits ≤ value hi.toBits) :
    value (bound (offset lo hi x)).toBits ≤
      max (value hi.toBits - value x.toBits) (value x.toBits - value lo.toBits) * (1 + 1 / 2 ^ 51) +
        1 / 2 ^ 1074 := by
  obtain ⟨fl, fh, hle, fx, -, -⟩ := offset_sound h
  rw [offset_eq fl fh hle fx] at h ⊢
  obtain ⟨-, sl, sh, ev⟩ := join_accepted h
  have fDl : Finite (outSub false lo x).value.toBits := by
    obtain ⟨e, -⟩ := (outSub_outward false lo x).2 sl
    rw [e]; exact ((outSub_outward false lo x).1.mp sl).2.2
  have fDh : Finite (outSub true hi x).value.toBits := by
    obtain ⟨e, -⟩ := (outSub_outward true hi x).2 sh
    rw [e]; exact ((outSub_outward true hi x).1.mp sh).2.2
  have nl := outSub_near sl
  have nh := outSub_near sh
  obtain ⟨fn, vn⟩ := neg_value fDl
  obtain ⟨-, vb⟩ := fmax_value fn fDh
  rw [ev]
  show value (fmax (-(outSub false lo x).value) (outSub true hi x).value).toBits ≤ _
  rw [vb, vn]
  rw [abs_of_nonpos (by linarith : value lo.toBits - value x.toBits ≤ 0)] at nl
  rw [abs_of_nonneg (by linarith : 0 ≤ value hi.toBits - value x.toBits)] at nh
  rw [abs_le] at nl nh
  have m1 := le_max_left (value hi.toBits - value x.toBits) (value x.toBits - value lo.toBits)
  have m2 := le_max_right (value hi.toBits - value x.toBits) (value x.toBits - value lo.toBits)
  apply max_le <;> nlinarith

/-- **The half gap.**  For finite intercepts `βᴸ ≤ βᵁ` of magnitude at most `2^1000`, the bound of
the offset of `mid βᴸ βᵁ` lies between half the gap and half the gap plus
`δ = (|βᴸ| + |βᵁ|)/2^52 + 2^-1073` and one outward rounding. -/
theorem half_gap {bl bu : Float} (fl : Finite bl.toBits) (fu : Finite bu.toBits)
    (hle : value bl.toBits ≤ value bu.toBits) (h : (offset bl bu (mid bl bu)).status = 0) :
    (value bu.toBits - value bl.toBits) / 2 ≤ value (bound (offset bl bu (mid bl bu))).toBits ∧
      (|value bl.toBits| ≤ 2 ^ 1000 → |value bu.toBits| ≤ 2 ^ 1000 →
        value (bound (offset bl bu (mid bl bu))).toBits ≤
          ((value bu.toBits - value bl.toBits) / 2 +
            ((|value bl.toBits| + |value bu.toBits|) / 2 ^ 52 + 1 / 2 ^ 1073)) *
            (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) := by
  obtain ⟨-, -, -, -, -, hy⟩ := offset_sound h
  obtain ⟨-, m1, m2⟩ := mid_mem fl fu hle
  have y1 := hy _ le_rfl hle
  have y2 := hy _ hle le_rfl
  refine ⟨by rw [abs_le] at y1 y2; linarith [y1.1, y2.2], fun bl' bu' => ?_⟩
  have hn := mid_near fl fu hle bl' bu'
  have hm := offset_near_max h m1 m2
  have hmax : max (value bu.toBits - value (mid bl bu).toBits)
      (value (mid bl bu).toBits - value bl.toBits) ≤ (value bu.toBits - value bl.toBits) / 2 +
        ((|value bl.toBits| + |value bu.toBits|) / 2 ^ 52 + 1 / 2 ^ 1073) := by
    rw [abs_le] at hn
    apply max_le <;> linarith [hn.1, hn.2]
  have : max (value bu.toBits - value (mid bl bu).toBits)
      (value (mid bl bu).toBits - value bl.toBits) * (1 + 1 / 2 ^ 51) ≤
      ((value bu.toBits - value bl.toBits) / 2 +
        ((|value bl.toBits| + |value bu.toBits|) / 2 ^ 52 + 1 / 2 ^ 1073)) * (1 + 1 / 2 ^ 51) :=
    mul_le_mul_of_nonneg_right hmax (by norm_num)
  linarith

theorem sum_slopes_mul {T : Array Relax} {m : UInt64} (hm : m.toNat < 2 ^ 29) (j : Fin m.toNat)
    (v : Fin m.toNat → ℝ) :
    ∑ k, mat m.toNat m.toNat (slopes T m) j k * v k = value T[j.val]!.aL.toBits * v j := by
  simp only [mat_slopes hm, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The construction of `formTanh`.**  For an accepted result, write `T` for the relaxations of
`tanhRelax` on the intervals of `formRange`, `α`, `βᴸ`, `βᵁ` for their coefficients, `b` for the
floats `mid βᴸ βᵁ`, and `A` for `formAffine` with the diagonal matrix of the slopes and the bias `b`.
The matrix is diagonal with the slopes on its diagonal.  The result's centers and coefficients are
those of `A`, within `eC = (m + 1)((|α| |cⱼ| + |bⱼ|) 2^-49 + 2^-1071)` of `α cⱼ + bⱼ` and
`eG i = (m + 1)(|α| |gⱼᵢ| 2^-49 + 2^-1071)` of `α gⱼᵢ`, and `A`'s residual radius is at most
`(|α| rⱼ + 3 eC + Σᵢ 3 eG i hᵢ)(1 + 2^-20) + 2^-1042`.  The result's residual radius is at least
`A`'s plus half the gap `(βᵁ - βᴸ)/2`, and, for intercepts of magnitude at most `2^1000`, at most
`A`'s plus half the gap plus `δ = (|βᴸ| + |βᵁ|) 2^-52 + 2^-1073` and two outward roundings; forms
with `|cⱼ| + ρⱼ ≤ 2^400` have intercepts of magnitude at most `2^503`. -/
theorem formTanh_parts {c g r h : Array Float} {m p : UInt64} (hc : c.size < 2 ^ 29)
    (hg : g.size < 2 ^ 29) (hr : r.size < 2 ^ 29) (hh : h.size < 2 ^ 29)
    (hs : (formTanh c g r h m p).status = 0) (j : Fin m.toNat) :
    let R := formRange c g r h m p
    let T := relaxations R m
    let b := intercepts T m
    let A := formAffine (slopes T m) b c g r h m m p
    let out := formTanh c g r h m p
    let α := value T[j.val]!.aL.toBits
    let βL := value T[j.val]!.bL.toBits
    let βU := value T[j.val]!.bU.toBits
    let eC := ((m.toNat : ℝ) + 1) *
      ((|α| * |vec m.toNat c j| + |vec m.toNat b j|) / 2 ^ 49 + 1 / 2 ^ 1071)
    let eG := fun i : Fin p.toNat =>
      ((m.toNat : ℝ) + 1) * (|α| * |coef m.toNat p.toNat g j i| / 2 ^ 49 + 1 / 2 ^ 1071)
    T[j.val]! = tanhRelax R.lo[j.val]! R.hi[j.val]! ∧ b[j.val]! = mid T[j.val]!.bL T[j.val]!.bU ∧
      βL ≤ vec m.toNat b j ∧ vec m.toNat b j ≤ βU ∧
      (∀ k, mat m.toNat m.toNat (slopes T m) j k = if j = k then α else 0) ∧
      A.status = 0 ∧ out.c = A.c ∧ out.g = A.g ∧
      |vec m.toNat out.c j - (α * vec m.toNat c j + vec m.toNat b j)| ≤ eC ∧
      (∀ i, |coef m.toNat p.toNat out.g j i - α * coef m.toNat p.toNat g j i| ≤ eG i) ∧
      vec m.toNat A.r j ≤ (|α| * vec m.toNat r j + 3 * eC + ∑ i, 3 * eG i * vec p.toNat h i) *
        (1 + 1 / 2 ^ 20) + 1 / 2 ^ 1042 ∧
      vec m.toNat A.r j + (βU - βL) / 2 ≤ vec m.toNat out.r j ∧
      (|βL| ≤ 2 ^ 1000 → |βU| ≤ 2 ^ 1000 →
        vec m.toNat out.r j ≤ (vec m.toNat A.r j + ((βU - βL) / 2 +
          ((|βL| + |βU|) / 2 ^ 52 + 1 / 2 ^ 1073)) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) *
            (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) ∧
      (|vec m.toNat c j| + radius g r h m.toNat p.toNat j ≤ 2 ^ 400 →
        |βL| ≤ 2 ^ 503 ∧ |βU| ≤ 2 ^ 503) := by
  intro R T b A out α βL βU eC eG
  rcases formTanh_cases c g r h m p with ⟨hv, hR, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  swap
  · rw [e] at hs; exact absurd hs (by decide)
  swap
  · rw [e] at hs; exact absurd hs (by decide)
  have h64 : ∀ k : ℕ, k < 2 ^ 29 → k < 2 ^ 64 := fun k hk => hk.trans (by norm_num)
  have hV := (validForms_iff (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh)).mp hv
  have hm : m.toNat < 2 ^ 29 := by have := hV.1; omega
  obtain ⟨-, -, -, Rfin, -, Rnear⟩ :=
    formRange_sound (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh) hR
  rcases formTanhOf_cases c g r h m p R with ⟨hT, hD, e2⟩ | e2
  swap
  · rw [e, e2] at hs; exact absurd hs (by decide)
  rcases formTanhWith_cases A (gaps T b m) m with ⟨hA, hE, e3⟩ | e3
  swap
  · rw [e, e2, e3] at hs; exact absurd hs (by decide)
  have hout : out = ⟨0, A.c, A.g, LeanExe.build m fun j =>
      (outAdd true A.r[j.toNat]! (bound (gaps T b m)[j.toNat]!)).value⟩ := by
    show formTanh c g r h m p = _
    rw [e, e2, e3]
  rw [allRelaxed_iff] at hT
  rw [allAccepted_iff] at hD
  have eT : T[j.val]! = tanhRelax R.lo[j.val]! R.hi[j.val]! := relaxations_get j.isLt
  have eb : b[j.val]! = mid T[j.val]!.bL T[j.val]!.bU := intercepts_get j.isLt
  have eD : (gaps T b m)[j.val]! = offset T[j.val]!.bL T[j.val]!.bU b[j.val]! := gaps_get j.isLt
  have hTj := hT j j.isLt
  obtain ⟨-, -, h0, -⟩ := tanhRelax_spec R.lo[j.val]! R.hi[j.val]!
  rw [← eT] at h0
  obtain ⟨-, fbl, fbu, eU, -, hrel⟩ := h0 hTj
  have hb := hrel _ le_rfl (Rnear j).1
  rw [eU] at hb
  have hLU : βL ≤ βU := by linarith [hb.1, hb.2]
  obtain ⟨-, m1, m2⟩ := mid_mem fbl fbu hLU
  have hDj := hD j j.isLt
  rw [eD, eb] at hDj
  obtain ⟨g1, g2⟩ := half_gap fbl fbu hLU hDj
  have hbs : b.size < 2 ^ 64 := by
    show (intercepts T m).size < 2 ^ 64
    rw [intercepts, LeanExe.Dialect.build_size]; omega
  have hWs : (slopes T m).size < 2 ^ 64 := by
    rw [slopes, LeanExe.Dialect.build_size, UInt64.toNat_mul]
    exact (Nat.mod_le _ _).trans_lt (by nlinarith)
  obtain ⟨-, -, -, -, Afin, -, -, Anear⟩ :=
    formAffine_sound hWs hbs (h64 _ hc) hg (h64 _ hr) (h64 _ hh) hA
  obtain ⟨n1, n2, n3⟩ := Anear j
  have hs' := hE j j.isLt
  have Eup := (outAdd_outward true A.r[j.val]! (bound (gaps T b m)[j.val]!)).upper.2 hs'
  have Enear := Library.Numerics.LinearAlgebra.Interval.outAdd_near hs'
  have Eget : (LeanExe.build m fun j =>
      (outAdd true A.r[j.toNat]! (bound (gaps T b m)[j.toNat]!)).value)[j.val]! =
        (outAdd true A.r[j.val]! (bound (gaps T b m)[j.val]!)).value := by
    rw [LeanExe.Dialect.build_get j.isLt, ofNat_toNat (j.isLt.trans m.toNat_lt)]
  have hcen : centerOf (slopes T m) b c m.toNat m.toNat j = α * vec m.toNat c j + vec m.toNat b j := by
    unfold centerOf; rw [sum_slopes_mul hm]
  have hcoef : ∀ i, coefOf (slopes T m) g m.toNat m.toNat p.toNat j i =
      α * coef m.toNat p.toNat g j i := fun i => by
    unfold coefOf; rw [sum_slopes_mul hm j (fun k => coef m.toNat p.toNat g k i)]
  have hcd : centerDist (slopes T m) b c m.toNat m.toNat j = eC := by
    unfold centerDist; rw [sum_slopes hm]
  have hgd : ∀ i, coefDist (slopes T m) g m.toNat m.toNat p.toNat j i = eG i := fun i => by
    unfold coefDist; rw [sum_slopes hm j (fun k => |coef m.toNat p.toNat g k i|)]
  have hbud : budget (slopes T m) b c g r h m.toNat m.toNat p.toNat j =
      |α| * vec m.toNat r j + 3 * eC + ∑ i, 3 * eG i * vec p.toNat h i := by
    unfold budget propagated
    rw [sum_slopes hm, hcd]
    simp only [hgd]
    rfl
  rw [hcen, hcd] at n1
  rw [hbud] at n3
  have hrA0 := (Afin j j.isLt).2.2
  have hbd0 : 0 ≤ value (bound (gaps T b m)[j.val]!).toBits := by
    rw [eD, eb]; linarith [g1]
  rw [hout]
  dsimp only
  refine ⟨eT, eb, ?_, ?_, fun k => mat_slopes hm j k, hA, rfl, rfl, n1,
    fun i => by rw [← hcoef i, ← hgd i]; exact n2 i, n3, ?_, ?_, ?_⟩
  · show βL ≤ value b[j.val]!.toBits
    rw [eb]; exact m1
  · show value b[j.val]!.toBits ≤ βU
    rw [eb]; exact m2
  · show value A.r[j.val]!.toBits + (value T[j.val]!.bU.toBits - value T[j.val]!.bL.toBits) / 2 ≤
      value (LeanExe.build m fun j =>
        (outAdd true A.r[j.toNat]! (bound (gaps T b m)[j.toNat]!)).value)[j.val]!.toBits
    rw [Eget, eD, eb]
    rw [eD, eb] at Eup
    linarith
  · intro bl bu
    have g3 := g2 bl bu
    show value (LeanExe.build m fun j =>
      (outAdd true A.r[j.toNat]! (bound (gaps T b m)[j.toNat]!)).value)[j.val]!.toBits ≤
        (value A.r[j.val]!.toBits + ((value T[j.val]!.bU.toBits - value T[j.val]!.bL.toBits) / 2 +
          ((|value T[j.val]!.bL.toBits| + |value T[j.val]!.bU.toBits|) / 2 ^ 52 + 1 / 2 ^ 1073)) *
          (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074
    rw [Eget]
    rw [eD, eb] at Enear hbd0 ⊢
    set E := value (outAdd true A.r[j.val]! (bound (offset T[j.val]!.bL T[j.val]!.bU
      (mid T[j.val]!.bL T[j.val]!.bU)))).value.toBits
    set ar := value A.r[j.val]!.toBits
    set bd := value (bound (offset T[j.val]!.bL T[j.val]!.bU (mid T[j.val]!.bL T[j.val]!.bU))).toBits
    rw [abs_of_nonneg (by linarith : 0 ≤ ar + bd), abs_le] at Enear
    have := Enear.2
    have hb2 : (ar + bd) * (1 + 1 / 2 ^ 51) ≤ (ar + (((value T[j.val]!.bU.toBits -
        value T[j.val]!.bL.toBits) / 2 + ((|value T[j.val]!.bL.toBits| +
          |value T[j.val]!.bU.toBits|) / 2 ^ 52 + 1 / 2 ^ 1073)) * (1 + 1 / 2 ^ 51) +
            1 / 2 ^ 1074)) * (1 + 1 / 2 ^ 51) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    linarith
  · intro hcj
    obtain ⟨l5, u5⟩ := ends_small hc hg hr hh hV hR j hcj
    show |value T[j.val]!.bL.toBits| ≤ 2 ^ 503 ∧ |value T[j.val]!.bU.toBits| ≤ 2 ^ 503
    rw [eT]
    exact intercepts_small (Rfin j j.isLt).1 (Rfin j j.isLt).2 (Rnear j).1 l5 u5

end Library.Numerics.Interval.AffineForms
