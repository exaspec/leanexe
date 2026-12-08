module

public import Library.Numerics.Interval.AffineForms.Compiled
public import Library.Numerics.Interval.AffineForms.RangeProof
public import Library.Numerics.Interval.AffineForms.TanhProof
public import Verified.Master

@[expose] public section

/-!
The master theorems of the affine forms: the exports `formAffine` and `formRange` of
`compiled.module`, called from a ready store on any arrays and dimensions, return without a trap,
allocating at most 168 and 112 bytes on invalid input and the closed forms of `formAffine_alloc`
and `formRange_alloc` otherwise, a result that `FormAffineSpec` or `FormRangeSpec` describes.  An
array of `2^64` or more elements cannot be represented, so the first case covers every invalid
input of a call, and an array in memory has fewer than `2^29` elements, which gives the size
premises of the soundness theorems.
-/

namespace Library.Numerics.Interval.AffineForms

open LeanExe.Pipeline Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)

theorem formAffine_export :
    ({ name := "formAffine", funcIdx := 42 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem formRange_export :
    ({ name := "formRange", funcIdx := 46 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem formTanh_export :
    ({ name := "formTanh", funcIdx := 74 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

/-! ### The specifications -/

/-- `formAffine` meets `FormAffineSpec` on arrays of fewer than `2^29` elements. -/
theorem formAffine_spec {W b c g r h : Array Float} {m n p : UInt64} (hw : W.size < 2 ^ 29)
    (hb : b.size < 2 ^ 29) (hc : c.size < 2 ^ 29) (hg : g.size < 2 ^ 29) (hr : r.size < 2 ^ 29)
    (hh : h.size < 2 ^ 29) :
    FormAffineSpec W b c g r h m.toNat n.toNat p.toNat (formAffine W b c g r h m n p) := by
  have h64 : ∀ k : ℕ, k < 2 ^ 29 → k < 2 ^ 64 := fun k hk => hk.trans (by norm_num)
  have hiff := validFormAffine_iff (m := m) (n := n) (p := p) (h64 _ hw) (h64 _ hb) (h64 _ hc)
    (h64 _ hg) (h64 _ hr) (h64 _ hh)
  obtain ⟨h013, h3, hne⟩ := formAffine_status W b c g r h m n p
  refine ⟨h013, ?_, hne, fun hs => formAffine_sound (h64 _ hw) (h64 _ hb) (h64 _ hc) hg
    (h64 _ hr) (h64 _ hh) hs, fun hV hmag => formAffine_accepts hg hV hmag⟩
  rw [h3, ← hiff]
  simp

/-- `formRange` meets `FormRangeSpec` on arrays of fewer than `2^64` elements. -/
theorem formRange_spec {c g r h : Array Float} {m p : UInt64} (hc : c.size < 2 ^ 64)
    (hg : g.size < 2 ^ 64) (hr : r.size < 2 ^ 64) (hh : h.size < 2 ^ 64) :
    FormRangeSpec c g r h m.toNat p.toNat (formRange c g r h m p) := by
  obtain ⟨h013, h3, hne⟩ := formRange_status c g r h m p
  refine ⟨h013, ?_, hne, fun hs => formRange_sound hc hg hr hh hs,
    fun hV hmag => formRange_accepts hV hmag⟩
  rw [h3, ← validForms_iff hc hg hr hh]
  simp

/-! ### Allocation -/

theorem intervalAffine_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.intervalAffine.bound x ≤ 40 * x.2.2.2.2.1.toNat + 168 := by
  obtain ⟨W, b, lo, hi, m, n⟩ := x
  rw [compiled.intervalAffine.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

theorem intervalAffineBatch_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.intervalAffineBatch.bound x ≤
      40 * (x.2.2.2.2.2.2.toNat * x.2.2.2.2.1.toNat) + 168 := by
  obtain ⟨W, b, lo, hi, m, n, s⟩ := x
  have hle : (s * m).toNat ≤ s.toNat * m.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  rw [compiled.intervalAffineBatch.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

theorem intervalMatVec_bound_le (x : Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.intervalMatVec.bound x ≤ 40 * x.2.2.2.1.toNat + 168 := by
  obtain ⟨W, lo, hi, m, n⟩ := x
  rw [compiled.intervalMatVec.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- The allocation of `formAffine`: 168 bytes on invalid input, and
`8 m (n + 10 p + 16) + 8 (n + p) + 1100` otherwise. -/
theorem formAffine_alloc (x : Array Float × Array Float × Array Float × Array Float ×
    Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.formAffine.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidFormAffine x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
            x.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.2.toNat then 168
      else 8 * (x.2.2.2.2.2.2.1.toNat * (x.2.2.2.2.2.2.2.1.toNat + 10 * x.2.2.2.2.2.2.2.2.toNat +
        16)) + 8 * (x.2.2.2.2.2.2.2.1.toNat + x.2.2.2.2.2.2.2.2.toNat) + 1100 := by
  obtain ⟨W, b, c, g, r, h, m, n, p⟩ := x
  dsimp only
  have hpm : (p * m).toNat ≤ p.toNat * m.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  have hN : (n + 1 + p).toNat ≤ n.toNat + 1 + p.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp only [UInt64.toNat_one]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_right (Nat.mod_le _ _) _)
  have hmN : (m * (n + 1 + p)).toNat ≤ m.toNat * (n.toNat + 1 + p.toNat) := by
    rw [UInt64.toNat_mul]
    exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_left _ hN)
  have e1 := intervalAffine_bound_le (W, b, c, c, m, n)
  have e2 := intervalAffineBatch_bound_le (W, zeros m, g, g, m, n, p)
  have e3 := intervalMatVec_bound_le (resWeights W (offsets (intervalAffine W b c c m n)
    (mids (intervalAffine W b c c m n) m) m) (offsets (intervalAffineBatch W (zeros m) g g m n p)
    (mids (intervalAffineBatch W (zeros m) g g m n p) (p * m)) (p * m)) m n p,
    resValues r h n p, resValues r h n p, m, n + 1 + p)
  dsimp only at e1 e2 e3
  have hmul : m.toNat * (n.toNat + 1 + p.toNat) = m.toNat * n.toNat + m.toNat + m.toNat * p.toNat := by ring
  have hmul2 : m.toNat * (n.toNat + 10 * p.toNat + 16) =
      m.toNat * n.toNat + 10 * (m.toNat * p.toNat) + 16 * m.toNat := by ring
  have hpm' : p.toNat * m.toNat = m.toNat * p.toNat := Nat.mul_comm _ _
  split_ifs with hinv
  · obtain ⟨hw, hb, hc, hg, hr, hh, hn⟩ := hinv
    have hv : validFormAffine W b c g r h m n p = false := by
      cases e : validFormAffine W b c g r h m n p
      · rfl
      · exact absurd ((validFormAffine_iff hw hb hc hg hr hh).mp e) hn
    rw [compiled.formAffine.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · rw [compiled.formAffine.bound_eq, compiled.formAffineOf.bound_eq, compiled.zeros.bound_eq,
      compiled.mids.bound_eq, compiled.mids.bound_eq, compiled.offsets.bound_eq,
      compiled.offsets.bound_eq, compiled.resValues.bound_eq, compiled.resWeights.bound_eq]
    split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> nlinarith

open scoped Classical in
/-- The allocation of `formRange`: 112 bytes on invalid forms, and `8 m (p + 11) + 8 p + 460`
otherwise. -/
theorem formRange_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.formRange.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidForms x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
      else 8 * (x.2.2.2.2.1.toNat * (x.2.2.2.2.2.toNat + 11)) + 8 * x.2.2.2.2.2.toNat + 460 := by
  obtain ⟨c, g, r, h, m, p⟩ := x
  dsimp only
  have hN : (p + 1).toNat ≤ p.toNat + 1 := by
    rw [UInt64.toNat_add]; simp only [UInt64.toNat_one]; exact Nat.mod_le _ _
  have hmN : (m * (p + 1)).toNat ≤ m.toNat * (p.toNat + 1) := by
    rw [UInt64.toNat_mul]
    exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_left _ hN)
  have e3 := intervalMatVec_bound_le (rangeWeights g r m p, rangeValues h p, rangeValues h p, m,
    p + 1)
  dsimp only at e3
  have hmul : m.toNat * (p.toNat + 11) = m.toNat * p.toNat + 11 * m.toNat := by ring
  have hmul1 : m.toNat * (p.toNat + 1) = m.toNat * p.toNat + m.toNat := by ring
  split_ifs with hinv
  · obtain ⟨hc, hg, hr, hh, hn⟩ := hinv
    have hv : validForms c g r h m p = false := by
      cases e : validForms c g r h m p
      · rfl
      · exact absurd ((validForms_iff hc hg hr hh).mp e) hn
    rw [compiled.formRange.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · rw [compiled.formRange.bound_eq, compiled.rangeValues.bound_eq, compiled.rangeWeights.bound_eq,
      compiled.collect.bound_eq]
    split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> nlinarith

/-! ### Master theorems -/

open scoped Classical in
/-- **The affine map of forms.**  The export `formAffine`, called on arrays `W`, `b`, `c`, `g`,
`r`, and `h` of binary64 words and words `m`, `n`, and `p`, returns without a trap, allocating at
most `formAffine_alloc`'s bytes, a vector of forms that `FormAffineSpec` describes: status 3
exactly for invalid input; for status 0, forms that represent `t ↦ W F(t) + b` whenever the input
forms represent `F`, with a bound of every rounding of the centers, the coefficients, and the
residual radii added to the residual radii, within stated distances of the exact operation; and
status 0 for valid input of moderate magnitude. -/
theorem formAffine_master :
    Verified.Master compiled.module compiled.tables "formAffine"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidFormAffine x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
            x.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.2.toNat then 168
        else 8 * (x.2.2.2.2.2.2.1.toNat * (x.2.2.2.2.2.2.2.1.toNat + 10 * x.2.2.2.2.2.2.2.2.toNat +
          16)) + 8 * (x.2.2.2.2.2.2.2.1.toNat + x.2.2.2.2.2.2.2.2.toNat) + 1100)
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
        UInt64 × UInt64 × UInt64 => True)
      (fun x out => FormAffineSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.1.toNat x.2.2.2.2.2.2.2.2.toNat out) :=
  .of_trapFree (.ofA compiled.formAffine.trapFree) nofun formAffine_export
    (fun x _ _ _ h => h.mono (formAffine_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (formAffine_alloc x) _))
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _, _, h5, _, _, _, h6,
      _⟩ _ =>
      formAffine_spec (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4) (size_of_borrowed h5) (size_of_borrowed h6)

#print axioms formAffine_master

open scoped Classical in
/-- **The range of forms.**  The export `formRange`, called on arrays `c`, `g`, `r`, and `h` of
binary64 words and words `m` and `p`, returns without a trap, allocating at most
`formRange_alloc`'s bytes, a vector of intervals that `FormRangeSpec` describes: status 3 exactly
for invalid forms; for status 0, `m` finite ordered intervals, interval `j` containing `F j t` at
every point of the box whenever the forms represent `F`, within `rangeDist` of the exact range of
each form; and status 0 for forms of moderate magnitude. -/
theorem formRange_master :
    Verified.Master compiled.module compiled.tables "formRange"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidForms x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
        else 8 * (x.2.2.2.2.1.toNat * (x.2.2.2.2.2.toNat + 11)) + 8 * x.2.2.2.2.2.toNat + 460)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 => True)
      (fun x out => FormRangeSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat
        x.2.2.2.2.2.toNat out) :=
  .of_trapFree (.ofA compiled.formRange.trapFree) nofun formRange_export
    (fun x _ _ _ h => h.mono (formRange_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (formRange_alloc x) _))
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _⟩ _ =>
      formRange_spec (size_of_borrowed h1 |>.trans (by norm_num))
        (size_of_borrowed h2 |>.trans (by norm_num)) (size_of_borrowed h3 |>.trans (by norm_num))
        (size_of_borrowed h4 |>.trans (by norm_num))

#print axioms formRange_master

/-! ### Forms through tanh -/

/-- `formTanh` meets `FormTanhSpec` on arrays of fewer than `2^29` elements. -/
theorem formTanh_spec {c g r h : Array Float} {m p : UInt64} (hc : c.size < 2 ^ 29)
    (hg : g.size < 2 ^ 29) (hr : r.size < 2 ^ 29) (hh : h.size < 2 ^ 29) :
    FormTanhSpec c g r h m.toNat p.toNat (formTanh c g r h m p) := by
  have h64 : ∀ k : ℕ, k < 2 ^ 29 → k < 2 ^ 64 := fun k hk => hk.trans (by norm_num)
  have hiff := validForms_iff (n := m) (p := p) (h64 _ hc) (h64 _ hg) (h64 _ hr) (h64 _ hh)
  refine ⟨?_, ?_, ?_, fun hs => formTanh_accepted hc hg hr hh hs,
    fun hV hcr hgs hhs => formTanh_accepts hc hg hr hh hV hcr hgs hhs⟩
  · rcases formTanh_cases c g r h m p with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · rcases formTanhOf_cases c g r h m p (formRange c g r h m p) with ⟨-, -, e2⟩ | e2
      · rw [e, e2]
        rcases formTanhWith_cases (formAffine _ _ c g r h m m p) _ m with ⟨-, -, e3⟩ | e3
        · rw [e3]; exact Or.inl rfl
        · rw [e3]; exact Or.inr (Or.inl rfl)
      · rw [e, e2]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inr (Or.inr rfl)
  · rcases formTanh_cases c g r h m p with ⟨hv, -, e⟩ | ⟨hv, e⟩ | ⟨hv, e⟩
    · rw [e]
      constructor
      · intro h3
        exfalso
        rcases formTanhOf_cases c g r h m p (formRange c g r h m p) with ⟨-, -, e2⟩ | e2
        · rw [e2] at h3
          rcases formTanhWith_cases (formAffine _ _ c g r h m m p) _ m with ⟨-, -, e3⟩ | e3
          · rw [e3] at h3; simp at h3
          · rw [e3] at h3; simp at h3
        · rw [e2] at h3; simp at h3
      · intro hn; exact absurd (hiff.mp hv) hn
    · rw [e]; exact ⟨fun h3 => absurd h3 (by decide), fun hn => absurd (hiff.mp hv) hn⟩
    · rw [e]
      exact ⟨fun _ hV => by rw [hiff.mpr hV] at hv; exact absurd hv (by decide), fun _ => rfl⟩
  · intro h0
    rcases formTanh_cases c g r h m p with ⟨-, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
    · rcases formTanhOf_cases c g r h m p (formRange c g r h m p) with ⟨-, -, e2⟩ | e2
      · rcases formTanhWith_cases (formAffine _ _ c g r h m m p) _ m with ⟨-, -, e3⟩ | e3
        · rw [e, e2, e3] at h0 ⊢; exact absurd rfl h0
        · rw [e, e2, e3]; exact ⟨rfl, rfl, rfl⟩
      · rw [e, e2]; exact ⟨rfl, rfl, rfl⟩
    · rw [e]; exact ⟨rfl, rfl, rfl⟩
    · rw [e]; exact ⟨rfl, rfl, rfl⟩

open scoped Classical in
/-- The allocation of `formTanh`: 168 bytes on invalid forms, and
`8 m (2 m + 11 p + 40) + 16 p + 2100` otherwise. -/
theorem formTanh_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.formTanh.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidForms x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 168
      else 8 * (x.2.2.2.2.1.toNat * (2 * x.2.2.2.2.1.toNat + 11 * x.2.2.2.2.2.toNat + 40)) +
        16 * x.2.2.2.2.2.toNat + 2100 := by
  obtain ⟨c, g, r, h, m, p⟩ := x
  dsimp only
  have hR := formRange_alloc (c, g, r, h, m, p)
  dsimp only at hR
  have hRle : compiled.formRange.bound (c, g, r, h, m, p) ≤
      8 * (m.toNat * (p.toNat + 11)) + 8 * p.toNat + 460 := by
    split_ifs at hR <;> omega
  have hmm : (m * m).toNat ≤ m.toNat * m.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  have hmul : m.toNat * (2 * m.toNat + 11 * p.toNat + 40) =
      2 * (m.toNat * m.toNat) + 11 * (m.toNat * p.toNat) + 40 * m.toNat := by ring
  have hmul2 : m.toNat * (p.toNat + 11) = m.toNat * p.toNat + 11 * m.toNat := by ring
  have hmul3 : m.toNat * (m.toNat + 10 * p.toNat + 16) =
      m.toNat * m.toNat + 10 * (m.toNat * p.toNat) + 16 * m.toNat := by ring
  split_ifs with hinv
  · obtain ⟨hc, hg, hr, hh, hn⟩ := hinv
    have hv : validForms c g r h m p = false := by
      cases e : validForms c g r h m p
      · rfl
      · exact absurd ((validForms_iff hc hg hr hh).mp e) hn
    rw [compiled.formTanh.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · rw [compiled.formTanh.bound_eq, compiled.formTanhOf.bound_eq, compiled.relaxations.bound_eq,
      compiled.intercepts.bound_eq, compiled.gaps.bound_eq, compiled.slopes.bound_eq,
      compiled.formTanhWith.bound_eq]
    have hAle : ∀ R : IntervalVec, compiled.formAffine.bound (slopes (relaxations R m) m,
        intercepts (relaxations R m) m, c, g, r, h, m, m, p) ≤
        8 * (m.toNat * (m.toNat + 10 * p.toNat + 16)) + 8 * (m.toNat + p.toNat) + 1100 := by
      intro R
      have hA := formAffine_alloc (slopes (relaxations R m) m, intercepts (relaxations R m) m,
        c, g, r, h, m, m, p)
      dsimp only at hA
      split_ifs at hA <;> omega
    have hA := hAle ⟨(formRange c g r h m p).status, (formRange c g r h m p).lo,
      (formRange c g r h m p).hi⟩
    split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- **Forms through tanh.**  The export `formTanh`, called on arrays `c`, `g`, `r`, and `h` of
binary64 words and words `m` and `p`, returns without a trap, allocating at most `formTanh_alloc`'s
bytes, a vector of forms that `FormTanhSpec` describes: status 3 exactly for invalid forms; for
status 0, forms that represent `t ↦ tanh (F j t)` whenever the input forms represent `F`; and
status 0 for forms of moderate magnitude.  `formTanh_parts` states the construction for the Lean
function: the forms of `α z + b` from `formAffine` with the slopes of `tanhRelax`, and residual
radii increased by half the gap between the lines. -/
theorem formTanh_master :
    Verified.Master compiled.module compiled.tables "formTanh"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidForms x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 168
        else 8 * (x.2.2.2.2.1.toNat * (2 * x.2.2.2.2.1.toNat + 11 * x.2.2.2.2.2.toNat + 40)) +
          16 * x.2.2.2.2.2.toNat + 2100)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 => True)
      (fun x out => FormTanhSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat
        x.2.2.2.2.2.toNat out) :=
  .of_trapFree (.ofA compiled.formTanh.trapFree) nofun formTanh_export
    (fun x _ _ _ h => h.mono (formTanh_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (formTanh_alloc x) _))
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _⟩ _ =>
      formTanh_spec (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3)
        (size_of_borrowed h4)

#print axioms formTanh_master

end Library.Numerics.Interval.AffineForms
