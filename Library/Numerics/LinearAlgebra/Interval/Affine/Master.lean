module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Compiled
public import Library.Numerics.LinearAlgebra.Interval.Affine.Batch
public import Verified.Master

@[expose] public section

/-!
The master theorems of the interval affine maps: the exports `intervalMatVec` and `intervalAffine`
of `compiled.module`, called from a ready store on any arrays and dimensions, return without a
trap, allocating at most 112 bytes on invalid input and `40 m + 168` bytes otherwise (`40 s m + 168`
for a batch of `s` inputs), a vector of intervals whose status and ends the theorems relate to the
specification of `Spec.lean`.  An array of `2^64` or more elements cannot be represented, so the
first case covers every invalid input of a call.  An array in memory has fewer than `2^29`
elements, which gives the size conditions of the distance and acceptance theorems.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Affine

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

theorem intervalMatVec_export :
    ({ name := "intervalMatVec", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem intervalAffine_export :
    ({ name := "intervalAffine", funcIdx := 20 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem intervalAffineBatch_export :
    ({ name := "intervalAffineBatch", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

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

theorem intervalAffine_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.intervalAffine.bound x ≤ 40 * x.2.2.2.2.1.toNat + 168 := by
  obtain ⟨W, b, lo, hi, m, n⟩ := x
  rw [compiled.intervalAffine.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- The allocation of `intervalMatVec`: 112 bytes on invalid input, `40 m + 168` otherwise. -/
theorem intervalMatVec_alloc (x : Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.intervalMatVec.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMatVec x.1 x.2.1 x.2.2.1 x.2.2.2.1.toNat x.2.2.2.2.toNat then 112
      else 40 * x.2.2.2.1.toNat + 168 := by
  split_ifs with h
  · obtain ⟨W, lo, hi, m, n⟩ := x
    obtain ⟨hw, hl, hh, hn⟩ := h
    have hv : validMatVec W lo hi m n = false := by
      cases e : validMatVec W lo hi m n
      · rfl
      · exact absurd ((validMatVec_iff hw hl hh).mp e) hn
    rw [compiled.intervalMatVec.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact intervalMatVec_bound_le x

open scoped Classical in
/-- The allocation of `intervalAffine`: 112 bytes on invalid input, `40 m + 168` otherwise. -/
theorem intervalAffine_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.intervalAffine.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidAffine x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
      else 40 * x.2.2.2.2.1.toNat + 168 := by
  split_ifs with h
  · obtain ⟨W, b, lo, hi, m, n⟩ := x
    obtain ⟨hw, hb, hl, hh, hn⟩ := h
    have hv : validAffine W b lo hi m n = false := by
      cases e : validAffine W b lo hi m n
      · rfl
      · exact absurd ((validAffine_iff hw hb hl hh).mp e) hn
    rw [compiled.intervalAffine.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact intervalAffine_bound_le x

open scoped Classical in
/-- The allocation of `intervalAffineBatch`: 112 bytes on invalid input, `40 s m + 168`
otherwise. -/
theorem intervalAffineBatch_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.intervalAffineBatch.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidBatch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.1.toNat
            x.2.2.2.2.2.2.toNat then 112
      else 40 * (x.2.2.2.2.2.2.toNat * x.2.2.2.2.1.toNat) + 168 := by
  split_ifs with h
  · obtain ⟨W, b, lo, hi, m, n, s⟩ := x
    obtain ⟨hw, hb, hl, hh, hn⟩ := h
    have hv : validBatch W b lo hi m n s = false := by
      cases e : validBatch W b lo hi m n s
      · rfl
      · exact absurd ((validBatch_iff hw hb hl hh).mp e) hn
    rw [compiled.intervalAffineBatch.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact intervalAffineBatch_bound_le x

/-! ### The ends against the exact ranges -/

/-- Inclusion for every point of the box gives each end beyond the exact end of its coordinate,
and the order of the ends. -/
theorem ends_of_box {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c : Fin m → ℝ}
    {l u : Fin n → ℝ} {rl ru : Fin m → ℝ} (hlu : l ≤ u)
    (h : ∀ z ∈ Set.Icc l u, M *ᵥ z + c ∈ Set.Icc rl ru) :
    rl ≤ ru ∧ rl ≤ affLower M c l u ∧ affUpper M c l u ≤ ru := by
  have h1 : rl ≤ affLower M c l u := fun i => by
    have := (h _ (lowPoint_mem (w := M i) hlu)).1 i
    rw [affLower_apply, ← dot_lowPoint]
    exact this
  have h2 : affUpper M c l u ≤ ru := fun i => by
    have := (h _ (highPoint_mem (w := M i) hlu)).2 i
    rw [affUpper_apply, ← dot_highPoint]
    exact this
  refine ⟨fun i => (h1 i).trans (le_trans ?_ (h2 i)), h1, h2⟩
  rw [affLower_apply, affUpper_apply]
  have := lowerEnd_le_upperEnd (w := M i) hlu
  linarith

theorem box_of_valid {W lo hi : Array Float} {m n : ℕ} (hV : ValidMatVec W lo hi m n) :
    vec n lo ≤ vec n hi :=
  fun j => (hV.2.2.2.2.2.2 j.val j.isLt).2.2

/-! ### The statements for the Lean functions -/

/-- The statement of `intervalMatVec_master` for the native function, for arrays of fewer than
`2^29` elements. -/
theorem intervalMatVec_spec (W lo hi : Array Float) (m' n' : UInt64) (hw : W.size < 2 ^ 29)
    (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 29) :
    let r := intervalMatVec W lo hi m' n'
    let m := m'.toNat
    let n := n'.toNat
    let M := mat m n W
    let l := vec n lo
    let u := vec n hi
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidMatVec W lo hi m n) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
    (r.status = 0 → ValidMatVec W lo hi m n ∧ r.lo.size = m ∧ r.hi.size = m ∧
      (∀ i < m, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits) ∧
      vec m r.lo ≤ vec m r.hi ∧ vec m r.lo ≤ affLower M 0 l u ∧ affUpper M 0 l u ≤ vec m r.hi ∧
      (∀ z ∈ Set.Icc l u, M *ᵥ z ∈ Set.Icc (vec m r.lo) (vec m r.hi)) ∧
      ∀ i : Fin m,
        |vec m r.lo i - affLower M 0 l u i| ≤ n * (magnitude (M i) l u / 2 ^ 49 + 1 / 2 ^ 1071) ∧
        |vec m r.hi i - affUpper M 0 l u i| ≤ n * (magnitude (M i) l u / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
    (r.status = 1 → ValidMatVec W lo hi m n ∧ ∃ i : Fin m, 2 ^ 898 < magnitude (M i) l u) ∧
    (ValidMatVec W lo hi m n → (∀ i : Fin m, magnitude (M i) l u ≤ 2 ^ 898) → r.status = 0) := by
  intro r m n M l u
  have hw64 : W.size < 2 ^ 64 := hw.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3, hne⟩ := intervalMatVec_status W lo hi m' n'
  have h3' : r.status = 3 ↔ ¬ValidMatVec W lo hi m n := by
    rw [h3, ← validMatVec_iff hw64 hl64 hh64]
    simp
  have hacc : ValidMatVec W lo hi m n → (∀ i : Fin m, magnitude (M i) l u ≤ 2 ^ 898) →
      r.status = 0 := fun hV hm => by
    have hn : n'.toNat ≤ 2 ^ 29 := by
      have e : lo.size = n'.toNat := hV.2.2.2.1
      omega
    exact intervalMatVec_accepts hn hV hm
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1 => ?_, hacc⟩
  · obtain ⟨hV, s1, s2, hf, hbox⟩ := intervalMatVec_sound hw64 hl64 hh64 h0
    have hn : n'.toNat ≤ 2 ^ 29 := by
      have e : lo.size = n'.toNat := hV.2.2.2.1
      omega
    have hbox' : ∀ z ∈ Set.Icc l u, M *ᵥ z + 0 ∈ Set.Icc (vec m r.lo) (vec m r.hi) := by
      intro z hz; rw [add_zero]; exact hbox z hz
    obtain ⟨o1, o2, o3⟩ := ends_of_box (box_of_valid hV) hbox'
    exact ⟨hV, s1, s2, hf, o1, o2, o3, hbox, intervalMatVec_near hw64 hl64 hh64 hn h0⟩
  · have hV : ValidMatVec W lo hi m n := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1] at this
      exact absurd this (by decide)
    refine ⟨hV, ?_⟩
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have := hacc hV hall
    rw [h1] at this
    exact absurd this (by decide)

/-- The statement of `intervalAffine_master` for the native function, for arrays of fewer than
`2^29` elements. -/
theorem intervalAffine_spec (W b lo hi : Array Float) (m' n' : UInt64) (hw : W.size < 2 ^ 29)
    (hb : b.size < 2 ^ 29) (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 29) :
    let r := intervalAffine W b lo hi m' n'
    let m := m'.toNat
    let n := n'.toNat
    let M := mat m n W
    let c := vec m b
    let l := vec n lo
    let u := vec n hi
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidAffine W b lo hi m n) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
    (r.status = 0 → ValidAffine W b lo hi m n ∧ r.lo.size = m ∧ r.hi.size = m ∧
      (∀ i < m, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits) ∧
      vec m r.lo ≤ vec m r.hi ∧ vec m r.lo ≤ affLower M c l u ∧ affUpper M c l u ≤ vec m r.hi ∧
      (∀ z ∈ Set.Icc l u, M *ᵥ z + c ∈ Set.Icc (vec m r.lo) (vec m r.hi)) ∧
      ∀ i : Fin m,
        |vec m r.lo i - affLower M c l u i| ≤
          (n + 1) * ((magnitude (M i) l u + |c i|) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
        |vec m r.hi i - affUpper M c l u i| ≤
          (n + 1) * ((magnitude (M i) l u + |c i|) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
    (r.status = 1 → ValidAffine W b lo hi m n ∧ ∃ i : Fin m, 2 ^ 898 < magnitude (M i) l u + |c i|) ∧
    (ValidAffine W b lo hi m n → (∀ i : Fin m, magnitude (M i) l u + |c i| ≤ 2 ^ 898) →
      r.status = 0) := by
  intro r m n M c l u
  have hw64 : W.size < 2 ^ 64 := hw.trans (by norm_num)
  have hb64 : b.size < 2 ^ 64 := hb.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3, hne⟩ := intervalAffine_status W b lo hi m' n'
  have h3' : r.status = 3 ↔ ¬ValidAffine W b lo hi m n := by
    rw [h3, ← validAffine_iff hw64 hb64 hl64 hh64]
    simp
  have hacc : ValidAffine W b lo hi m n →
      (∀ i : Fin m, magnitude (M i) l u + |c i| ≤ 2 ^ 898) → r.status = 0 := fun hV hm => by
    have hn : n'.toNat < 2 ^ 29 := by
      have e : lo.size = n'.toNat := hV.1.2.2.2.1
      omega
    exact intervalAffine_accepts hn hV hm
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1 => ?_, hacc⟩
  · obtain ⟨hV, s1, s2, hf, hbox⟩ := intervalAffine_sound hw64 hb64 hl64 hh64 h0
    have hn : n'.toNat < 2 ^ 29 := by
      have e : lo.size = n'.toNat := hV.1.2.2.2.1
      omega
    obtain ⟨o1, o2, o3⟩ := ends_of_box (box_of_valid hV.1) hbox
    exact ⟨hV, s1, s2, hf, o1, o2, o3, hbox, intervalAffine_near hw64 hb64 hl64 hh64 hn h0⟩
  · have hV : ValidAffine W b lo hi m n := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1] at this
      exact absurd this (by decide)
    refine ⟨hV, ?_⟩
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have := hacc hV hall
    rw [h1] at this
    exact absurd this (by decide)

/-- The statement of `intervalAffineBatch_master` for the native function, for arrays of fewer
than `2^29` elements. -/
theorem intervalAffineBatch_spec (W b lo hi : Array Float) (m' n' s' : UInt64)
    (hw : W.size < 2 ^ 29) (hb : b.size < 2 ^ 29) (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 29) :
    let r := intervalAffineBatch W b lo hi m' n' s'
    let m := m'.toNat
    let n := n'.toNat
    let s := s'.toNat
    let M := mat m n W
    let c := vec m b
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidBatch W b lo hi m n s) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
    (r.status = 0 → ValidBatch W b lo hi m n s ∧ r.lo.size = s * m ∧ r.hi.size = s * m ∧
      (∀ e < s * m, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
      ∀ k < s,
        slice m k r.lo ≤ slice m k r.hi ∧
        slice m k r.lo ≤ affLower M c (slice n k lo) (slice n k hi) ∧
        affUpper M c (slice n k lo) (slice n k hi) ≤ slice m k r.hi ∧
        (∀ z ∈ Set.Icc (slice n k lo) (slice n k hi),
          M *ᵥ z + c ∈ Set.Icc (slice m k r.lo) (slice m k r.hi)) ∧
        ∀ i : Fin m,
          |slice m k r.lo i - affLower M c (slice n k lo) (slice n k hi) i| ≤
            (n + 1) * ((magnitude (M i) (slice n k lo) (slice n k hi) + |c i|) / 2 ^ 49 +
              1 / 2 ^ 1071) ∧
          |slice m k r.hi i - affUpper M c (slice n k lo) (slice n k hi) i| ≤
            (n + 1) * ((magnitude (M i) (slice n k lo) (slice n k hi) + |c i|) / 2 ^ 49 +
              1 / 2 ^ 1071)) ∧
    (r.status = 1 → ValidBatch W b lo hi m n s ∧
      ∃ k < s, ∃ i : Fin m, 2 ^ 898 < magnitude (M i) (slice n k lo) (slice n k hi) + |c i|) ∧
    (ValidBatch W b lo hi m n s →
      (∀ k < s, ∀ i : Fin m, magnitude (M i) (slice n k lo) (slice n k hi) + |c i| ≤ 2 ^ 898) →
      r.status = 0) := by
  intro r m n s M c
  have hw64 : W.size < 2 ^ 64 := hw.trans (by norm_num)
  have hb64 : b.size < 2 ^ 64 := hb.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3, hne⟩ := intervalAffineBatch_status W b lo hi m' n' s'
  have h3' : r.status = 3 ↔ ¬ValidBatch W b lo hi m n s := by
    rw [h3, ← validBatch_iff hw64 hb64 hl64 hh64]
    simp
  have hacc : ValidBatch W b lo hi m n s →
      (∀ k < s, ∀ i : Fin m, magnitude (M i) (slice n k lo) (slice n k hi) + |c i| ≤ 2 ^ 898) →
      r.status = 0 := fun hV hm => intervalAffineBatch_accepts hl hV hm
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1 => ?_, hacc⟩
  · obtain ⟨hV, s1, s2, hf, hper⟩ := intervalAffineBatch_sound hw64 hb64 hl hh64 h0
    refine ⟨hV, s1, s2, hf, fun k hk => ?_⟩
    obtain ⟨hbox, hdist⟩ := hper k hk
    have hlu : slice n k lo ≤ slice n k hi := by
      have := (slice_facts hV hk).1
      rwa [vec_slice, vec_slice] at this
    obtain ⟨o1, o2, o3⟩ := ends_of_box hlu hbox
    exact ⟨o1, o2, o3, hbox, hdist⟩
  · have hV : ValidBatch W b lo hi m n s := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1] at this
      exact absurd this (by decide)
    refine ⟨hV, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have := hacc hV hall
    rw [h1] at this
    exact absurd this (by decide)

/-! ### Master theorems -/

open scoped Classical in
/-- **The interval matrix-vector map.**  The export `intervalMatVec`, called on arrays `W`, `lo`,
and `hi` of binary64 words and words `m` and `n`, returns without a trap, allocating at most 112
bytes on invalid input of arrays below `2^64` elements, which every array in memory is, and `40 m + 168` bytes otherwise, a vector of intervals `r` with status 0,
1, or 3; status 3 exactly when the input is not `ValidMatVec`, and empty arrays unless the status is 0.  Write `M` for the matrix
that `W` stores by rows, `l` and `u` for the box that `lo` and `hi` give, and `Sᵢ` for the
magnitude `Σⱼ |Mᵢⱼ| max(|lⱼ|, |uⱼ|)` of row `i`.  An accepted `r` comes from valid input and holds
`m` finite ordered ends in each array, beyond the exact ends `W⁺ l + W⁻ u` and `W⁺ u + W⁻ l` of
each coordinate; the box of its ends contains `M z` for every `z` of the input box; and each end
lies within `n (Sᵢ 2^-49 + 2^-1071)` of the exact end.  Status 1 comes from valid input with a row
of `Sᵢ > 2^898`, and valid input whose rows all have `Sᵢ ≤ 2^898` is accepted. -/
theorem intervalMatVec_master :
    Verified.Master compiled.module compiled.tables "intervalMatVec"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMatVec x.1 x.2.1 x.2.2.1 x.2.2.2.1.toNat x.2.2.2.2.toNat then 112
        else 40 * x.2.2.2.1.toNat + 168)
      (fun _ : Array Float × Array Float × Array Float × UInt64 × UInt64 => True)
      (fun x (r : IntervalVec) =>
        let W := x.1
        let lo := x.2.1
        let hi := x.2.2.1
        let m := x.2.2.2.1.toNat
        let n := x.2.2.2.2.toNat
        let M := mat m n W
        let l := vec n lo
        let u := vec n hi
        (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
        (r.status = 3 ↔ ¬ValidMatVec W lo hi m n) ∧
        (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
        (r.status = 0 → ValidMatVec W lo hi m n ∧ r.lo.size = m ∧ r.hi.size = m ∧
          (∀ i < m, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits) ∧
          vec m r.lo ≤ vec m r.hi ∧ vec m r.lo ≤ affLower M 0 l u ∧
          affUpper M 0 l u ≤ vec m r.hi ∧
          (∀ z ∈ Set.Icc l u, M *ᵥ z ∈ Set.Icc (vec m r.lo) (vec m r.hi)) ∧
          ∀ i : Fin m,
            |vec m r.lo i - affLower M 0 l u i| ≤
              n * (magnitude (M i) l u / 2 ^ 49 + 1 / 2 ^ 1071) ∧
            |vec m r.hi i - affUpper M 0 l u i| ≤
              n * (magnitude (M i) l u / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
        (r.status = 1 → ValidMatVec W lo hi m n ∧ ∃ i : Fin m, 2 ^ 898 < magnitude (M i) l u) ∧
        (ValidMatVec W lo hi m n → (∀ i : Fin m, magnitude (M i) l u ≤ 2 ^ 898) →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.intervalMatVec.trapFree) nofun intervalMatVec_export
    (fun x _ _ _ h => h.mono (intervalMatVec_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (intervalMatVec_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩, _⟩⟩⟩ _ =>
      intervalMatVec_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32)

open scoped Classical in
/-- **The interval affine map.**  The export `intervalAffine`, called on arrays `W`, `b`, `lo`,
and `hi` of binary64 words and words `m` and `n`, returns without a trap, allocating at most 112
bytes on invalid input of arrays below `2^64` elements, which every array in memory is, and `40 m + 168` bytes otherwise, a vector of intervals `r` with status 0,
1, or 3; status 3 exactly when the input is not `ValidAffine`, and empty arrays unless the status is 0.  With `M`, `l`, `u`, and `Sᵢ`
as for `intervalMatVec_master` and `c` the bias: an accepted `r` comes from valid input and holds
`m` finite ordered ends in each array, beyond the exact ends `W⁺ l + W⁻ u + c` and
`W⁺ u + W⁻ l + c` of each coordinate; the box of its ends contains `M z + c` for every `z` of the
input box; and each end lies within `(n + 1) ((Sᵢ + |cᵢ|) 2^-49 + 2^-1071)` of the exact end.
Status 1 comes from valid input with a row of `Sᵢ + |cᵢ| > 2^898`, and valid input whose rows all
have `Sᵢ + |cᵢ| ≤ 2^898` is accepted. -/
theorem intervalAffine_master :
    Verified.Master compiled.module compiled.tables "intervalAffine"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidAffine x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat then 112
        else 40 * x.2.2.2.2.1.toNat + 168)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 => True)
      (fun x (r : IntervalVec) =>
        let W := x.1
        let b := x.2.1
        let lo := x.2.2.1
        let hi := x.2.2.2.1
        let m := x.2.2.2.2.1.toNat
        let n := x.2.2.2.2.2.toNat
        let M := mat m n W
        let c := vec m b
        let l := vec n lo
        let u := vec n hi
        (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
        (r.status = 3 ↔ ¬ValidAffine W b lo hi m n) ∧
        (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
        (r.status = 0 → ValidAffine W b lo hi m n ∧ r.lo.size = m ∧ r.hi.size = m ∧
          (∀ i < m, Finite r.lo[i]!.toBits ∧ Finite r.hi[i]!.toBits) ∧
          vec m r.lo ≤ vec m r.hi ∧ vec m r.lo ≤ affLower M c l u ∧
          affUpper M c l u ≤ vec m r.hi ∧
          (∀ z ∈ Set.Icc l u, M *ᵥ z + c ∈ Set.Icc (vec m r.lo) (vec m r.hi)) ∧
          ∀ i : Fin m,
            |vec m r.lo i - affLower M c l u i| ≤
              (n + 1) * ((magnitude (M i) l u + |c i|) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
            |vec m r.hi i - affUpper M c l u i| ≤
              (n + 1) * ((magnitude (M i) l u + |c i|) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
        (r.status = 1 → ValidAffine W b lo hi m n ∧
          ∃ i : Fin m, 2 ^ 898 < magnitude (M i) l u + |c i|) ∧
        (ValidAffine W b lo hi m n → (∀ i : Fin m, magnitude (M i) l u + |c i| ≤ 2 ^ 898) →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.intervalAffine.trapFree) nofun intervalAffine_export
    (fun x _ _ _ h => h.mono (intervalAffine_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (intervalAffine_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      intervalAffine_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)

open scoped Classical in
/-- **The batched interval affine map.**  The export `intervalAffineBatch`, called on arrays `W`,
`b`, `lo`, and `hi` of binary64 words and words `m`, `n`, and `s`, returns without a trap,
allocating at most 112 bytes on invalid input of arrays below `2^64` elements and
`40 s m + 168` bytes otherwise, a vector of intervals `r` with status 0, 1, or 3; status
3 exactly when the input is not `ValidBatch`, and empty arrays unless the status is 0.  Input `k`
of the `s` inputs is the box of the slices of `lo` and `hi` from `k n`, and output `k` the slices
of `r` from `k m`.  An accepted `r` comes from valid input and holds `s m` finite ends in each
array; for every input `k` its output slices are ordered, lie beyond the exact ends
`W⁺ l + W⁻ u + c` and `W⁺ u + W⁻ l + c` of each coordinate, contain `M z + c` for every `z` of
input `k`'s box, and lie within `(n + 1) ((Sₖᵢ + |cᵢ|) 2^-49 + 2^-1071)` of the exact ends.
Status 1 comes from valid input with some `Sₖᵢ + |cᵢ| > 2^898`, and valid input whose rows all
have `Sₖᵢ + |cᵢ| ≤ 2^898` on every input is accepted. -/
theorem intervalAffineBatch_master :
    Verified.Master compiled.module compiled.tables "intervalAffineBatch"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidBatch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.1.toNat
            x.2.2.2.2.2.2.toNat then 112
        else 40 * (x.2.2.2.2.2.2.toNat * x.2.2.2.2.1.toNat) + 168)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64 =>
        True)
      (fun x (r : IntervalVec) =>
        let W := x.1
        let b := x.2.1
        let lo := x.2.2.1
        let hi := x.2.2.2.1
        let m := x.2.2.2.2.1.toNat
        let n := x.2.2.2.2.2.1.toNat
        let s := x.2.2.2.2.2.2.toNat
        let M := mat m n W
        let c := vec m b
        (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
        (r.status = 3 ↔ ¬ValidBatch W b lo hi m n s) ∧
        (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
        (r.status = 0 → ValidBatch W b lo hi m n s ∧ r.lo.size = s * m ∧ r.hi.size = s * m ∧
          (∀ e < s * m, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
          ∀ k < s,
            slice m k r.lo ≤ slice m k r.hi ∧
            slice m k r.lo ≤ affLower M c (slice n k lo) (slice n k hi) ∧
            affUpper M c (slice n k lo) (slice n k hi) ≤ slice m k r.hi ∧
            (∀ z ∈ Set.Icc (slice n k lo) (slice n k hi),
              M *ᵥ z + c ∈ Set.Icc (slice m k r.lo) (slice m k r.hi)) ∧
            ∀ i : Fin m,
              |slice m k r.lo i - affLower M c (slice n k lo) (slice n k hi) i| ≤
                (n + 1) * ((magnitude (M i) (slice n k lo) (slice n k hi) + |c i|) / 2 ^ 49 +
                  1 / 2 ^ 1071) ∧
              |slice m k r.hi i - affUpper M c (slice n k lo) (slice n k hi) i| ≤
                (n + 1) * ((magnitude (M i) (slice n k lo) (slice n k hi) + |c i|) / 2 ^ 49 +
                  1 / 2 ^ 1071)) ∧
        (r.status = 1 → ValidBatch W b lo hi m n s ∧
          ∃ k < s, ∃ i : Fin m, 2 ^ 898 < magnitude (M i) (slice n k lo) (slice n k hi) + |c i|) ∧
        (ValidBatch W b lo hi m n s →
          (∀ k < s, ∀ i : Fin m, magnitude (M i) (slice n k lo) (slice n k hi) + |c i| ≤ 2 ^ 898) →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.intervalAffineBatch.trapFree) nofun intervalAffineBatch_export
    (fun x _ _ _ h => h.mono (intervalAffineBatch_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (intervalAffineBatch_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      intervalAffineBatch_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)

#print axioms intervalMatVec_master
#print axioms intervalAffine_master
#print axioms intervalAffine_sound
#print axioms intervalMatVec_sound
#print axioms image_affine_coord
#print axioms affine_mem_box
#print axioms hasDerivAt_affine
#print axioms iteratedDeriv_affine
#print axioms deriv_affine_mem
#print axioms intervalMatVec_deriv
#print axioms intervalAffineBatch_master
#print axioms intervalAffineBatch_sound
#print axioms intervalMatVec_rows
#print axioms intervalAffine_rows
#print axioms intervalAffineBatch_rows
#print axioms iteratedDeriv_affine_of_differentiable
#print axioms iteratedDeriv_affine_near
#print axioms hasDerivAt_iteratedDeriv_affine
#print axioms iteratedDeriv_affine_mem
#print axioms intervalMatVec_iteratedDeriv

end Library.Numerics.LinearAlgebra.Interval.Affine
