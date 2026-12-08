module

public import Library.Numerics.LinearAlgebra.Interval.Channel.Compiled
public import Library.Numerics.LinearAlgebra.Interval.Channel.Proof
public import Library.Numerics.LinearAlgebra.Interval.Channel.Augment
public import Library.Numerics.LinearAlgebra.Interval.Affine.Master

@[expose] public section

/-!
The master theorems of the channel contractions: the exports `channelMatVec` and `channelAffine`
of `compiled.module`, called from a ready store on any arrays and dimensions, return without a
trap, allocating at most 112 bytes on invalid input and `40 m s + 168` bytes otherwise, a vector
of intervals whose status and ends the theorems relate to the specification: for every box `k`
of the channel-first input, read by `col s k n`, the outputs `col s k m` of the result contain
`W z` or `W z + b` for every `z` of the box.  An array of `2^64` or more elements cannot be
represented, so the first case covers every invalid input of a call.  An array in memory has fewer
than `2^29` elements, which gives the size conditions of the distance and acceptance theorems.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

theorem channelMatVec_export :
    ({ name := "channelMatVec", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem channelAffine_export :
    ({ name := "channelAffine", funcIdx := 20 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem channelMatVec_bound_le
    (x : Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.channelMatVec.bound x ≤ 40 * (x.2.2.2.1.toNat * x.2.2.2.2.2.toNat) + 168 := by
  obtain ⟨W, lo, hi, m, n, s⟩ := x
  have hle : (m * s).toNat ≤ m.toNat * s.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  rw [compiled.channelMatVec.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

theorem channelAffine_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.channelAffine.bound x ≤ 40 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) + 168 := by
  obtain ⟨W, b, lo, hi, m, n, s⟩ := x
  have hle : (m * s).toNat ≤ m.toNat * s.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  rw [compiled.channelAffine.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- The allocation of `channelMatVec`: 112 bytes on invalid input, `40 m s + 168` otherwise. -/
theorem channelMatVec_alloc
    (x : Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.channelMatVec.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidChannel x.1 x.2.1 x.2.2.1 x.2.2.2.1.toNat x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat
        then 112
      else 40 * (x.2.2.2.1.toNat * x.2.2.2.2.2.toNat) + 168 := by
  split_ifs with h
  · obtain ⟨W, lo, hi, m, n, s⟩ := x
    obtain ⟨hw, hl, hh, hn⟩ := h
    have hv : validChannel W lo hi m n s = false := by
      cases e : validChannel W lo hi m n s
      · rfl
      · exact absurd ((validChannel_iff hw hl hh).mp e) hn
    rw [compiled.channelMatVec.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact channelMatVec_bound_le x

open scoped Classical in
/-- The allocation of `channelAffine`: 112 bytes on invalid input, `40 m s + 168` otherwise. -/
theorem channelAffine_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.channelAffine.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧ x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidBatch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.1.toNat
            x.2.2.2.2.2.2.toNat then 112
      else 40 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) + 168 := by
  split_ifs with h
  · obtain ⟨W, b, lo, hi, m, n, s⟩ := x
    obtain ⟨hw, hb, hl, hh, hn⟩ := h
    have hv : validBatch W b lo hi m n s = false := by
      cases e : validBatch W b lo hi m n s
      · rfl
      · exact absurd ((validBatch_iff hw hb hl hh).mp e) hn
    rw [compiled.channelAffine.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact channelAffine_bound_le x

/-! ### The statements for the Lean functions -/

/-- The statement of `channelMatVec_master` for the native function, for arrays of fewer than
`2^29` elements. -/
theorem channelMatVec_spec (W lo hi : Array Float) (m' n' s' : UInt64) (hw : W.size < 2 ^ 29)
    (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 29) :
    let r := channelMatVec W lo hi m' n' s'
    let m := m'.toNat
    let n := n'.toNat
    let s := s'.toNat
    let M := mat m n W
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidChannel W lo hi m n s) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
    (r.status = 0 → ValidChannel W lo hi m n s ∧ r.lo.size = m * s ∧ r.hi.size = m * s ∧
      (∀ e < m * s, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
      ∀ k < s,
        col s k m r.lo ≤ col s k m r.hi ∧
        col s k m r.lo ≤ affLower M 0 (col s k n lo) (col s k n hi) ∧
        affUpper M 0 (col s k n lo) (col s k n hi) ≤ col s k m r.hi ∧
        (∀ z ∈ Set.Icc (col s k n lo) (col s k n hi),
          M *ᵥ z ∈ Set.Icc (col s k m r.lo) (col s k m r.hi)) ∧
        ∀ i : Fin m,
          |col s k m r.lo i - affLower M 0 (col s k n lo) (col s k n hi) i| ≤
            n * (magnitude (M i) (col s k n lo) (col s k n hi) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
          |col s k m r.hi i - affUpper M 0 (col s k n lo) (col s k n hi) i| ≤
            n * (magnitude (M i) (col s k n lo) (col s k n hi) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
    (r.status = 1 → ValidChannel W lo hi m n s ∧
      ∃ k < s, ∃ i : Fin m, 2 ^ 898 < magnitude (M i) (col s k n lo) (col s k n hi)) ∧
    (ValidChannel W lo hi m n s →
      (∀ k < s, ∀ i : Fin m, magnitude (M i) (col s k n lo) (col s k n hi) ≤ 2 ^ 898) →
      r.status = 0) := by
  intro r m n s M
  have hw64 : W.size < 2 ^ 64 := hw.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3, hne⟩ := channelMatVec_status W lo hi m' n' s'
  have h3' : r.status = 3 ↔ ¬ValidChannel W lo hi m n s := by
    rw [h3, ← validChannel_iff hw64 hl64 hh64]
    simp
  have hacc : ValidChannel W lo hi m n s →
      (∀ k < s, ∀ i : Fin m, magnitude (M i) (col s k n lo) (col s k n hi) ≤ 2 ^ 898) →
      r.status = 0 := fun hV hm => channelMatVec_accepts hl hV hm
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1 => ?_, hacc⟩
  · obtain ⟨hV, s1, s2, hf, hper⟩ := channelMatVec_sound hw64 hl hh64 h0
    refine ⟨hV, s1, s2, hf, fun k hk => ?_⟩
    obtain ⟨hbox, hdist⟩ := hper k hk
    have hlu : col s k n lo ≤ col s k n hi := by
      have := (col_facts hV.2.2.2.2.2.2.2 hk).1
      rwa [vec_col, vec_col] at this
    have hbox' : ∀ z ∈ Set.Icc (col s k n lo) (col s k n hi),
        M *ᵥ z + 0 ∈ Set.Icc (col s k m r.lo) (col s k m r.hi) := by
      intro z hz; rw [add_zero]; exact hbox z hz
    obtain ⟨o1, o2, o3⟩ := ends_of_box hlu hbox'
    exact ⟨o1, o2, o3, hbox, hdist⟩
  · have hV : ValidChannel W lo hi m n s := by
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

/-- The statement of `channelAffine_master` for the native function, for arrays of fewer than
`2^29` elements. -/
theorem channelAffine_spec (W b lo hi : Array Float) (m' n' s' : UInt64)
    (hw : W.size < 2 ^ 29) (hb : b.size < 2 ^ 29) (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 29) :
    let r := channelAffine W b lo hi m' n' s'
    let m := m'.toNat
    let n := n'.toNat
    let s := s'.toNat
    let M := mat m n W
    let c := vec m b
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidBatch W b lo hi m n s) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
    (r.status = 0 → ValidBatch W b lo hi m n s ∧ r.lo.size = m * s ∧ r.hi.size = m * s ∧
      (∀ e < m * s, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
      ∀ k < s,
        col s k m r.lo ≤ col s k m r.hi ∧
        col s k m r.lo ≤ affLower M c (col s k n lo) (col s k n hi) ∧
        affUpper M c (col s k n lo) (col s k n hi) ≤ col s k m r.hi ∧
        (∀ z ∈ Set.Icc (col s k n lo) (col s k n hi),
          M *ᵥ z + c ∈ Set.Icc (col s k m r.lo) (col s k m r.hi)) ∧
        ∀ i : Fin m,
          |col s k m r.lo i - affLower M c (col s k n lo) (col s k n hi) i| ≤
            (n + 1) * ((magnitude (M i) (col s k n lo) (col s k n hi) + |c i|) / 2 ^ 49 +
              1 / 2 ^ 1071) ∧
          |col s k m r.hi i - affUpper M c (col s k n lo) (col s k n hi) i| ≤
            (n + 1) * ((magnitude (M i) (col s k n lo) (col s k n hi) + |c i|) / 2 ^ 49 +
              1 / 2 ^ 1071)) ∧
    (r.status = 1 → ValidBatch W b lo hi m n s ∧
      ∃ k < s, ∃ i : Fin m, 2 ^ 898 < magnitude (M i) (col s k n lo) (col s k n hi) + |c i|) ∧
    (ValidBatch W b lo hi m n s →
      (∀ k < s, ∀ i : Fin m, magnitude (M i) (col s k n lo) (col s k n hi) + |c i| ≤ 2 ^ 898) →
      r.status = 0) := by
  intro r m n s M c
  have hw64 : W.size < 2 ^ 64 := hw.trans (by norm_num)
  have hb64 : b.size < 2 ^ 64 := hb.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3, hne⟩ := channelAffine_status W b lo hi m' n' s'
  have h3' : r.status = 3 ↔ ¬ValidBatch W b lo hi m n s := by
    rw [h3, ← validBatch_iff hw64 hb64 hl64 hh64]
    simp
  have hacc : ValidBatch W b lo hi m n s →
      (∀ k < s, ∀ i : Fin m, magnitude (M i) (col s k n lo) (col s k n hi) + |c i| ≤ 2 ^ 898) →
      r.status = 0 := fun hV hm => channelAffine_accepts hl hV hm
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1 => ?_, hacc⟩
  · obtain ⟨hV, s1, s2, hf, hper⟩ := channelAffine_sound hw64 hb64 hl hh64 h0
    refine ⟨hV, s1, s2, hf, fun k hk => ?_⟩
    obtain ⟨hbox, hdist⟩ := hper k hk
    have hlu : col s k n lo ≤ col s k n hi := by
      have := (col_facts hV.2.2.2.2.2.2.2.2.2 hk).1
      rwa [vec_col, vec_col] at this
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
/-- **Master theorem of `channelMatVec`.**  The export, called from a ready store on any arrays
`W`, `lo`, `hi` and words `m`, `n`, `s`, returns without a trap, allocating at most 112 bytes on
invalid input and `40 m s + 168` bytes otherwise, a vector of intervals `r` with status 0, 1, or 3;
status 3 exactly when the input is not `ValidChannel`, and empty arrays unless the status is 0.
Box `k` of the `s` boxes is the channel-first column `col s k n` of `lo` and `hi`, and its outputs
are `col s k m` of `r`, at `i s + k`.  An accepted `r` comes from valid input and holds `m s`
finite ends in each array; for every box `k` its outputs are ordered, lie beyond the exact ends
`W⁺ l + W⁻ u` and `W⁺ u + W⁻ l` of each coordinate, contain `M z` for every `z` of box `k`, and
lie within `n (Sₖᵢ 2^-49 + 2^-1071)` of the exact ends.  Status 1 comes from valid input with some
`Sₖᵢ > 2^898`, and valid input whose rows all have `Sₖᵢ ≤ 2^898` on every box is accepted. -/
theorem channelMatVec_master :
    Verified.Master compiled.module compiled.tables "channelMatVec"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬ValidChannel x.1 x.2.1 x.2.2.1 x.2.2.2.1.toNat x.2.2.2.2.1.toNat x.2.2.2.2.2.toNat
        then 112
        else 40 * (x.2.2.2.1.toNat * x.2.2.2.2.2.toNat) + 168)
      (fun _ : Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64 => True)
      (fun x (r : IntervalVec) =>
        let W := x.1
        let lo := x.2.1
        let hi := x.2.2.1
        let m := x.2.2.2.1.toNat
        let n := x.2.2.2.2.1.toNat
        let s := x.2.2.2.2.2.toNat
        let M := mat m n W
        (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
        (r.status = 3 ↔ ¬ValidChannel W lo hi m n s) ∧
        (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[]) ∧
        (r.status = 0 → ValidChannel W lo hi m n s ∧ r.lo.size = m * s ∧ r.hi.size = m * s ∧
          (∀ e < m * s, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
          ∀ k < s,
            col s k m r.lo ≤ col s k m r.hi ∧
            col s k m r.lo ≤ affLower M 0 (col s k n lo) (col s k n hi) ∧
            affUpper M 0 (col s k n lo) (col s k n hi) ≤ col s k m r.hi ∧
            (∀ z ∈ Set.Icc (col s k n lo) (col s k n hi),
              M *ᵥ z ∈ Set.Icc (col s k m r.lo) (col s k m r.hi)) ∧
            ∀ i : Fin m,
              |col s k m r.lo i - affLower M 0 (col s k n lo) (col s k n hi) i| ≤
                n * (magnitude (M i) (col s k n lo) (col s k n hi) / 2 ^ 49 + 1 / 2 ^ 1071) ∧
              |col s k m r.hi i - affUpper M 0 (col s k n lo) (col s k n hi) i| ≤
                n * (magnitude (M i) (col s k n lo) (col s k n hi) / 2 ^ 49 + 1 / 2 ^ 1071)) ∧
        (r.status = 1 → ValidChannel W lo hi m n s ∧
          ∃ k < s, ∃ i : Fin m, 2 ^ 898 < magnitude (M i) (col s k n lo) (col s k n hi)) ∧
        (ValidChannel W lo hi m n s →
          (∀ k < s, ∀ i : Fin m, magnitude (M i) (col s k n lo) (col s k n hi) ≤ 2 ^ 898) →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.channelMatVec.trapFree) nofun channelMatVec_export
    (fun x _ _ _ h => h.mono (channelMatVec_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (channelMatVec_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩, _⟩⟩⟩ _ =>
      channelMatVec_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32)

open scoped Classical in
/-- **Master theorem of `channelAffine`.**  The export, called from a ready store on any arrays
`W`, `b`, `lo`, `hi` and words `m`, `n`, `s`, returns without a trap, allocating at most 112 bytes
on invalid input and `40 m s + 168` bytes otherwise, a vector of intervals `r` with status 0, 1,
or 3; status 3 exactly when the input is not `ValidBatch`, and empty arrays unless the status is 0.
Box `k` of the `s` boxes is the channel-first column `col s k n` of `lo` and `hi`, and its outputs
are `col s k m` of `r`, at `i s + k`.  An accepted `r` comes from valid input and holds `m s`
finite ends in each array; for every box `k` its outputs are ordered, lie beyond the exact ends
`W⁺ l + W⁻ u + c` and `W⁺ u + W⁻ l + c` of each coordinate, contain `M z + c` for every `z` of
box `k`, and lie within `(n + 1) ((Sₖᵢ + |cᵢ|) 2^-49 + 2^-1071)` of the exact ends.  Status 1
comes from valid input with some `Sₖᵢ + |cᵢ| > 2^898`, and valid input whose rows all have
`Sₖᵢ + |cᵢ| ≤ 2^898` on every box is accepted. -/
theorem channelAffine_master :
    Verified.Master compiled.module compiled.tables "channelAffine"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidBatch x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.1.toNat
            x.2.2.2.2.2.2.toNat then 112
        else 40 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) + 168)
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
        (r.status = 0 → ValidBatch W b lo hi m n s ∧ r.lo.size = m * s ∧ r.hi.size = m * s ∧
          (∀ e < m * s, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits) ∧
          ∀ k < s,
            col s k m r.lo ≤ col s k m r.hi ∧
            col s k m r.lo ≤ affLower M c (col s k n lo) (col s k n hi) ∧
            affUpper M c (col s k n lo) (col s k n hi) ≤ col s k m r.hi ∧
            (∀ z ∈ Set.Icc (col s k n lo) (col s k n hi),
              M *ᵥ z + c ∈ Set.Icc (col s k m r.lo) (col s k m r.hi)) ∧
            ∀ i : Fin m,
              |col s k m r.lo i - affLower M c (col s k n lo) (col s k n hi) i| ≤
                (n + 1) * ((magnitude (M i) (col s k n lo) (col s k n hi) + |c i|) / 2 ^ 49 +
                  1 / 2 ^ 1071) ∧
              |col s k m r.hi i - affUpper M c (col s k n lo) (col s k n hi) i| ≤
                (n + 1) * ((magnitude (M i) (col s k n lo) (col s k n hi) + |c i|) / 2 ^ 49 +
                  1 / 2 ^ 1071)) ∧
        (r.status = 1 → ValidBatch W b lo hi m n s ∧
          ∃ k < s, ∃ i : Fin m, 2 ^ 898 < magnitude (M i) (col s k n lo) (col s k n hi) + |c i|) ∧
        (ValidBatch W b lo hi m n s →
          (∀ k < s, ∀ i : Fin m, magnitude (M i) (col s k n lo) (col s k n hi) + |c i| ≤ 2 ^ 898) →
          r.status = 0)) :=
  .of_trapFree (.ofA compiled.channelAffine.trapFree) nofun channelAffine_export
    (fun x _ _ _ h => h.mono (channelAffine_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (channelAffine_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      channelAffine_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)

#print axioms channelMatVec_master
#print axioms channelAffine_master
#print axioms channelMatVec_sound
#print axioms channelAffine_sound
#print axioms channelMatVec_accepts
#print axioms channelAffine_accepts
#print axioms channelMatVec_rows
#print axioms channelAffine_rows
#print axioms colDot_eq
#print axioms of_push_one
#print axioms dotEnclosure_push_one
#print axioms dotEnclosure_master_push_one

end Library.Numerics.LinearAlgebra.Interval.Channel
