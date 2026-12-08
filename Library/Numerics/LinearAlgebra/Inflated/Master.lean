module

public import Library.Numerics.LinearAlgebra.Inflated.Compiled
public import Library.Numerics.LinearAlgebra.Inflated.Accept
public import Verified.Master

@[expose] public section

/-!
The master theorem of the interval dot product by error inflation: the export `dotEnclosure` of
`compiled.module`, called from a ready store on any three arrays of binary64 words, returns
without a trap and without allocating an interval whose status and ends `dotEnclosure_master`
relates to the specification of `Library.Numerics.LinearAlgebra.Interval`, the specification of
`intervalDot_master`.  An array in memory has fewer than `2^29` elements, which gives the size
conditions of `dotEnclosure_accepts`, `dotEnclosure_rejects`, and `dotEnclosure_near`.
-/

namespace Library.Numerics.LinearAlgebra.Inflated

open Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval (Valid vec lowerEnd upperEnd magnitude
  lowerEnd_le_upperEnd vec_le_of_valid validDot_iff)
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

theorem dotEnclosure_export :
    ({ name := "dotEnclosure", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The statement of `dotEnclosure_master` for the native function, for arrays of fewer than
`2^29` elements. -/
theorem dotEnclosure_spec (w lo hi : Array Float) (hw : w.size < 2 ^ 29) (hl : lo.size < 2 ^ 29)
    (hh : hi.size < 2 ^ 29) :
    let r := dotEnclosure w lo hi
    let n := w.size
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬Valid w lo hi) ∧
    (r.status = 0 → Valid w lo hi ∧ Finite r.lo.toBits ∧ Finite r.hi.toBits ∧
      value r.lo.toBits ≤ value r.hi.toBits ∧
      value r.lo.toBits ≤ lowerEnd (vec n w) (vec n lo) (vec n hi) ∧
      upperEnd (vec n w) (vec n lo) (vec n hi) ≤ value r.hi.toBits ∧
      (∀ z ∈ Set.Icc (vec n lo) (vec n hi), Contains r (vec n w ⬝ᵥ z)) ∧
      |value r.lo.toBits - lowerEnd (vec n w) (vec n lo) (vec n hi)| ≤
        2 * (n / (2 ^ 53 - n)) * magnitude (vec n w) (vec n lo) (vec n hi) * (1 + 1 / 2 ^ 18) +
          magnitude (vec n w) (vec n lo) (vec n hi) / 2 ^ 50 + (n + 1) / 2 ^ 1071 ∧
      |value r.hi.toBits - upperEnd (vec n w) (vec n lo) (vec n hi)| ≤
        2 * (n / (2 ^ 53 - n)) * magnitude (vec n w) (vec n lo) (vec n hi) * (1 + 1 / 2 ^ 18) +
          magnitude (vec n w) (vec n lo) (vec n hi) / 2 ^ 50 + (n + 1) / 2 ^ 1071) ∧
    (r.status = 1 → Valid w lo hi ∧
      2 ^ 1021 * (1 - 1 / 2 ^ 20) < magnitude (vec n w) (vec n lo) (vec n hi)) ∧
    (Valid w lo hi → magnitude (vec n w) (vec n lo) (vec n hi) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) →
      r.status = 0) ∧
    (Valid w lo hi → 2 ^ 1021 < magnitude (vec n w) (vec n lo) (vec n hi) → r.status = 1) ∧
    (w.size = 0 → lo.size = 0 → hi.size = 0 →
      r.status = 0 ∧ value r.lo.toBits = 0 ∧ value r.hi.toBits = 0) := by
  have hw64 : w.size < 2 ^ 64 := hw.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3⟩ := dotEnclosure_status w lo hi
  have h3' : (dotEnclosure w lo hi).status = 3 ↔ ¬Valid w lo hi := by
    rw [h3, ← validDot_iff hw64 hl64 hh64]
    simp
  refine ⟨hs, h3', fun h0 => ?_, fun h1 => ?_, fun hv hm => dotEnclosure_accepts hw.le hv hm,
    fun hv hm => dotEnclosure_rejects hw.le hv hm, fun e1 e2 e3 => ?_⟩
  · obtain ⟨hv, f1, f2, b1, b2⟩ := dotEnclosure_ends hw64 hl64 hh64 h0
    obtain ⟨-, hc⟩ := dotEnclosure_sound hw64 hl64 hh64 h0
    obtain ⟨d1, d2⟩ := dotEnclosure_near hw.le hl64 hh64 h0
    have hle := lowerEnd_le_upperEnd (w := vec w.size w) (vec_le_of_valid hv)
    exact ⟨hv, f1, f2, b1.trans (hle.trans b2), b1, b2, hc, d1, d2⟩
  · have hv : Valid w lo hi := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1] at this
      exact absurd this (by decide)
    refine ⟨hv, lt_of_not_ge fun hm => ?_⟩
    have := dotEnclosure_accepts hw.le hv hm
    rw [h1] at this
    exact absurd this (by decide)
  · rw [Array.eq_empty_of_size_eq_zero e1, Array.eq_empty_of_size_eq_zero e2,
      Array.eq_empty_of_size_eq_zero e3, dotEnclosure_empty]
    exact ⟨rfl, zero_lit_value.2, zero_lit_value.2⟩

/-- **The interval dot product by error inflation.**  The export `dotEnclosure`, called on arrays
`w`, `lo`, and `hi` of binary64 words, returns without a trap and without allocating an interval
`r` with status 0, 1, or 3.  Write `n` for the length of `w`, `v` for the vector of the values of
an array's first `n` words, `γ_n = n / (2^53 - n)`, and `S = Σᵢ |wᵢ| max(|loᵢ|, |hiᵢ|)`.  Status 3
means invalid input: `lo` or `hi` differs from `w` in length, an element is not finite, or
`lo[i] > hi[i]`.  An accepted `r` (status 0) comes from valid input, has finite ordered ends, and
contains `v w ⬝ᵥ z` for every `z` of the box `v lo ≤ z ≤ v hi`; its lower end is at most
`lowerEnd`, the smallest such value, and its upper end at least `upperEnd`, the largest; and each
end lies within `2 γ_n S (1 + 2^-18) + S 2^-50 + (n + 1) 2^-1071` of the corresponding exact end.
Status 1 comes from valid input with `S > 2^1021 (1 - 2^-20)`; valid input with
`S ≤ 2^1021 (1 - 2^-20)` is accepted, and valid input with `S > 2^1021` has status 1.  Three
empty arrays give the point 0. -/
theorem dotEnclosure_master :
    Verified.Master compiled.module compiled.tables "dotEnclosure" (fun _ => 0)
      (fun _ : Array Float × Array Float × Array Float => True)
      (fun x (r : Interval) =>
        let w := x.1
        let lo := x.2.1
        let hi := x.2.2
        let n := w.size
        (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
        (r.status = 3 ↔ ¬Valid w lo hi) ∧
        (r.status = 0 → Valid w lo hi ∧ Finite r.lo.toBits ∧ Finite r.hi.toBits ∧
          value r.lo.toBits ≤ value r.hi.toBits ∧
          value r.lo.toBits ≤ lowerEnd (vec n w) (vec n lo) (vec n hi) ∧
          upperEnd (vec n w) (vec n lo) (vec n hi) ≤ value r.hi.toBits ∧
          (∀ z ∈ Set.Icc (vec n lo) (vec n hi), Contains r (vec n w ⬝ᵥ z)) ∧
          |value r.lo.toBits - lowerEnd (vec n w) (vec n lo) (vec n hi)| ≤
            2 * (n / (2 ^ 53 - n)) * magnitude (vec n w) (vec n lo) (vec n hi) *
                (1 + 1 / 2 ^ 18) +
              magnitude (vec n w) (vec n lo) (vec n hi) / 2 ^ 50 + (n + 1) / 2 ^ 1071 ∧
          |value r.hi.toBits - upperEnd (vec n w) (vec n lo) (vec n hi)| ≤
            2 * (n / (2 ^ 53 - n)) * magnitude (vec n w) (vec n lo) (vec n hi) *
                (1 + 1 / 2 ^ 18) +
              magnitude (vec n w) (vec n lo) (vec n hi) / 2 ^ 50 + (n + 1) / 2 ^ 1071) ∧
        (r.status = 1 → Valid w lo hi ∧
          2 ^ 1021 * (1 - 1 / 2 ^ 20) < magnitude (vec n w) (vec n lo) (vec n hi)) ∧
        (Valid w lo hi →
          magnitude (vec n w) (vec n lo) (vec n hi) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) →
            r.status = 0) ∧
        (Valid w lo hi → 2 ^ 1021 < magnitude (vec n w) (vec n lo) (vec n hi) →
          r.status = 1) ∧
        (w.size = 0 → lo.size = 0 → hi.size = 0 →
          r.status = 0 ∧ value r.lo.toBits = 0 ∧ value r.hi.toBits = 0)) :=
  .of_trapFree (.ofA compiled.dotEnclosure.trapFree) nofun dotEnclosure_export
    (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by
      obtain ⟨w, lo, hi⟩ := x
      rwa [compiled.dotEnclosure.bound_eq] at h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, h3⟩⟩⟩ _ =>
      dotEnclosure_spec x.1 x.2.1 x.2.2 (by simpa using h1.values.size_lt_memory32)
        (by simpa using h2.values.size_lt_memory32) (by simpa using h3.values.size_lt_memory32)

#print axioms dotEnclosure_master
#print axioms dotEnclosure_sound
#print axioms dotEnclosure_ends
#print axioms dotEnclosure_accepts
#print axioms dotEnclosure_rejects
#print axioms dotEnclosure_near

end Library.Numerics.LinearAlgebra.Inflated
