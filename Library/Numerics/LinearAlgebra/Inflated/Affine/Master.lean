module

public import Library.Numerics.LinearAlgebra.Inflated.Affine.Compiled
public import Library.Numerics.LinearAlgebra.Inflated.Affine.Accept
public import Library.Numerics.LinearAlgebra.Interval.Affine.Master
public import Verified.Master

@[expose] public section

/-!
The master theorem of the interval affine map by error inflation: the export
`intervalAffineInflated` of `compiled.module`, called from a ready store on any arrays and
dimensions, returns without a trap, allocating at most 112 bytes on invalid input and
`40 m + 168` bytes otherwise, a vector of intervals whose status and ends
`intervalAffineInflated_master` relates to the specification of
`Library.Numerics.LinearAlgebra.Interval.Affine`, the specification of `intervalAffine_master`.
An array in memory has fewer than `2^29` elements, which gives the size conditions of the
distance, acceptance, and rejection theorems.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.Affine

open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec ValidAffine validAffine
  validAffine_iff mat affLower affUpper ends_of_box box_of_valid)
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

theorem intervalAffineInflated_export :
    ({ name := "intervalAffineInflated", funcIdx := 26 } : Wasm.Export) ∈
      compiled.module.exports := by
  decide +kernel

theorem intervalAffineInflated_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.intervalAffineInflated.bound x ≤ 40 * x.2.2.2.2.1.toNat + 168 := by
  obtain ⟨W, b, lo, hi, m, n⟩ := x
  rw [compiled.intervalAffineInflated.bound_eq, compiled.collect.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- The allocation of `intervalAffineInflated`: 112 bytes on invalid input, `40 m + 168`
otherwise. -/
theorem intervalAffineInflated_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64) :
    compiled.intervalAffineInflated.bound x ≤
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
    rw [compiled.intervalAffineInflated.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact intervalAffineInflated_bound_le x

/-- The statement of `intervalAffineInflated_master` for the native function, for arrays of fewer
than `2^29` elements. -/
theorem intervalAffineInflated_spec (W b lo hi : Array Float) (m' n' : UInt64)
    (hw : W.size < 2 ^ 29) (hb : b.size < 2 ^ 29) (hl : lo.size < 2 ^ 29) (hh : hi.size < 2 ^ 29) :
    let r := intervalAffineInflated W b lo hi m' n'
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
          2 * (n / (2 ^ 53 - n)) * magnitude (M i) l u * (1 + 1 / 2 ^ 17) +
            (magnitude (M i) l u + |c i|) / 2 ^ 49 + (n + 2) / 2 ^ 1071 ∧
        |vec m r.hi i - affUpper M c l u i| ≤
          2 * (n / (2 ^ 53 - n)) * magnitude (M i) l u * (1 + 1 / 2 ^ 17) +
            (magnitude (M i) l u + |c i|) / 2 ^ 49 + (n + 2) / 2 ^ 1071) ∧
    (r.status = 1 → ValidAffine W b lo hi m n ∧
      ∃ i : Fin m, 2 ^ 1021 * (1 - 1 / 2 ^ 20) < magnitude (M i) l u ∨
        2 ^ 1023 < magnitude (M i) l u + |c i|) ∧
    (ValidAffine W b lo hi m n →
      (∀ i : Fin m, magnitude (M i) l u ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) ∧
        magnitude (M i) l u + |c i| ≤ 2 ^ 1023) → r.status = 0) ∧
    (ValidAffine W b lo hi m n → (∃ i : Fin m, 2 ^ 1021 < magnitude (M i) l u) →
      r.status = 1) := by
  intro r m n M c l u
  have hw64 : W.size < 2 ^ 64 := hw.trans (by norm_num)
  have hb64 : b.size < 2 ^ 64 := hb.trans (by norm_num)
  have hl64 : lo.size < 2 ^ 64 := hl.trans (by norm_num)
  have hh64 : hi.size < 2 ^ 64 := hh.trans (by norm_num)
  obtain ⟨hs, h3, hne⟩ := intervalAffineInflated_status W b lo hi m' n'
  have h3' : r.status = 3 ↔ ¬ValidAffine W b lo hi m n := by
    rw [h3, ← validAffine_iff hw64 hb64 hl64 hh64]
    simp
  have hacc : ValidAffine W b lo hi m n →
      (∀ i : Fin m, magnitude (M i) l u ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) ∧
        magnitude (M i) l u + |c i| ≤ 2 ^ 1023) → r.status = 0 := fun hV hm => by
    have hn : n'.toNat ≤ 2 ^ 29 := by
      have e : lo.size = n'.toNat := hV.1.2.2.2.1
      omega
    exact intervalAffineInflated_accepts hn hV hm
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1 => ?_, hacc,
    fun hV hm => intervalAffineInflated_rejects hw64 hb64 hl64 hh64 hV hm⟩
  · obtain ⟨hV, s1, s2, hf, hbox⟩ := intervalAffineInflated_sound hw64 hb64 hl64 hh64 h0
    have hn : n'.toNat ≤ 2 ^ 29 := by
      have e : lo.size = n'.toNat := hV.1.2.2.2.1
      omega
    obtain ⟨o1, o2, o3⟩ := ends_of_box (box_of_valid hV.1) hbox
    exact ⟨hV, s1, s2, hf, o1, o2, o3, hbox,
      intervalAffineInflated_near hw64 hb64 hl64 hh64 hn h0⟩
  · have hV : ValidAffine W b lo hi m n := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1] at this
      exact absurd this (by decide)
    refine ⟨hV, ?_⟩
    by_contra hall
    simp only [not_exists, not_or, not_lt] at hall
    have := hacc hV hall
    rw [h1] at this
    exact absurd this (by decide)

open scoped Classical in
/-- **The interval affine map by error inflation.**  The export `intervalAffineInflated`, called on
arrays `W`, `b`, `lo`, and `hi` of binary64 words and words `m` and `n`, returns without a trap,
allocating at most 112 bytes on invalid input of arrays below `2^64` elements, which every array
in memory is, and `40 m + 168` bytes otherwise, a vector of intervals `r` with status 0, 1, or 3;
status 3 exactly when the input is not `ValidAffine`, and empty arrays unless the status is 0.
Write `M` for the matrix that `W` stores by rows, `c` for the bias, `l` and `u` for the ends of
the input box, `γ_n = n / (2^53 - n)`, and `Sᵢ = Σⱼ |Mᵢⱼ| max(|lⱼ|, |uⱼ|)`.  An accepted `r` comes
from valid input and holds `m` finite ordered ends in each array, beyond the exact ends
`W⁺ l + W⁻ u + c` and `W⁺ u + W⁻ l + c` of each coordinate; the box of its ends contains `M z + c`
for every `z` of the input box; and each end lies within
`2 γ_n Sᵢ (1 + 2^-17) + (Sᵢ + |cᵢ|) 2^-49 + (n + 2) 2^-1071` of the exact end.  Valid input whose
rows all have `Sᵢ ≤ 2^1021 (1 - 2^-20)` and `Sᵢ + |cᵢ| ≤ 2^1023` is accepted, so status 1 comes
from valid input with a row of `Sᵢ > 2^1021 (1 - 2^-20)` or `Sᵢ + |cᵢ| > 2^1023`; and valid input
with a row of `Sᵢ > 2^1021` has status 1. -/
theorem intervalAffineInflated_master :
    Verified.Master compiled.module compiled.tables "intervalAffineInflated"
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
              2 * (n / (2 ^ 53 - n)) * magnitude (M i) l u * (1 + 1 / 2 ^ 17) +
                (magnitude (M i) l u + |c i|) / 2 ^ 49 + (n + 2) / 2 ^ 1071 ∧
            |vec m r.hi i - affUpper M c l u i| ≤
              2 * (n / (2 ^ 53 - n)) * magnitude (M i) l u * (1 + 1 / 2 ^ 17) +
                (magnitude (M i) l u + |c i|) / 2 ^ 49 + (n + 2) / 2 ^ 1071) ∧
        (r.status = 1 → ValidAffine W b lo hi m n ∧
          ∃ i : Fin m, 2 ^ 1021 * (1 - 1 / 2 ^ 20) < magnitude (M i) l u ∨
            2 ^ 1023 < magnitude (M i) l u + |c i|) ∧
        (ValidAffine W b lo hi m n →
          (∀ i : Fin m, magnitude (M i) l u ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20) ∧
            magnitude (M i) l u + |c i| ≤ 2 ^ 1023) →
            r.status = 0) ∧
        (ValidAffine W b lo hi m n → (∃ i : Fin m, 2 ^ 1021 < magnitude (M i) l u) →
          r.status = 1)) :=
  .of_trapFree (.ofA compiled.intervalAffineInflated.trapFree) nofun intervalAffineInflated_export
    (fun x _ _ _ h => h.mono (intervalAffineInflated_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (intervalAffineInflated_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
        ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      intervalAffineInflated_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)

#print axioms intervalAffineInflated_master
#print axioms intervalAffineInflated_sound
#print axioms intervalAffineInflated_near
#print axioms intervalAffineInflated_accepts
#print axioms intervalAffineInflated_rejects

end Library.Numerics.LinearAlgebra.Inflated.Affine
