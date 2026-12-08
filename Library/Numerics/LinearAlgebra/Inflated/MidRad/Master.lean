module

public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Compiled
public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Accept
public import Verified.Master

@[expose] public section

/-!
The master theorem of the midpoint-radius product of interval matrices: the export `midRadMul`
of `compiled.module`, called from a ready store on any arrays and dimensions, returns without a
trap, allocating at most 224 bytes on invalid input and `16 (m k + k p) + 72 m p + 504` bytes
otherwise, a matrix of intervals with the midpoints and radii of its entries, whose status and
entries `midRadMul_master` relates to the specification of `Spec.lean`.  An array in memory has
fewer than `2^29` elements, which gives `k < 2^29` whenever the result has an entry.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (mat)
open Library.Numerics.LinearAlgebra.Inflated.MatMul (mul_toNat idx_lt)
open CodeLib.IEEE64 (value Finite)
open scoped Matrix

set_option exponentiation.threshold 4096

theorem midRadMul_export :
    ({ name := "midRadMul", funcIdx := 28 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem midRadMul_bound_le
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.midRadMul.bound x ≤
      16 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.1.toNat + x.2.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) +
        72 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) + 504 := by
  obtain ⟨Alo, Ahi, Blo, Bhi, m, k, p⟩ := x
  have h1 : (m * k).toNat ≤ m.toNat * k.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  have h2 : (k * p).toNat ≤ k.toNat * p.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  have h3 : (m * p).toNat ≤ m.toNat * p.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_le _ _
  rw [compiled.midRadMul.bound_eq, compiled.collectMR.bound_eq, compiled.midArr.bound_eq,
    compiled.radArr.bound_eq, compiled.midArr.bound_eq, compiled.radArr.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq, UInt64.toNat_zero] <;> omega

open scoped Classical in
/-- The allocation of `midRadMul`: 224 bytes on invalid input, `16 (m k + k p) + 72 m p + 504`
otherwise. -/
theorem midRadMul_alloc
    (x : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64) :
    compiled.midRadMul.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.1.toNat
            x.2.2.2.2.2.2.toNat then 224
      else 16 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.1.toNat +
          x.2.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) +
        72 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) + 504 := by
  split_ifs with h
  · obtain ⟨Alo, Ahi, Blo, Bhi, m, k, p⟩ := x
    obtain ⟨h1, h2, h3, h4, hn⟩ := h
    have hv : validMR Alo Ahi Blo Bhi m k p = false := by
      cases e : validMR Alo Ahi Blo Bhi m k p
      · rfl
      · exact absurd ((validMR_iff h1 h2 h3 h4).mp e) hn
    rw [compiled.midRadMul.bound_eq, hv]
    simp [Verified.blockCost_eq]
  · exact midRadMul_bound_le x

/-- Valid input without entries is accepted. -/
theorem midRadMul_empty {Alo Ahi Blo Bhi : Array Float} {m k p : UInt64}
    (h1 : Alo.size < 2 ^ 64) (h2 : Ahi.size < 2 ^ 64) (h3 : Blo.size < 2 ^ 64)
    (h4 : Bhi.size < 2 ^ 64) (hV : ValidMR Alo Ahi Blo Bhi m.toNat k.toNat p.toNat)
    (h0 : m.toNat * p.toNat = 0) : (midRadMul Alo Ahi Blo Bhi m k p).status = 0 := by
  rw [midRadMul_eq, ite_eq_left ((validMR_iff h1 h2 h3 h4).mpr hV)]
  refine (collectMR_spec _ (m * p)).1.mpr fun e he => ?_
  rw [mul_toNat hV.1 hV.2.2.1, h0] at he
  omega

/-- The statement of `midRadMul_master` for the native function, for arrays of fewer than `2^29`
elements. -/
theorem midRadMul_spec (Alo Ahi Blo Bhi : Array Float) (m' k' p' : UInt64)
    (h1 : Alo.size < 2 ^ 29) (h2 : Ahi.size < 2 ^ 29) (h3 : Blo.size < 2 ^ 29)
    (h4 : Bhi.size < 2 ^ 29) :
    let r := midRadMul Alo Ahi Blo Bhi m' k' p'
    let m := m'.toNat
    let k := k'.toNat
    let p := p'.toNat
    let LA := mat m k Alo
    let UA := mat m k Ahi
    let LB := mat k p Blo
    let UB := mat k p Bhi
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidMR Alo Ahi Blo Bhi m k p) ∧
    (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[] ∧ r.mid = #[] ∧ r.rad = #[]) ∧
    (r.status = 0 → ValidMR Alo Ahi Blo Bhi m k p ∧ r.lo.size = m * p ∧ r.hi.size = m * p ∧
      r.mid.size = m * p ∧ r.rad.size = m * p ∧
      (∀ e < m * p, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits ∧
        Finite r.mid[e]!.toBits ∧ Finite r.rad[e]!.toBits) ∧
      (∀ (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ),
        (∀ i t, LA i t ≤ X i t ∧ X i t ≤ UA i t) → (∀ t j, LB t j ≤ Y t j ∧ Y t j ≤ UB t j) →
        ∀ i j, mat m p r.lo i j ≤ (X * Y) i j ∧ (X * Y) i j ≤ mat m p r.hi i j) ∧
      ∀ (i : Fin m) (j : Fin p),
        mat m p r.lo i j ≤ mat m p r.hi i j ∧
        mat m p r.lo i j ≤ hullLower LA UA LB UB i j ∧
        hullUpper LA UA LB UB i j ≤ mat m p r.hi i j ∧
        mat m p r.lo i j ≤ mat m p r.mid i j - mat m p r.rad i j ∧
        mat m p r.mid i j + mat m p r.rad i j ≤ mat m p r.hi i j ∧
        |mat m p r.mid i j - (midM LA UA * midM LB UB) i j| + mrRad LA UA LB UB i j ≤
          mat m p r.rad i j ∧
        mat m p r.rad i j ≤ mrRad LA UA LB UB i j +
          (3 * k + 96) / 2 ^ 52 * (padM LA UA * padM LB UB) i j + (k + 1) / 2 ^ 1068 ∧
        (0 < k → r.mid[i.val * p + j.val]! = midFold Alo Ahi Blo Bhi k p i j ∧
          r.lo[i.val * p + j.val]! =
            (outSub false r.mid[i.val * p + j.val]! r.rad[i.val * p + j.val]!).value ∧
          r.hi[i.val * p + j.val]! =
            (outAdd true r.mid[i.val * p + j.val]! r.rad[i.val * p + j.val]!).value)) ∧
    (r.status = 1 → ValidMR Alo Ahi Blo Bhi m k p ∧
      ((∃ e < m * k, 2 ^ 1022 < max |value Alo[e]!.toBits| |value Ahi[e]!.toBits|) ∨
        (∃ e < k * p, 2 ^ 1022 < max |value Blo[e]!.toBits| |value Bhi[e]!.toBits|) ∨
        ∃ (i : Fin m) (j : Fin p), 2 ^ 1021 * (1 - 1 / 2 ^ 19) < (magM LA UA * magM LB UB) i j)) ∧
    (ValidMR Alo Ahi Blo Bhi m k p →
      (∀ e < m * k, max |value Alo[e]!.toBits| |value Ahi[e]!.toBits| ≤ 2 ^ 1022) →
      (∀ e < k * p, max |value Blo[e]!.toBits| |value Bhi[e]!.toBits| ≤ 2 ^ 1022) →
      (∀ (i : Fin m) (j : Fin p), (magM LA UA * magM LB UB) i j ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 19)) →
        r.status = 0) ∧
    (ValidMR Alo Ahi Blo Bhi m k p →
      (∃ (i : Fin m) (j : Fin p), 2 ^ 1021 < ∑ t ∈ Finset.range k,
        |value (Alo[i.val * k + t]! * 0.5 + Ahi[i.val * k + t]! * 0.5).toBits| *
          |value (Blo[t * p + j.val]! * 0.5 + Bhi[t * p + j.val]! * 0.5).toBits|) →
        r.status = 1) ∧
    (ValidMR Alo Ahi Blo Bhi m k p → k = 0 → r.status = 0 ∧ ∀ e < m * p,
      value r.lo[e]!.toBits = 0 ∧ value r.hi[e]!.toBits = 0 ∧ value r.mid[e]!.toBits = 0 ∧
        value r.rad[e]!.toBits = 0) ∧
    (ValidMR Alo Ahi Blo Bhi m k p → m * p = 0 → r.status = 0) := by
  intro r m k p LA UA LB UB
  have g1 : Alo.size < 2 ^ 64 := h1.trans (by norm_num)
  have g2 : Ahi.size < 2 ^ 64 := h2.trans (by norm_num)
  have g3 : Blo.size < 2 ^ 64 := h3.trans (by norm_num)
  have g4 : Bhi.size < 2 ^ 64 := h4.trans (by norm_num)
  obtain ⟨hs, h3s, hne⟩ := midRadMul_status Alo Ahi Blo Bhi m' k' p'
  have h3' : r.status = 3 ↔ ¬ValidMR Alo Ahi Blo Bhi m k p := by
    rw [h3s, ← validMR_iff g1 g2 g3 g4]
    simp
  have hkm : ValidMR Alo Ahi Blo Bhi m k p → 0 < m → k ≤ 2 ^ 29 := fun hV hm => by
    have e : Alo.size = m * k := hV.2.2.2.1
    have : k ≤ m * k := Nat.le_mul_of_pos_left k hm
    omega
  have hacc : ValidMR Alo Ahi Blo Bhi m k p →
      (∀ e < m * k, max |value Alo[e]!.toBits| |value Ahi[e]!.toBits| ≤ 2 ^ 1022) →
      (∀ e < k * p, max |value Blo[e]!.toBits| |value Bhi[e]!.toBits| ≤ 2 ^ 1022) →
      (∀ (i : Fin m) (j : Fin p), (magM LA UA * magM LB UB) i j ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 19)) →
        r.status = 0 := fun hV hA hB hS => by
    rcases Nat.eq_zero_or_pos (m * p) with h0 | hpos
    · exact midRadMul_empty g1 g2 g3 g4 hV h0
    · exact midRadMul_accepts g1 g2 g3 g4 (hkm hV (Nat.pos_of_mul_pos_right hpos)) hV hA hB hS
  refine ⟨hs, h3', hne, fun h0 => ?_, fun h1' => ?_, hacc,
    fun hV hm => midRadMul_rejects g1 g2 g3 g4 hV hm, fun hV hk0 => midRadMul_zero g1 g2 g3 g4 hV hk0,
    fun hV h0 => midRadMul_empty g1 g2 g3 g4 hV h0⟩
  · obtain ⟨hV, s1, s2, s3, s4, hf, hbox⟩ := midRadMul_sound g1 g2 g3 g4 h0
    refine ⟨hV, s1, s2, s3, s4, hf, hbox, fun i j => ?_⟩
    have hk := hkm hV (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have hA : ∀ i t, LA i t ≤ UA i t := fun i t =>
      (hV.2.2.2.2.2.2.2.1 (i.val * k + t.val) (idx_lt i.isLt t.isLt)).2.2
    have hB : ∀ t j, LB t j ≤ UB t j := fun t j =>
      (hV.2.2.2.2.2.2.2.2 (t.val * p + j.val) (idx_lt t.isLt j.isLt)).2.2
    obtain ⟨X, Y, hX, hY, eL⟩ := hull_lower_attained hA hB i j
    obtain ⟨X', Y', hX', hY', eU⟩ := hull_upper_attained hA hB i j
    have bL := (hbox X Y hX hY i j).1
    have bU := (hbox X' Y' hX' hY' i j).2
    rw [eL] at bL
    rw [eU] at bU
    obtain ⟨c1, c2, c3, c4, c5⟩ := midRadMul_entries g1 g2 g3 g4 hk h0 i j
    have hR0 : 0 ≤ mat m p r.rad i j :=
      le_trans (add_nonneg (abs_nonneg _) (mrRad_nonneg hA hB i j)) c3
    exact ⟨by linarith, bL, bU, c1, c2, c3, c4, c5⟩
  · have hV : ValidMR Alo Ahi Blo Bhi m k p := by
      by_contra hn
      have := h3'.mpr hn
      rw [h1'] at this
      exact absurd this (by decide)
    refine ⟨hV, ?_⟩
    by_contra hall
    simp only [not_or, not_exists, not_lt, not_and] at hall
    obtain ⟨hA, hB, hS⟩ := hall
    have := hacc hV hA hB hS
    rw [h1'] at this
    exact absurd this (by decide)

open scoped Classical in
/-- **The midpoint-radius product of interval matrices.**  The export `midRadMul`, called on
arrays `Alo`, `Ahi`, `Blo`, and `Bhi` of binary64 words and words `m`, `k`, and `p`, returns without
a trap, allocating at most 224 bytes on invalid input of arrays below `2^64` elements, which every
array in memory is, and `16 (m k + k p) + 72 m p + 504` bytes otherwise, a record `r` of a status
0, 1, or 3 and four arrays; status 3 exactly when the input is not `ValidMR`, and empty arrays
unless the status is 0.  Write `LA`, `UA`, `LB`, and `UB` for the matrices that the four arrays store
by rows, `μ = (L + U) / 2` and `ρ = (U - L) / 2` for the midpoints and radii of the inputs,
`Γ = |μA| ρB + ρA (|μB| + ρB)` for the complete uncertainty expression (`mrRad`), `|A| = max(|LA|,
|UA|)` entrywise (`magM`), and `Ŝ = (|A| + 2^-1022)(|B| + 2^-1022)` (`padM`).  An accepted `r` comes
from valid input and holds four arrays of `m p` finite words, read by rows as the matrices of the
lower ends, the upper ends, the midpoints `c`, and the radii `R`.  Every entry of `X Y` lies between
the ends for every `X` with `LA ≤ X ≤ UA` and every `Y` with `LB ≤ Y ≤ UB`, and the ends are ordered
and lie beyond the hull of these entries; each entry's ends lie beyond `c - R` and `c + R`; `⟨c, R⟩` contains the
exact midpoint-radius product, `|c - (μA μB)ᵢⱼ| + Γᵢⱼ ≤ R`; `R ≤ Γᵢⱼ + (3 k + 96) 2^-52 Ŝᵢⱼ +
(k + 1) 2^-1068`; and for `k ≥ 1` the midpoint is `midFold`, the left-to-right sum rounded to nearest
of the products of the midpoint words `l * 0.5 + u * 0.5`, and the ends are the library's
`outSub false` and `outAdd true` of the midpoint and the radius.  Valid input whose input ends are
all at most `2^1022` in magnitude and whose entries all have `(|A| |B|)ᵢⱼ ≤ 2^1021 (1 - 2^-19)` is
accepted, so status 1 comes from valid input with an end above `2^1022` or an entry above
`2^1021 (1 - 2^-19)`; valid input with an entry whose midpoint words have
`Σₜ |mid Aᵢₜ| |mid Bₜⱼ| > 2^1021` has status 1; valid input with `k = 0` gives status 0 and the
value 0 in every word of the four arrays; and valid input without entries, `m p = 0`, has
status 0. -/
theorem midRadMul_master :
    Verified.Master compiled.module compiled.tables "midRadMul"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          x.2.2.2.1.size < 2 ^ 64 ∧
          ¬ValidMR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1.toNat x.2.2.2.2.2.1.toNat
            x.2.2.2.2.2.2.toNat then 224
        else 16 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.1.toNat +
            x.2.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) +
          72 * (x.2.2.2.2.1.toNat * x.2.2.2.2.2.2.toNat) + 504)
      (fun _ : Array Float × Array Float × Array Float × Array Float × UInt64 × UInt64 × UInt64 =>
        True)
      (fun x (r : MRMat) =>
        let Alo := x.1
        let Ahi := x.2.1
        let Blo := x.2.2.1
        let Bhi := x.2.2.2.1
        let m := x.2.2.2.2.1.toNat
        let k := x.2.2.2.2.2.1.toNat
        let p := x.2.2.2.2.2.2.toNat
        let LA := mat m k Alo
        let UA := mat m k Ahi
        let LB := mat k p Blo
        let UB := mat k p Bhi
        (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
        (r.status = 3 ↔ ¬ValidMR Alo Ahi Blo Bhi m k p) ∧
        (r.status ≠ 0 → r.lo = #[] ∧ r.hi = #[] ∧ r.mid = #[] ∧ r.rad = #[]) ∧
        (r.status = 0 → ValidMR Alo Ahi Blo Bhi m k p ∧ r.lo.size = m * p ∧ r.hi.size = m * p ∧
          r.mid.size = m * p ∧ r.rad.size = m * p ∧
          (∀ e < m * p, Finite r.lo[e]!.toBits ∧ Finite r.hi[e]!.toBits ∧
            Finite r.mid[e]!.toBits ∧ Finite r.rad[e]!.toBits) ∧
          (∀ (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ),
            (∀ i t, LA i t ≤ X i t ∧ X i t ≤ UA i t) → (∀ t j, LB t j ≤ Y t j ∧ Y t j ≤ UB t j) →
            ∀ i j, mat m p r.lo i j ≤ (X * Y) i j ∧ (X * Y) i j ≤ mat m p r.hi i j) ∧
          ∀ (i : Fin m) (j : Fin p),
            mat m p r.lo i j ≤ mat m p r.hi i j ∧
            mat m p r.lo i j ≤ hullLower LA UA LB UB i j ∧
            hullUpper LA UA LB UB i j ≤ mat m p r.hi i j ∧
            mat m p r.lo i j ≤ mat m p r.mid i j - mat m p r.rad i j ∧
            mat m p r.mid i j + mat m p r.rad i j ≤ mat m p r.hi i j ∧
            |mat m p r.mid i j - (midM LA UA * midM LB UB) i j| + mrRad LA UA LB UB i j ≤
              mat m p r.rad i j ∧
            mat m p r.rad i j ≤ mrRad LA UA LB UB i j +
              (3 * k + 96) / 2 ^ 52 * (padM LA UA * padM LB UB) i j + (k + 1) / 2 ^ 1068 ∧
            (0 < k → r.mid[i.val * p + j.val]! = midFold Alo Ahi Blo Bhi k p i j ∧
              r.lo[i.val * p + j.val]! =
                (outSub false r.mid[i.val * p + j.val]! r.rad[i.val * p + j.val]!).value ∧
              r.hi[i.val * p + j.val]! =
                (outAdd true r.mid[i.val * p + j.val]! r.rad[i.val * p + j.val]!).value)) ∧
        (r.status = 1 → ValidMR Alo Ahi Blo Bhi m k p ∧
          ((∃ e < m * k, 2 ^ 1022 < max |value Alo[e]!.toBits| |value Ahi[e]!.toBits|) ∨
            (∃ e < k * p, 2 ^ 1022 < max |value Blo[e]!.toBits| |value Bhi[e]!.toBits|) ∨
            ∃ (i : Fin m) (j : Fin p),
              2 ^ 1021 * (1 - 1 / 2 ^ 19) < (magM LA UA * magM LB UB) i j)) ∧
        (ValidMR Alo Ahi Blo Bhi m k p →
          (∀ e < m * k, max |value Alo[e]!.toBits| |value Ahi[e]!.toBits| ≤ 2 ^ 1022) →
          (∀ e < k * p, max |value Blo[e]!.toBits| |value Bhi[e]!.toBits| ≤ 2 ^ 1022) →
          (∀ (i : Fin m) (j : Fin p),
            (magM LA UA * magM LB UB) i j ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 19)) →
            r.status = 0) ∧
        (ValidMR Alo Ahi Blo Bhi m k p →
          (∃ (i : Fin m) (j : Fin p), 2 ^ 1021 < ∑ t ∈ Finset.range k,
            |value (Alo[i.val * k + t]! * 0.5 + Ahi[i.val * k + t]! * 0.5).toBits| *
              |value (Blo[t * p + j.val]! * 0.5 + Bhi[t * p + j.val]! * 0.5).toBits|) →
            r.status = 1) ∧
        (ValidMR Alo Ahi Blo Bhi m k p → k = 0 → r.status = 0 ∧ ∀ e < m * p,
          value r.lo[e]!.toBits = 0 ∧ value r.hi[e]!.toBits = 0 ∧ value r.mid[e]!.toBits = 0 ∧
            value r.rad[e]!.toBits = 0) ∧
        (ValidMR Alo Ahi Blo Bhi m k p → m * p = 0 → r.status = 0)) :=
  .of_trapFree (.ofA compiled.midRadMul.trapFree) nofun midRadMul_export
    (fun x _ _ _ h => h.mono (midRadMul_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (midRadMul_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩,
      ⟨_, _, _, ⟨_, _, h4⟩, _⟩⟩⟩⟩ _ =>
      midRadMul_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
        (by simpa using h1.values.size_lt_memory32) (by simpa using h2.values.size_lt_memory32)
        (by simpa using h3.values.size_lt_memory32) (by simpa using h4.values.size_lt_memory32)

#print axioms midRadMul_master
#print axioms midRadMul_sound
#print axioms midRadMul_entries
#print axioms midRadMul_accepts
#print axioms midRadMul_rejects
#print axioms mrRad_le_hull
#print axioms mr_hull
#print axioms hull_lower_attained

end Library.Numerics.LinearAlgebra.Inflated.MidRad
