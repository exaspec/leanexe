module

public import Library.Numerics.Integration.Fourier.Compiled
public import Library.Numerics.Integration.Fourier.Width
public import Verified.Master

@[expose] public section

/-!
The master theorems of the Fourier coefficients: the exports `fourierCoeff` and `fourierCoeffs` of
`compiled.module`, called from a ready store on any arrays, any `L`, and any mode or mode count,
return without a trap the intervals that `CoeffSpec` and `CoeffsSpec` relate to the coefficient
`coeff` of `Spec.lean`, whose widths `coeffWidth` of `Width.lean` bounds for valid input with
`|k| ≤ 2^53` or `K ≤ 2^53`, `2^-400 ≤ L ≤ 2^400`, and cells' intervals at most `2^400` in
magnitude, and raise the allocator's top by at most the bytes of the arrays that they build.  An
array in memory has fewer than `2^29` elements, which gives the size conditions of the soundness,
acceptance, and width theorems.
-/

namespace Library.Numerics.Integration.Fourier

open Library.Numerics.Interval Library.Numerics.Integration
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

theorem fourierCoeff_export :
    ({ name := "fourierCoeff", funcIdx := 64 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem fourierCoeffs_export :
    ({ name := "fourierCoeffs", funcIdx := 65 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-! ### Allocation -/

theorem toNat_toUInt64_le (n : ℕ) : n.toUInt64.toNat ≤ n := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_le _ _

theorem panels_bound_le (x : Array Float × Array Float × Array Float × Float × Float) :
    compiled.integratePanels.bound x ≤ 16 * x.2.1.size + 112 := by
  obtain ⟨xs, flo, fhi, a, b⟩ := x
  have := toNat_toUInt64_le flo.size
  rw [compiled.integratePanels.bound_eq]
  split_ifs <;> simp only [Verified.blockCost_eq] <;> omega

theorem mean_bound_le (xs : Array Float) (cells : Array Interval) (n : UInt64) (L : Float) :
    compiled.mean.bound (xs, cells, n, L) ≤ 32 * n.toNat + 224 := by
  rw [compiled.mean.bound_eq]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (panels_bound_le _) _) _) ?_
  simp only [LeanExe.Dialect.build_size, Verified.blockCost_eq]
  omega

theorem modeCoeff_bound_le (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float)
    (k : Int64) :
    compiled.modeCoeff.bound (inv, half, xs, zlo, zhi, L, k) ≤ 112 * zlo.size + 560 := by
  rw [compiled.modeCoeff.bound_eq]
  have hn := toNat_toUInt64_le zlo.size
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add (mean_bound_le _ _ _ _) (mean_bound_le _ _ _ _)) _) _) ?_
  simp only [Verified.blockCost_eq]
  omega

open scoped Classical in
/-- The allocation of `fourierCoeff`: nothing on invalid input or `|k| > 2^53`, and `112 N + 560`
bytes otherwise. -/
theorem fourierCoeff_alloc (x : Array Float × Array Float × Array Float × Float × Int64) :
    compiled.fourierCoeff.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬(ValidInput x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧ x.2.2.2.2.toInt.natAbs ≤ 2 ^ 53) then 0
      else 112 * x.2.1.size + 560 := by
  obtain ⟨xs, zlo, zhi, L, k⟩ := x
  rw [compiled.fourierCoeff.bound_eq, compiled.fourierCoeffWith.bound_eq]
  split_ifs with hv h
  · obtain ⟨h1, h2, h3, hn⟩ := h
    rw [Bool.and_eq_true, validInput_iff h1 h2 h3, modeOk_iff] at hv
    exact absurd hv hn
  · exact modeCoeff_bound_le _ _ xs zlo zhi L k
  · exact le_refl 0
  · exact Nat.zero_le _

theorem modes_arith (m N S : ℕ) (hS : S ≤ m * (112 * N + 560)) :
    8 * (m * 6) + 56 + S + (8 * m + 56 + (8 * m + 56 + (8 * m + 56 + (8 * m + 56)))) ≤
      m * (112 * N + 640) + 280 := by
  nlinarith

theorem fourierCoeffs_bound_le (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float)
    (K : UInt64) :
    compiled.fourierCoeffsWith.bound (inv, half, xs, zlo, zhi, L, K) ≤
      (2 * K.toNat + 1) * (112 * zlo.size + 640) + 280 := by
  rw [compiled.fourierCoeffsWith.bound_eq]
  split_ifs with hv hm
  · rw [Bool.and_eq_true, decide_eq_true_iff, count_le_iff] at hv
    have hs := Verified.sumBelow_le (n := (2 * K + 1).toNat)
      (f := fun k => compiled.modeCoeff.bound (inv, half, xs, zlo, zhi, L,
        (UInt64.ofNat k).toInt64 - K.toInt64))
      (g := fun _ => 112 * zlo.size + 560) fun k _ => modeCoeff_bound_le _ _ _ _ _ _ _
    rw [Verified.sumBelow_const, count_toNat hv.2] at hs
    simp only [Verified.blockCost_eq, count_toNat hv.2]
    exact modes_arith _ _ _ hs
  · rw [Bool.and_eq_true, decide_eq_true_iff, count_le_iff] at hv
    have hs := Verified.sumBelow_le (n := (2 * K + 1).toNat)
      (f := fun k => compiled.modeCoeff.bound (inv, half, xs, zlo, zhi, L,
        (UInt64.ofNat k).toInt64 - K.toInt64))
      (g := fun _ => 112 * zlo.size + 560) fun k _ => modeCoeff_bound_le _ _ _ _ _ _ _
    rw [Verified.sumBelow_const, count_toNat hv.2] at hs
    simp only [Verified.blockCost_eq, count_toNat hv.2, UInt64.toNat_zero]
    have := modes_arith _ _ _ hs
    omega
  · simp only [Verified.blockCost_eq, UInt64.toNat_zero]
    omega

open scoped Classical in
/-- The allocation of `fourierCoeffs`: 224 bytes for the empty arrays on invalid input or
`K > 2^53`, and `(2K + 1) (112 N + 640) + 280` bytes otherwise. -/
theorem fourierCoeffs_alloc (x : Array Float × Array Float × Array Float × Float × UInt64) :
    compiled.fourierCoeffs.bound x ≤
      if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬(ValidInput x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧ x.2.2.2.2.toNat ≤ 2 ^ 53) then 224
      else (2 * x.2.2.2.2.toNat + 1) * (112 * x.2.1.size + 640) + 280 := by
  obtain ⟨xs, zlo, zhi, L, K⟩ := x
  rw [compiled.fourierCoeffs.bound_eq]
  split_ifs with h
  · obtain ⟨h1, h2, h3, hn⟩ := h
    rw [compiled.fourierCoeffsWith.bound_eq]
    have hv : (validInput xs zlo zhi L && decide (K ≤ 9007199254740992)) = false := by
      cases e : (validInput xs zlo zhi L && decide (K ≤ 9007199254740992))
      · rfl
      · rw [Bool.and_eq_true, validInput_iff h1 h2 h3, decide_eq_true_iff, count_le_iff] at e
        exact absurd e hn
    rw [hv]
    simp only [Bool.false_eq_true, ite_false, Verified.blockCost_eq, UInt64.toNat_zero]
    omega
  · exact fourierCoeffs_bound_le _ _ xs zlo zhi L K

/-! ### One mode -/

/-- The statement of `fourierCoeff_master` about the two intervals `r` of the coefficient of mode
`k`. -/
def CoeffSpec (xs zlo zhi : Array Float) (L : Float) (k : Int64) (r : Interval × Interval) : Prop :=
  r.2.status = r.1.status ∧ (r.1.status = 0 ∨ r.1.status = 1 ∨ r.1.status = 3) ∧
    (r.1.status = 3 ↔ ¬(ValidInput xs zlo zhi L ∧ k.toInt.natAbs ≤ 2 ^ 53)) ∧
    (r.1.status = 0 → ValidInput xs zlo zhi L ∧ k.toInt.natAbs ≤ 2 ^ 53 ∧
      ((∃ x, Contains r.1 x) ∧ ∃ y, Contains r.2 y) ∧
      ∀ z : ℝ → ℝ, IntervalIntegrable z volume 0 (value L.toBits) → CellBounds z xs zlo zhi →
        Contains r.1 (coeff z (value L.toBits) k.toInt).re ∧
          Contains r.2 (coeff z (value L.toBits) k.toInt).im) ∧
    (ValidInput xs zlo zhi L → k.toInt.natAbs ≤ 2 ^ 53 → 1 / 2 ^ 400 ≤ value L.toBits →
      value L.toBits ≤ 2 ^ 400 →
      (∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) →
      r.1.status = 0) ∧
    (ValidInput xs zlo zhi L → k.toInt.natAbs ≤ 2 ^ 53 → 1 / 2 ^ 400 ≤ value L.toBits →
      value L.toBits ≤ 2 ^ 400 →
      (∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) →
      value r.1.hi.toBits - value r.1.lo.toBits ≤
          coeffWidth Real.cos xs zlo zhi (value L.toBits) |(k.toInt : ℝ)| ∧
        value r.2.hi.toBits - value r.2.lo.toBits ≤
          coeffWidth Real.sin xs zlo zhi (value L.toBits) |(k.toInt : ℝ)|)

theorem fourierCoeff_spec (xs zlo zhi : Array Float) (L : Float) (k : Int64)
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 29) (h3 : zhi.size < 2 ^ 64) :
    CoeffSpec xs zlo zhi L k (fourierCoeff xs zlo zhi L k) := by
  have h2' : zlo.size < 2 ^ 64 := h2.trans (by norm_num)
  obtain ⟨e, hs, h3'⟩ := fourierCoeff_status (L := L) (k := k) h1 h2' h3
  exact ⟨e, hs, h3', fourierCoeff_sound h1 h2' h3,
    fun hI hk hl hh hz => fourierCoeff_accepts h1 h2 h3 hI hk hl hh hz,
    fun hI hk hl hh hz => fourierCoeff_width h1 h2 h3 hI hk hl hh hz⟩

open scoped Classical in
/-- **The export `fourierCoeff`.**  Called from a ready store on any arrays `xs`, `zlo`, `zhi`, a
word `L`, and a mode `k`, it returns without a trap a pair of intervals that satisfies `CoeffSpec`:
both of the same status, 0, 1, or 3; status 3 exactly when `L ≤ 0`, the mesh is not a valid mesh of
`[0, L]` with an interval for each cell, or `|k| > 2^53`; for status 0, finite ordered ends and the
inclusion of the real part of `ẑₖ = (1/L) ∫₀ᴸ z(s) exp(-2πiks/L) ds` in the first interval and of
its imaginary part in the second, for every `z` that is integrable on `[0, L]` and lies in
`[zlo[i], zhi[i]]` on each cell of positive length; acceptance of valid input with `|k| ≤ 2^53`,
`2^-400 ≤ L ≤ 2^400`, and cells' intervals at most `2^400` in magnitude; and for such input the
first interval at most `coeffWidth Real.cos xs zlo zhi L |k|` wide and the second at most
`coeffWidth Real.sin xs zlo zhi L |k|`.  The call raises the allocator's top by at most
`112 N + 560` bytes for `N` cells, and by nothing on invalid input. -/
theorem fourierCoeff_master :
    Verified.Master compiled.module compiled.tables "fourierCoeff"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬(ValidInput x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧ x.2.2.2.2.toInt.natAbs ≤ 2 ^ 53) then 0
        else 112 * x.2.1.size + 560)
      (fun _ : Array Float × Array Float × Array Float × Float × Int64 => True)
      (fun x (r : Interval × Interval) => CoeffSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 r) :=
  .of_trapFree compiled.fourierCoeff.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    fourierCoeff_export
    (fun x _ _ _ h => h.mono (fourierCoeff_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (fourierCoeff_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩, _⟩⟩⟩ _ =>
      fourierCoeff_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (lt_of_lt_of_le (by simpa using h1.values.size_lt_memory32) (by norm_num))
        (by simpa using h2.values.size_lt_memory32)
        (lt_of_lt_of_le (by simpa using h3.values.size_lt_memory32) (by norm_num))

/-! ### The modes `-K, ..., K` -/

/-- The statement of `fourierCoeffs_master` about the coefficients `r` of the modes `-K, ..., K`. -/
def CoeffsSpec (xs zlo zhi : Array Float) (L : Float) (K : UInt64) (r : Coefficients) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬(ValidInput xs zlo zhi L ∧ K.toNat ≤ 2 ^ 53)) ∧
    (r.status ≠ 0 → r.relo = #[] ∧ r.rehi = #[] ∧ r.imlo = #[] ∧ r.imhi = #[]) ∧
    (r.status = 0 → ValidInput xs zlo zhi L ∧ K.toNat ≤ 2 ^ 53 ∧
      r.relo.size = 2 * K.toNat + 1 ∧ r.rehi.size = 2 * K.toNat + 1 ∧
      r.imlo.size = 2 * K.toNat + 1 ∧ r.imhi.size = 2 * K.toNat + 1 ∧
      (∀ j < 2 * K.toNat + 1, (∃ x, Contains ⟨0, r.relo[j]!, r.rehi[j]!⟩ x) ∧
        ∃ y, Contains ⟨0, r.imlo[j]!, r.imhi[j]!⟩ y) ∧
      ∀ z : ℝ → ℝ, IntervalIntegrable z volume 0 (value L.toBits) → CellBounds z xs zlo zhi →
        ∀ j < 2 * K.toNat + 1,
          Contains ⟨0, r.relo[j]!, r.rehi[j]!⟩ (coeff z (value L.toBits) ((j : ℤ) - K.toNat)).re ∧
          Contains ⟨0, r.imlo[j]!, r.imhi[j]!⟩ (coeff z (value L.toBits) ((j : ℤ) - K.toNat)).im) ∧
    (ValidInput xs zlo zhi L → K.toNat ≤ 2 ^ 53 → 1 / 2 ^ 400 ≤ value L.toBits →
      value L.toBits ≤ 2 ^ 400 →
      (∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) →
      r.status = 0) ∧
    (ValidInput xs zlo zhi L → K.toNat ≤ 2 ^ 53 → 1 / 2 ^ 400 ≤ value L.toBits →
      value L.toBits ≤ 2 ^ 400 →
      (∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) →
      ∀ j < 2 * K.toNat + 1,
        value r.rehi[j]!.toBits - value r.relo[j]!.toBits ≤
            coeffWidth Real.cos xs zlo zhi (value L.toBits) |(((j : ℤ) - K.toNat : ℤ) : ℝ)| ∧
          value r.imhi[j]!.toBits - value r.imlo[j]!.toBits ≤
            coeffWidth Real.sin xs zlo zhi (value L.toBits) |(((j : ℤ) - K.toNat : ℤ) : ℝ)|)

theorem fourierCoeffs_spec (xs zlo zhi : Array Float) (L : Float) (K : UInt64)
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 29) (h3 : zhi.size < 2 ^ 64) :
    CoeffsSpec xs zlo zhi L K (fourierCoeffs xs zlo zhi L K) := by
  have h2' : zlo.size < 2 ^ 64 := h2.trans (by norm_num)
  obtain ⟨hs, h3', he⟩ := fourierCoeffs_status (L := L) (K := K) h1 h2' h3
  exact ⟨hs, h3', he, fourierCoeffs_sound h1 h2' h3,
    fun hI hK hl hh hz => fourierCoeffs_accepts h1 h2 h3 hI hK hl hh hz,
    fun hI hK hl hh hz => fourierCoeffs_width h1 h2 h3 hI hK hl hh hz⟩

open scoped Classical in
/-- **The export `fourierCoeffs`.**  Called from a ready store on any arrays `xs`, `zlo`, `zhi`, a
word `L`, and a count `K`, it returns without a trap coefficients that satisfy `CoeffsSpec`: status
0, 1, or 3; status 3 exactly when the input is invalid or `K > 2^53`; empty arrays unless the status
is 0; for status 0, four arrays of `2K + 1` floats whose entry `j` holds the intervals, with finite
ordered ends, `[relo[j], rehi[j]]` of the real part and `[imlo[j], imhi[j]]` of the imaginary part
of `ẑⱼ₋ₖ` for every `z` that is integrable on `[0, L]` and lies in `[zlo[i], zhi[i]]` on each cell
of positive length; acceptance of valid input with `K ≤ 2^53`, `2^-400 ≤ L ≤ 2^400`, and cells'
intervals at most `2^400` in magnitude; and for such input the real interval of entry `j` at most
`coeffWidth Real.cos xs zlo zhi L |j - K|` wide and the imaginary one at most
`coeffWidth Real.sin xs zlo zhi L |j - K|`.  The call raises the allocator's top by at most
`(2K + 1) (112 N + 640) + 280` bytes for `N` cells, and by at most 224 bytes on invalid input. -/
theorem fourierCoeffs_master :
    Verified.Master compiled.module compiled.tables "fourierCoeffs"
      (fun x => if x.1.size < 2 ^ 64 ∧ x.2.1.size < 2 ^ 64 ∧ x.2.2.1.size < 2 ^ 64 ∧
          ¬(ValidInput x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧ x.2.2.2.2.toNat ≤ 2 ^ 53) then 224
        else (2 * x.2.2.2.2.toNat + 1) * (112 * x.2.1.size + 640) + 280)
      (fun _ : Array Float × Array Float × Array Float × Float × UInt64 => True)
      (fun x (r : Coefficients) => CoeffsSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 r) :=
  .of_trapFree compiled.fourierCoeffs.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    fourierCoeffs_export
    (fun x _ _ _ h => h.mono (fourierCoeffs_alloc x))
    (fun x _ _ _ _ h => h.trans (Nat.add_le_add_left (fourierCoeffs_alloc x) _))
    fun _ _ _ x ⟨_, _, _, ⟨_, _, h1⟩, ⟨_, _, _, ⟨_, _, h2⟩, ⟨_, _, _, ⟨_, _, h3⟩, _⟩⟩⟩ _ =>
      fourierCoeffs_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (lt_of_lt_of_le (by simpa using h1.values.size_lt_memory32) (by norm_num))
        (by simpa using h2.values.size_lt_memory32)
        (lt_of_lt_of_le (by simpa using h3.values.size_lt_memory32) (by norm_num))

#print axioms fourierCoeff_master
#print axioms fourierCoeffs_master
#print axioms fourierCoeff_sound
#print axioms fourierCoeffs_sound
#print axioms fourierCoeff_accepts
#print axioms fourierCoeffs_accepts
#print axioms fourierCoeff_width
#print axioms fourierCoeffs_width
#print axioms fourierCoeff_const
#print axioms coeff_re
#print axioms coeff_im
#print axioms coeff_eq_fourierCoeffOn
#print axioms coeff_neg
#print axioms coeff_const

end Library.Numerics.Integration.Fourier
