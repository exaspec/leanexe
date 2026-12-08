module

public import Library.Numerics.Integration.Fourier.Program
public import Library.Numerics.Integration.Fourier.Spec
public import Library.Numerics.Integration.Proof
public import Library.Numerics.Interval.FunctionsProof

@[expose] public section

/-!
Soundness of the Fourier coefficients.  `encloses_frequency` encloses `ω = 2πk/L` from the
enclosures of 2, π, and the exactly converted `k`, and `cellCos_encloses` and `cellSin_encloses`
enclose `z(s) cos(ωs)` and `z(s) sin(ωs)` for `s` in a cell and `z(s)` in the cell's interval.
`mean_sound` states that an accepted `mean` contains `(1/L) ∫₀ᴸ f` for every `f` that is integrable
on `[0, L]` and lies in the cells' intervals, through `integratePanels_sound` of the panel
integrator.  With `coeff_re` and `coeff_im` these give `modeCoeff_sound`, and `fourierCoeff_sound`
and `fourierCoeffs_sound` add the input checks.
-/

namespace Library.Numerics.Integration.Fourier

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
open Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

set_option exponentiation.threshold 4096

/-! ### The enclosures of the integrands -/

theorem two_value : Finite (2.0 : Float).toBits ∧ value (2.0 : Float).toBits = 2 := by
  have hb : (2.0 : Float).toBits = 0x4000000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 ^ 1075 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

theorem encloses_point (x : Float) : Encloses (point x) (value x.toBits) := fun h =>
  (point_sound h).2

/-- `frequency L k` encloses `ω = 2πk/L` for `|k| ≤ 2^53`. -/
theorem encloses_frequency {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53) :
    Encloses (frequency L k) (2 * Real.pi * (k.toInt : ℝ) / value L.toBits) := by
  have h2 : Encloses (point 2.0) 2 := by
    have := encloses_point 2.0
    rwa [two_value.2] at this
  exact encloses_div (encloses_mul (encloses_mul h2 encloses_pi) (encloses_ofInt hk rfl))
    (encloses_point L)

/-- An accepted `cellCos` contains `v cos(ωs)` for `v` in `[zl, zh]`, `s` in `[x, y]`, and `ω` in
`w`. -/
theorem cellCos_encloses {w : Interval} {ω : ℝ} (hw : Encloses w ω) {zl zh x y : Float} {s v : ℝ}
    (hz : Contains ⟨0, zl, zh⟩ v) (hs : Contains ⟨0, x, y⟩ s) :
    Encloses (cellCos Trig.invPi Trig.halfPi w zl zh x y) (v * Real.cos (ω * s)) :=
  encloses_mul (fun _ => hz) (encloses_cosI (encloses_mul hw fun _ => hs))

/-- An accepted `cellSin` contains `v sin(ωs)` for `v` in `[zl, zh]`, `s` in `[x, y]`, and `ω` in
`w`. -/
theorem cellSin_encloses {w : Interval} {ω : ℝ} (hw : Encloses w ω) {zl zh x y : Float} {s v : ℝ}
    (hz : Contains ⟨0, zl, zh⟩ v) (hs : Contains ⟨0, x, y⟩ s) :
    Encloses (cellSin Trig.invPi Trig.halfPi w zl zh x y) (v * Real.sin (ω * s)) :=
  encloses_mul (fun _ => hz) (encloses_sinI (encloses_mul hw fun _ => hs))

/-! ### The mean over the mesh -/

theorem allAccepted_iff {cells : Array Interval} {n : UInt64} :
    allAccepted cells n = true ↔ ∀ i < n.toNat, cells[i]!.status = 0 := by
  unfold allAccepted
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [ofNat_toNat (by have := n.toNat_lt; simp at this; omega), beq_iff_eq]

/-- An accepted `mean` contains `(1/L) ∫₀ᴸ f` for every `f` that is integrable on `[0, L]` and lies
in the first `n` intervals of `cells` on the cells of positive length of the mesh `xs`. -/
theorem mean_sound {xs : Array Float} {cells : Array Interval} {n : UInt64} {L : Float}
    (h1 : xs.size < 2 ^ 64) (h : (mean xs cells n L).status = 0) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (value L.toBits))
    (hc : ∀ i < n.toNat, node xs i < node xs (i + 1) →
      ∀ s ∈ Set.Icc (node xs i) (node xs (i + 1)), Contains cells[i]! (f s)) :
    Contains (mean xs cells n L) ((∫ s in (0 : ℝ)..value L.toBits, f s) / value L.toBits) := by
  unfold mean at h ⊢
  obtain ⟨sa, sb, hd⟩ := div_sound h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hlo : (LeanExe.build n fun i => cells[i.toNat]!.lo).size = n.toNat :=
    LeanExe.Dialect.build_size _ _
  have hhi : (LeanExe.build n fun i => cells[i.toNat]!.hi).size = n.toNat :=
    LeanExe.Dialect.build_size _ _
  obtain ⟨-, hI⟩ := integratePanels_sound h1 (by rw [hlo]; exact hn) (by rw [hhi]; exact hn) sa
  rw [zero_lit_value.2] at hI
  have hint := hI f hf fun i hi hpos s hs => by
    rw [hlo] at hi
    obtain ⟨-, -, -, l, u⟩ := hc i hi hpos s hs
    rw [LeanExe.Dialect.build_get hi, LeanExe.Dialect.build_get hi, ofNat_toNat (by omega)]
    exact ⟨l, u⟩
  exact (hd _ _ hint (point_sound sb).2).2

/-- An accepted `mean` contains a number: its ends are finite and ordered. -/
theorem mean_nonempty {xs : Array Float} {cells : Array Interval} {n : UInt64} {L : Float}
    (h1 : xs.size < 2 ^ 64) (h : (mean xs cells n L).status = 0) :
    ∃ x, Contains (mean xs cells n L) x := by
  unfold mean at h ⊢
  obtain ⟨sa, sb, hd⟩ := div_sound h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  obtain ⟨fl, fh, hle, -, -⟩ := integratePanels_ends h1
    (by rw [LeanExe.Dialect.build_size]; exact hn) (by rw [LeanExe.Dialect.build_size]; exact hn) sa
  exact ⟨_, (hd _ _ ⟨sa, fl, fh, le_rfl, hle⟩ (point_sound sb).2).2⟩

/-! ### One mode -/

/-- The intervals of `z(s) cos(ωs)` on the cells. -/
abbrev cosCells (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float) (k : Int64) :
    Array Interval :=
  LeanExe.build zlo.size.toUInt64 fun i =>
    cellCos inv half (frequency L k) zlo[i.toNat]! zhi[i.toNat]! xs[i.toNat]! xs[(i + 1).toNat]!

/-- The intervals of `z(s) sin(ωs)` on the cells. -/
abbrev sinCells (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float) (k : Int64) :
    Array Interval :=
  LeanExe.build zlo.size.toUInt64 fun i =>
    cellSin inv half (frequency L k) zlo[i.toNat]! zhi[i.toNat]! xs[i.toNat]! xs[(i + 1).toNat]!

theorem modeCoeff_eq (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float) (k : Int64) :
    modeCoeff inv half xs zlo zhi L k =
      if allAccepted (cosCells inv half xs zlo zhi L k) zlo.size.toUInt64 &&
          allAccepted (sinCells inv half xs zlo zhi L k) zlo.size.toUInt64 &&
          (mean xs (cosCells inv half xs zlo zhi L k) zlo.size.toUInt64 L).status == 0 &&
          (neg (mean xs (sinCells inv half xs zlo zhi L k) zlo.size.toUInt64 L)).status == 0 then
        (mean xs (cosCells inv half xs zlo zhi L k) zlo.size.toUInt64 L,
          neg (mean xs (sinCells inv half xs zlo zhi L k) zlo.size.toUInt64 L))
      else (⟨1, 0.0, 0.0⟩, ⟨1, 0.0, 0.0⟩) := rfl

/-- `modeCoeff` returns two intervals of the same status, 0 or 1. -/
theorem modeCoeff_status (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float)
    (k : Int64) :
    let r := modeCoeff inv half xs zlo zhi L k
    r.2.status = r.1.status ∧ (r.1.status = 0 ∨ r.1.status = 1) := by
  intro r
  simp only [r, modeCoeff_eq]
  split_ifs with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [hc.2, hc.1.2]
    simp
  · simp

/-- On valid input with `|k| ≤ 2^53`, an accepted `modeCoeff` holds two accepted intervals, which
contain the real and the imaginary part of `ẑₖ` for every `z` that is integrable on `[0, L]` and lies
in `[zlo[i], zhi[i]]` on each cell of positive length. -/
theorem modeCoeff_sound {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 64) (hV : ValidMesh xs zlo zhi 0.0 L)
    (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (h : (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).1.status = 0) {z : ℝ → ℝ}
    (hz : IntervalIntegrable z volume 0 (value L.toBits)) (hcb : CellBounds z xs zlo zhi) :
    (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).2.status = 0 ∧
      Contains (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).1
        (coeff z (value L.toBits) k.toInt).re ∧
      Contains (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).2
        (coeff z (value L.toBits) k.toInt).im := by
  rw [modeCoeff_eq] at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hac, has⟩, hmc⟩, hms⟩ := hc
    rw [allAccepted_iff] at hac has
    have hn : zlo.size.toUInt64.toNat = zlo.size := toNat_toUInt64 h2
    have hw := encloses_frequency (L := L) hk
    have hzc : ∀ i < zlo.size, node xs i < node xs (i + 1) →
        ∀ s ∈ Set.Icc (node xs i) (node xs (i + 1)), Contains ⟨0, zlo[i]!, zhi[i]!⟩ (z s) ∧
          Contains ⟨0, xs[i]!, xs[i + 1]!⟩ s := fun i hi hpos s hs => by
      obtain ⟨f1, f2, -⟩ := hV.2.2.2 i hi
      have hxs := hV.2.2.1.2.2.2.1
      have hsz := hV.1
      obtain ⟨l, u⟩ := hcb i hi hpos s hs
      exact ⟨⟨rfl, f1, f2, l, u⟩, ⟨rfl, hxs i (by omega), hxs (i + 1) (by omega), hs.1, hs.2⟩⟩
    have hget : ∀ i < zlo.size,
        (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! =
            cellCos Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]! ∧
          (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! =
            cellSin Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]! :=
      fun i hi => by
        have hi' : i < zlo.size.toUInt64.toNat := by rw [hn]; exact hi
        simp only [cosCells, sinCells]
        rw [LeanExe.Dialect.build_get hi', LeanExe.Dialect.build_get hi', ofNat_toNat (by omega),
          ofNat_succ_toNat (by omega)]
        exact ⟨rfl, rfl⟩
    have hzi : IntervalIntegrable z volume 0 (value L.toBits) := hz
    have cosI : Contains (mean xs (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)
        zlo.size.toUInt64 L)
        ((∫ s in (0 : ℝ)..value L.toBits,
          z s * Real.cos (2 * Real.pi * (k.toInt : ℝ) / value L.toBits * s)) / value L.toBits) :=
      mean_sound h1 hmc (hzi.mul_continuousOn (Continuous.continuousOn (by fun_prop)))
        fun i hi hpos s hs => by
          rw [hn] at hi hac
          obtain ⟨hzs, hss⟩ := hzc i hi hpos s hs
          have e := hac i hi
          rw [(hget i hi).1] at e ⊢
          exact cellCos_encloses hw hzs hss e
    have sinI : Contains (mean xs (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)
        zlo.size.toUInt64 L)
        ((∫ s in (0 : ℝ)..value L.toBits,
          z s * Real.sin (2 * Real.pi * (k.toInt : ℝ) / value L.toBits * s)) / value L.toBits) :=
      mean_sound h1 (neg_sound hms).1
        (hzi.mul_continuousOn (Continuous.continuousOn (by fun_prop)))
        fun i hi hpos s hs => by
          rw [hn] at hi has
          obtain ⟨hzs, hss⟩ := hzc i hi hpos s hs
          have e := has i hi
          rw [(hget i hi).2] at e ⊢
          exact cellSin_encloses hw hzs hss e
    refine ⟨hms, ?_, ?_⟩
    · rw [coeff_re hz]; exact cosI
    · rw [coeff_im hz]; exact (neg_sound hms).2 _ sinI
  · exact absurd h (by decide)

/-- An accepted `modeCoeff` holds two intervals that each contain a number: their ends are finite
and ordered. -/
theorem modeCoeff_nonempty {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (h : (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).1.status = 0) :
    (∃ x, Contains (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).1 x) ∧
      ∃ y, Contains (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).2 y := by
  rw [modeCoeff_eq] at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨-, hmc⟩, hms⟩ := hc
    obtain ⟨x, hx⟩ := mean_nonempty h1 hmc
    obtain ⟨y, hy⟩ := mean_nonempty h1 (neg_sound hms).1
    exact ⟨⟨x, hx⟩, ⟨-y, (neg_sound hms).2 y hy⟩⟩
  · exact absurd h (by decide)

/-! ### The checks -/

/-- Valid input of the coefficients: `L > 0` and a mesh of `[0, L]` with a finite, ordered interval
for each cell. -/
def ValidInput (xs zlo zhi : Array Float) (L : Float) : Prop :=
  0 < value L.toBits ∧ ValidMesh xs zlo zhi 0.0 L

theorem validInput_iff {xs zlo zhi : Array Float} {L : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : zlo.size < 2 ^ 64) (h3 : zhi.size < 2 ^ 64) :
    validInput xs zlo zhi L = true ↔ ValidInput xs zlo zhi L := by
  unfold validInput ValidInput
  rw [Bool.and_eq_true, validMesh_iff h1 h2 h3, decide_eq_true_iff]
  constructor
  · rintro ⟨hl, hV⟩
    have hf : Finite L.toBits := hV.2.2.1.2.2.1
    refine ⟨?_, hV⟩
    have := (lt_iff_value zero_lit_value.1 hf).mp hl
    rwa [zero_lit_value.2] at this
  · rintro ⟨hl, hV⟩
    have hf : Finite L.toBits := hV.2.2.1.2.2.1
    refine ⟨(lt_iff_value zero_lit_value.1 hf).mpr ?_, hV⟩
    rwa [zero_lit_value.2]

theorem modeOk_iff (k : Int64) : modeOk k = true ↔ k.toInt.natAbs ≤ 2 ^ 53 := by
  unfold modeOk
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Int64.le_iff_toInt_le,
    Int64.le_iff_toInt_le]
  have e1 : (-9007199254740992 : Int64).toInt = -9007199254740992 := by decide
  have e2 : (9007199254740992 : Int64).toInt = 9007199254740992 := by decide
  rw [e1, e2]
  omega

/-! ### One mode with the input check -/

theorem fourierCoeff_eq (xs zlo zhi : Array Float) (L : Float) (k : Int64) :
    fourierCoeff xs zlo zhi L k =
      if validInput xs zlo zhi L && modeOk k then modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k
      else (⟨3, 0.0, 0.0⟩, ⟨3, 0.0, 0.0⟩) := rfl

/-- The two intervals of `fourierCoeff` have the same status, which is 0, 1, or 3, and it is 3
exactly when the input is invalid or `|k| > 2^53`. -/
theorem fourierCoeff_status {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 64) (h3 : zhi.size < 2 ^ 64) :
    let r := fourierCoeff xs zlo zhi L k
    r.2.status = r.1.status ∧ (r.1.status = 0 ∨ r.1.status = 1 ∨ r.1.status = 3) ∧
      (r.1.status = 3 ↔ ¬(ValidInput xs zlo zhi L ∧ k.toInt.natAbs ≤ 2 ^ 53)) := by
  intro r
  simp only [r, fourierCoeff_eq]
  rw [← validInput_iff h1 h2 h3, ← modeOk_iff]
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨he, h01⟩ := modeCoeff_status Trig.invPi Trig.halfPi xs zlo zhi L k
    refine ⟨he, h01.elim (fun h => .inl h) (fun h => .inr (.inl h)), ?_⟩
    simp only [hc, and_self, not_true_eq_false, iff_false]
    rcases h01 with h | h <;> rw [h] <;> decide
  · simp only [Bool.and_eq_true] at hc
    simp [hc]

/-- **Soundness.**  An accepted `fourierCoeff` comes from valid input with `|k| ≤ 2^53`, its two
intervals have finite ordered ends, and they contain the real and the imaginary part of `ẑₖ = (1/L) ∫₀ᴸ z(s) exp(-2πiks/L) ds` for every
`z` that is integrable on `[0, L]` and lies in `[zlo[i], zhi[i]]` on each cell of positive length
of the mesh `xs`. -/
theorem fourierCoeff_sound {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 64) (h3 : zhi.size < 2 ^ 64)
    (h : (fourierCoeff xs zlo zhi L k).1.status = 0) :
    ValidInput xs zlo zhi L ∧ k.toInt.natAbs ≤ 2 ^ 53 ∧
      ((∃ x, Contains (fourierCoeff xs zlo zhi L k).1 x) ∧
        ∃ y, Contains (fourierCoeff xs zlo zhi L k).2 y) ∧
      ∀ z : ℝ → ℝ, IntervalIntegrable z volume 0 (value L.toBits) → CellBounds z xs zlo zhi →
        Contains (fourierCoeff xs zlo zhi L k).1 (coeff z (value L.toBits) k.toInt).re ∧
          Contains (fourierCoeff xs zlo zhi L k).2 (coeff z (value L.toBits) k.toInt).im := by
  rw [fourierCoeff_eq] at h ⊢
  split_ifs at h ⊢ with hc
  · rw [Bool.and_eq_true, validInput_iff h1 h2 h3, modeOk_iff] at hc
    exact ⟨hc.1, hc.2, modeCoeff_nonempty h1 h, fun z hz hcb =>
      (modeCoeff_sound h1 h2 hc.1.2 hc.2 h hz hcb).2⟩
  · exact absurd h (by decide)

/-- **A certified example.**  When every cell's interval is the point `c`, an accepted
`fourierCoeff` contains `c` in its first interval for `k = 0`, 0 there for `k ≠ 0`, and 0 in its
second interval: the coefficients `ĉ₀ = c` and `ĉₖ = 0` of the constant `c`. -/
theorem fourierCoeff_const {xs zlo zhi : Array Float} {L c : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 64) (h3 : zhi.size < 2 ^ 64)
    (hlo : ∀ i < zlo.size, zlo[i]! = c) (hhi : ∀ i < zhi.size, zhi[i]! = c)
    (h : (fourierCoeff xs zlo zhi L k).1.status = 0) :
    Contains (fourierCoeff xs zlo zhi L k).1 (if k.toInt = 0 then value c.toBits else 0) ∧
      Contains (fourierCoeff xs zlo zhi L k).2 0 := by
  obtain ⟨hI, -, -, hc⟩ := fourierCoeff_sound h1 h2 h3 h
  have hcb : CellBounds (fun _ => value c.toBits) xs zlo zhi := fun i hi _ s _ => by
    rw [hlo i hi, hhi i (by rw [hI.2.2.1]; exact hi)]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨r1, r2⟩ := hc (fun _ => value c.toBits) intervalIntegrable_const hcb
  rw [coeff_const hI.1] at r1 r2
  split_ifs at r1 r2 ⊢ with hk
  · simp only [Complex.ofReal_re, Complex.ofReal_im] at r1 r2
    exact ⟨r1, r2⟩
  · simp only [Complex.zero_re, Complex.zero_im] at r1 r2
    exact ⟨r1, r2⟩

/-! ### The modes `-K, ..., K` -/

/-- The coefficients' intervals of the modes `-K, ..., K` before the check of their statuses. -/
abbrev modes (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float) (K : UInt64) :
    Array (Interval × Interval) :=
  LeanExe.build (2 * K + 1) fun j => modeCoeff inv half xs zlo zhi L (j.toInt64 - K.toInt64)

/-- Whether every mode's intervals are accepted. -/
abbrev modesOk (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float) (K : UInt64) :
    Bool :=
  LeanExe.loop (2 * K + 1) true fun j ok =>
    ok && ((modes inv half xs zlo zhi L K)[j.toNat]!.1.status == 0 &&
      (modes inv half xs zlo zhi L K)[j.toNat]!.2.status == 0)

theorem fourierCoeffs_eq (xs zlo zhi : Array Float) (L : Float) (K : UInt64) :
    fourierCoeffs xs zlo zhi L K =
      if validInput xs zlo zhi L && decide (K ≤ 9007199254740992) then
        if modesOk Trig.invPi Trig.halfPi xs zlo zhi L K then
          ⟨0, LeanExe.build (2 * K + 1) fun j =>
              (modes Trig.invPi Trig.halfPi xs zlo zhi L K)[j.toNat]!.1.lo,
            LeanExe.build (2 * K + 1) fun j =>
              (modes Trig.invPi Trig.halfPi xs zlo zhi L K)[j.toNat]!.1.hi,
            LeanExe.build (2 * K + 1) fun j =>
              (modes Trig.invPi Trig.halfPi xs zlo zhi L K)[j.toNat]!.2.lo,
            LeanExe.build (2 * K + 1) fun j =>
              (modes Trig.invPi Trig.halfPi xs zlo zhi L K)[j.toNat]!.2.hi⟩
        else ⟨1, #[], #[], #[], #[]⟩
      else ⟨3, #[], #[], #[], #[]⟩ := rfl

theorem count_le_iff (K : UInt64) : K ≤ 9007199254740992 ↔ K.toNat ≤ 2 ^ 53 := by
  rw [UInt64.le_iff_toNat_le]
  rfl

theorem count_toNat {K : UInt64} (hK : K.toNat ≤ 2 ^ 53) : (2 * K + 1).toNat = 2 * K.toNat + 1 := by
  have a : (2 : UInt64).toNat = 2 := rfl
  have b : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_mul, a, b, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- Entry `j` of the modes belongs to the mode `j - K`. -/
theorem mode_toInt {K : UInt64} (hK : K.toNat ≤ 2 ^ 53) {j : ℕ} (hj : j < 2 * K.toNat + 1) :
    ((UInt64.ofNat j).toInt64 - K.toInt64).toInt = (j : ℤ) - K.toNat ∧
      ((j : ℤ) - K.toNat).natAbs ≤ 2 ^ 53 := by
  have e1 : (UInt64.ofNat j).toInt64.toInt = j := by
    rw [UInt64.toInt64_ofNat']
    exact Int64.toInt_ofNat_of_lt (by omega)
  have e2 : K.toInt64.toInt = K.toNat := by
    conv_lhs => rw [← UInt64.ofNat_toNat (x := K)]
    rw [UInt64.toInt64_ofNat']
    exact Int64.toInt_ofNat_of_lt (by omega)
  refine ⟨?_, by omega⟩
  rw [Int64.toInt_sub, e1, e2]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The intervals of `fourierCoeffs` have status 0, 1, or 3, status 3 exactly when the input is
invalid or `K > 2^53`, and empty arrays unless the status is 0. -/
theorem fourierCoeffs_status {xs zlo zhi : Array Float} {L : Float} {K : UInt64}
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 64) (h3 : zhi.size < 2 ^ 64) :
    let r := fourierCoeffs xs zlo zhi L K
    (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
      (r.status = 3 ↔ ¬(ValidInput xs zlo zhi L ∧ K.toNat ≤ 2 ^ 53)) ∧
      (r.status ≠ 0 → r.relo = #[] ∧ r.rehi = #[] ∧ r.imlo = #[] ∧ r.imhi = #[]) := by
  intro r
  simp only [r, fourierCoeffs_eq]
  rw [← validInput_iff h1 h2 h3, ← count_le_iff]
  split_ifs with hc hm
  · simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
    simp [hc]
  · simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
    simp [hc]
  · simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
    simp [hc]

/-- **Soundness of the modes.**  An accepted `fourierCoeffs` comes from valid input with
`K ≤ 2^53`, holds `2K + 1` intervals with finite ordered ends in each array, and entry `j` holds
intervals of the real and
the imaginary part of `ẑⱼ₋ₖ` for every `z` that is integrable on `[0, L]` and lies in
`[zlo[i], zhi[i]]` on each cell of positive length of the mesh `xs`. -/
theorem fourierCoeffs_sound {xs zlo zhi : Array Float} {L : Float} {K : UInt64}
    (h1 : xs.size < 2 ^ 64) (h2 : zlo.size < 2 ^ 64) (h3 : zhi.size < 2 ^ 64)
    (h : (fourierCoeffs xs zlo zhi L K).status = 0) :
    let r := fourierCoeffs xs zlo zhi L K
    ValidInput xs zlo zhi L ∧ K.toNat ≤ 2 ^ 53 ∧
      r.relo.size = 2 * K.toNat + 1 ∧ r.rehi.size = 2 * K.toNat + 1 ∧
      r.imlo.size = 2 * K.toNat + 1 ∧ r.imhi.size = 2 * K.toNat + 1 ∧
      (∀ j < 2 * K.toNat + 1, (∃ x, Contains ⟨0, r.relo[j]!, r.rehi[j]!⟩ x) ∧
        ∃ y, Contains ⟨0, r.imlo[j]!, r.imhi[j]!⟩ y) ∧
      ∀ z : ℝ → ℝ, IntervalIntegrable z volume 0 (value L.toBits) → CellBounds z xs zlo zhi →
        ∀ j < 2 * K.toNat + 1,
          Contains ⟨0, r.relo[j]!, r.rehi[j]!⟩ (coeff z (value L.toBits) ((j : ℤ) - K.toNat)).re ∧
          Contains ⟨0, r.imlo[j]!, r.imhi[j]!⟩ (coeff z (value L.toBits) ((j : ℤ) - K.toNat)).im := by
  intro r
  simp only [r]
  rw [fourierCoeffs_eq] at h ⊢
  split_ifs at h ⊢ with hc hm
  · simp only [Bool.and_eq_true, decide_eq_true_iff] at hc
    rw [validInput_iff h1 h2 h3, count_le_iff] at hc
    obtain ⟨hI, hK⟩ := hc
    have hm' := LeanExe.Dialect.loop_and_iff.mp hm
    have hn := count_toNat hK
    simp only [LeanExe.Dialect.build_size, hn]
    refine ⟨hI, hK, trivial, trivial, trivial, trivial, fun j hj => ?_, fun z hz hcb j hj => ?_⟩
    · have hj' : j < (2 * K + 1).toNat := by rw [hn]; exact hj
      have hjn : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
      have hok := hm' j hj'
      rw [hjn] at hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rw [LeanExe.Dialect.build_get hj'] at hok
      obtain ⟨⟨x, -, a1, a2, a3, a4⟩, ⟨y, -, b1, b2, b3, b4⟩⟩ := modeCoeff_nonempty h1 hok.1
      simp only [LeanExe.Dialect.build_get hj', hjn]
      exact ⟨⟨x, rfl, a1, a2, a3, a4⟩, ⟨y, rfl, b1, b2, b3, b4⟩⟩
    have hj' : j < (2 * K + 1).toNat := by rw [hn]; exact hj
    have hjn : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have hok := hm' j hj'
    rw [hjn] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rw [LeanExe.Dialect.build_get hj'] at hok
    obtain ⟨e, hk⟩ := mode_toInt hK hj
    obtain ⟨-, hre, him⟩ := modeCoeff_sound h1 h2 hI.2 (by rw [e]; exact hk) hok.1 hz hcb
    rw [e] at hre him
    simp only [LeanExe.Dialect.build_get hj', hjn]
    obtain ⟨-, a1, a2, a3, a4⟩ := hre
    obtain ⟨-, b1, b2, b3, b4⟩ := him
    exact ⟨⟨rfl, a1, a2, a3, a4⟩, ⟨rfl, b1, b2, b3, b4⟩⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end Library.Numerics.Integration.Fourier
