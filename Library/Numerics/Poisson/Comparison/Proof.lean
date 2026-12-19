module

public import Library.Numerics.Poisson.Comparison.Spec
public import Library.Numerics.Interval.ArithEncloses
public import Library.Numerics.Reductions.Binary64
public import LeanExe.Dialect.Lemmas
public import LeanExe.Dialect.ArrayLemmas
public import LeanExe.ProofKit.F64OrderComplete

@[expose] public section

/-!
The proof that `poissonCompare` meets `CompareSpec`.  The input check is `Valid` with the sizes
of the arrays other than `aLo` taken modulo `2^64`, `ValidW`, as the program reads them through
`toUInt64` (`inputOk_iff`).  `nodeTest_eq` states the node test as the two tests of the
specification, `Accepted` and `Confirmed`, and `nodesTest_spec` its loop as the first failing node.
`report_cases` then gives the report in four cases, from which every clause of `CompareSpec`
follows: the comparison inequalities from the enclosures of the four intervals
(`comparisons_of_confirmed`), the lower bounds of the three words from their outward roundings
(`nodalWord_spec`, `residualWord_spec`, `boundWord_spec`), the exact threshold from the binary64
numbers next to `1 / 50` (`within_iff`), and the certificate from `comparison_bound`.
`poissonCompare_certified` needs only `aLo.size < 2^64`, and `poissonCompare_sound` needs every size
below `2^64`, under which `ValidW` is `Valid`.
-/

namespace Library.Numerics.Poisson.Comparison

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval
open LeanExe.ProofKit

set_option exponentiation.threshold 4096

/-! ### Literals and the exact threshold -/

theorem half_value : Finite (0.5 : Float).toBits ∧ value (0.5 : Float).toBits = 1 / 2 := by
  have hb : (0.5 : Float).toBits = 0x3FE0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FE0000000000000 = 2 ^ 1073 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

theorem eighth_value : Finite (0.125 : Float).toBits ∧ value (0.125 : Float).toBits = 1 / 8 := by
  have hb : (0.125 : Float).toBits = 0x3FC0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FC0000000000000 = 2 ^ 1071 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

theorem tolerance_bits : tolerance.toBits = 0x3F947AE147AE147A := by decide +kernel

/-- The tolerance word is finite, positive, and at most `1 / 50`. -/
theorem tolerance_value :
    Finite tolerance.toBits ∧ 0 < value tolerance.toBits ∧ 50 * value tolerance.toBits ≤ 1 := by
  have h1 : 50 * Wasm.IEEE64.scaledValue 0x3F947AE147AE147A ≤ 2 ^ 1074 := by decide +kernel
  have h2 : 0 < Wasm.IEEE64.scaledValue 0x3F947AE147AE147A := by decide +kernel
  have h1' : (50 : ℝ) * (Wasm.IEEE64.scaledValue 0x3F947AE147AE147A : ℝ) ≤ 2 ^ 1074 := by
    exact_mod_cast h1
  have h2' : (0 : ℝ) < (Wasm.IEEE64.scaledValue 0x3F947AE147AE147A : ℝ) := by exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · rw [tolerance_bits]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · rw [tolerance_bits, value]; positivity
  · rw [tolerance_bits, value, mul_div_assoc', div_le_one (by positivity)]
    exact h1'

/-- The binary64 number after the tolerance word, `0.02`, lies above `1 / 50`. -/
theorem next_value :
    Finite (0x3F947AE147AE147B : UInt64) ∧ 1 < 50 * value (0x3F947AE147AE147B : UInt64) := by
  have h1 : 2 ^ 1074 < 50 * Wasm.IEEE64.scaledValue 0x3F947AE147AE147B := by decide +kernel
  have h1' : (2 : ℝ) ^ 1074 < 50 * (Wasm.IEEE64.scaledValue 0x3F947AE147AE147B : ℝ) := by
    exact_mod_cast h1
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  rw [value, mul_div_assoc', one_lt_div (by positivity)]
  exact h1'

/-- `within` decides `50 b ≤ 1` exactly for a finite `b`: no binary64 number lies strictly between
the tolerance word and the next one, `0.02`, and `1 / 50` lies between them. -/
theorem within_iff {b : Float} (hb : Finite b.toBits) :
    within b = true ↔ 50 * value b.toBits ≤ 1 := by
  obtain ⟨ft, pt, vt⟩ := tolerance_value
  obtain ⟨fn, vn⟩ := next_value
  unfold within
  rw [decide_eq_true_iff, le_iff_value hb ft]
  constructor
  · intro h
    linarith
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < value b.toBits := pt.trans hlt
    have hpb := (F64Order.positiveBits_iff b.toBits).2 ⟨hb, hpos⟩
    have hpt : F64Order.positiveBits tolerance.toBits = true := by rw [tolerance_bits]; decide
    have hpn : F64Order.positiveBits (0x3F947AE147AE147B : UInt64) = true := by decide
    have hbits := (F64Order.positive_word_lt_iff _ _ hpt hpb).2 hlt
    rw [tolerance_bits, UInt64.lt_iff_toNat_lt] at hbits
    rcases Nat.lt_or_ge (0x3F947AE147AE147B : UInt64).toNat b.toBits.toNat with hl | hl
    · have := (F64Order.positive_word_lt_iff _ _ hpn hpb).1 (UInt64.lt_iff_toNat_lt.2 hl)
      linarith
    · have he : b.toBits = 0x3F947AE147AE147B := by
        apply UInt64.toNat_inj.mp
        have : (0x3F947AE147AE147A : UInt64).toNat + 1 = (0x3F947AE147AE147B : UInt64).toNat := by
          decide
        omega
      rw [he] at h
      linarith

/-! ### Words, indices, and loops over arrays -/

theorem size_word {α : Type} (xs : Array α) : xs.size.toUInt64.toNat = xs.size % 2 ^ 64 := by
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']

theorem ofNat_toNat {k : ℕ} (hk : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  simp only [UInt64.toNat_ofNat']
  omega

theorem pred_toNat {k : ℕ} (h1 : 1 ≤ k) (hk : k < 2 ^ 64) :
    (UInt64.ofNat k - 1).toNat = k - 1 := by
  rw [UInt64.toNat_sub, ofNat_toNat hk]
  simp only [UInt64.reduceToNat]
  omega

theorem succ_toNat {k : ℕ} (hk : k + 1 < 2 ^ 64) : (UInt64.ofNat k + 1).toNat = k + 1 := by
  rw [UInt64.toNat_add, ofNat_toNat (by omega)]
  simp only [UInt64.reduceToNat]
  omega

theorem ofNat_succ {k : ℕ} (hk : k + 1 < 2 ^ 64) : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
  apply UInt64.toNat_inj.mp
  rw [succ_toNat hk, ofNat_toNat hk]

theorem comparisonFinite_iff (xs : Array Float) :
    comparisonFinite xs = true ↔ ∀ k < xs.size % 2 ^ 64, Finite xs[k]!.toBits := by
  unfold comparisonFinite
  rw [LeanExe.Dialect.loop_and_iff, size_word]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [ofNat_toNat (lt_of_lt_of_le hk (Nat.mod_lt _ (by norm_num)).le), finite_iff]

theorem ordered_iff (lo hi : Array Float) :
    ordered lo hi = true ↔ ∀ k < lo.size % 2 ^ 64, lo[k]! ≤ hi[k]! := by
  unfold ordered
  rw [LeanExe.Dialect.loop_and_iff, size_word]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [ofNat_toNat (lt_of_lt_of_le hk (Nat.mod_lt _ (by norm_num)).le), decide_eq_true_iff]

/-! ### The input check -/

/-- `Valid` with the sizes of the arrays other than `aLo` taken modulo `2^64`, as the program
reads them; the two agree when every size is below `2^64` (`validW_iff`). -/
def ValidW (aLo aHi dLo dHi vLo vHi lo up : Array Float) : Prop :=
  1 ≤ aLo.size ∧ aLo.size < 2 ^ 53 ∧ aHi.size % 2 ^ 64 = aLo.size ∧
    dLo.size % 2 ^ 64 = aLo.size ∧ dHi.size % 2 ^ 64 = aLo.size ∧
    vLo.size % 2 ^ 64 = aLo.size + 1 ∧ vHi.size % 2 ^ 64 = aLo.size + 1 ∧
    lo.size % 2 ^ 64 = aLo.size + 1 ∧ up.size % 2 ^ 64 = aLo.size + 1 ∧
    (∀ j < aLo.size, Finite aLo[j]!.toBits ∧ Finite aHi[j]!.toBits ∧ Finite dLo[j]!.toBits ∧
      Finite dHi[j]!.toBits ∧ val aLo j ≤ val aHi j ∧ val dLo j ≤ val dHi j) ∧
    (∀ i ≤ aLo.size, Finite vLo[i]!.toBits ∧ Finite vHi[i]!.toBits ∧ Finite lo[i]!.toBits ∧
      Finite up[i]!.toBits ∧ val vLo i ≤ val vHi i ∧ val lo i ≤ val up i) ∧
    val lo 0 ≤ 0 ∧ 0 ≤ val up 0 ∧ val lo aLo.size ≤ 0 ∧ 0 ≤ val up aLo.size

theorem validW_iff {aLo aHi dLo dHi vLo vHi lo up : Array Float}
    (hs : aHi.size < 2 ^ 64 ∧ dLo.size < 2 ^ 64 ∧ dHi.size < 2 ^ 64 ∧ vLo.size < 2 ^ 64 ∧
      vHi.size < 2 ^ 64 ∧ lo.size < 2 ^ 64 ∧ up.size < 2 ^ 64) :
    ValidW aLo aHi dLo dHi vLo vHi lo up ↔ Valid aLo aHi dLo dHi vLo vHi lo up := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  unfold ValidW Valid
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4,
    Nat.mod_eq_of_lt h5, Nat.mod_eq_of_lt h6, Nat.mod_eq_of_lt h7]

theorem sizesOk_iff {aLo aHi dLo dHi vLo vHi lo up : Array Float} (hm : aLo.size < 2 ^ 64) :
    sizesOk aLo aHi dLo dHi vLo vHi lo up = true ↔
      1 ≤ aLo.size ∧ aLo.size < 2 ^ 53 ∧ aHi.size % 2 ^ 64 = aLo.size ∧
        dLo.size % 2 ^ 64 = aLo.size ∧ dHi.size % 2 ^ 64 = aLo.size ∧
        vLo.size % 2 ^ 64 = aLo.size + 1 ∧ vHi.size % 2 ^ 64 = aLo.size + 1 ∧
        lo.size % 2 ^ 64 = aLo.size + 1 ∧ up.size % 2 ^ 64 = aLo.size + 1 := by
  unfold sizesOk
  have hw : aLo.size.toUInt64.toNat = aLo.size := by rw [size_word, Nat.mod_eq_of_lt hm]
  have hlt : aLo.size % 2 ^ 64 = aLo.size := Nat.mod_eq_of_lt hm
  have eq1 : ∀ n : ℕ, (n.toUInt64 = aLo.size.toUInt64) ↔ n % 2 ^ 64 = aLo.size := by
    intro n
    rw [← UInt64.toNat_inj]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    rw [hlt]
  have eq2 : ∀ n : ℕ, aLo.size < 2 ^ 53 →
      ((n.toUInt64 = aLo.size.toUInt64 + 1) ↔ n % 2 ^ 64 = aLo.size + 1) := by
    intro n hb
    have hlt2 : (aLo.size + 1) % 2 ^ 64 = aLo.size + 1 := Nat.mod_eq_of_lt (by omega)
    rw [← UInt64.toNat_inj, UInt64.toNat_add]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', UInt64.reduceToNat]
    rw [hlt, hlt2]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, hw, UInt64.reduceToNat]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩
    exact ⟨a1, a2, (eq1 _).1 a3, (eq1 _).1 a4, (eq1 _).1 a5, (eq2 _ a2).1 a6, (eq2 _ a2).1 a7,
      (eq2 _ a2).1 a8, (eq2 _ a2).1 a9⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, (eq1 _).2 a3⟩, (eq1 _).2 a4⟩, (eq1 _).2 a5⟩, (eq2 _ a2).2 a6⟩,
      (eq2 _ a2).2 a7⟩, (eq2 _ a2).2 a8⟩, (eq2 _ a2).2 a9⟩

theorem zero_le_iff {x : Float} (hx : Finite x.toBits) : (0.0 : Float) ≤ x ↔ 0 ≤ value x.toBits := by
  rw [le_iff_value zero_lit_value.1 hx, zero_lit_value.2]

theorem le_zero_iff {x : Float} (hx : Finite x.toBits) : x ≤ (0.0 : Float) ↔ value x.toBits ≤ 0 := by
  rw [le_iff_value hx zero_lit_value.1, zero_lit_value.2]

/-- The input check is `ValidW` when `aLo` has fewer than `2^64` words. -/
theorem inputOk_iff {aLo aHi dLo dHi vLo vHi lo up : Array Float} (hm : aLo.size < 2 ^ 64) :
    inputOk aLo aHi dLo dHi vLo vHi lo up = true ↔ ValidW aLo aHi dLo dHi vLo vHi lo up := by
  unfold inputOk
  by_cases hsz : sizesOk aLo aHi dLo dHi vLo vHi lo up = true
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := (sizesOk_iff hm).1 hsz
    have hw : aLo.size.toUInt64.toNat = aLo.size := by rw [size_word, Nat.mod_eq_of_lt hm]
    simp only [hsz, ↓reduceIte, Bool.and_eq_true, comparisonFinite_iff, ordered_iff,
      decide_eq_true_eq, hw, Nat.mod_eq_of_lt hm, s3, s4, s5, s6, s7, s8, s9, and_assoc]
    unfold ValidW
    simp only [UInt64.toNat_zero]
    constructor
    · rintro ⟨fa, fb, fc, fd, fe, ff, fg, fh, oa, ob, oc, od, b1, b2, b3, b4⟩
      have nodeF : ∀ i ≤ aLo.size, Finite vLo[i]!.toBits ∧ Finite vHi[i]!.toBits ∧
          Finite lo[i]!.toBits ∧ Finite up[i]!.toBits := fun i hi =>
        ⟨fe i (by omega), ff i (by omega), fg i (by omega), fh i (by omega)⟩
      refine ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, fun j hj => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨fa j hj, fb j hj, fc j hj, fd j hj, (le_iff_value (fa j hj) (fb j hj)).1 (oa j hj),
          (le_iff_value (fc j hj) (fd j hj)).1 (ob j hj)⟩
      · obtain ⟨n1, n2, n3, n4⟩ := nodeF i hi
        exact ⟨n1, n2, n3, n4, (le_iff_value n1 n2).1 (oc i (by omega)),
          (le_iff_value n3 n4).1 (od i (by omega))⟩
      · exact (le_zero_iff (nodeF 0 (by omega)).2.2.1).1 b1
      · exact (zero_le_iff (nodeF 0 (by omega)).2.2.2).1 b2
      · exact (le_zero_iff (nodeF aLo.size le_rfl).2.2.1).1 b3
      · exact (zero_le_iff (nodeF aLo.size le_rfl).2.2.2).1 b4
    · rintro ⟨-, -, -, -, -, -, -, -, -, hc, hn, b1, b2, b3, b4⟩
      refine ⟨fun j hj => (hc j hj).1, fun j hj => (hc j hj).2.1,
        fun j hj => (hc j hj).2.2.1, fun j hj => (hc j hj).2.2.2.1,
        fun i hi => (hn i (by omega)).1, fun i hi => (hn i (by omega)).2.1,
        fun i hi => (hn i (by omega)).2.2.1, fun i hi => (hn i (by omega)).2.2.2.1,
        fun j hj => (le_iff_value (hc j hj).1 (hc j hj).2.1).2 (hc j hj).2.2.2.2.1,
        fun j hj => (le_iff_value (hc j hj).2.2.1 (hc j hj).2.2.2.1).2 (hc j hj).2.2.2.2.2,
        fun i hi => (le_iff_value (hn i (by omega)).1 (hn i (by omega)).2.1).2
          (hn i (by omega)).2.2.2.2.1,
        fun i hi => (le_iff_value (hn i (by omega)).2.2.1 (hn i (by omega)).2.2.2.1).2
          (hn i (by omega)).2.2.2.2.2, ?_, ?_, ?_, ?_⟩
      · exact (le_zero_iff (hn 0 (by omega)).2.2.1).2 b1
      · exact (zero_le_iff (hn 0 (by omega)).2.2.2.1).2 b2
      · exact (le_zero_iff (hn aLo.size le_rfl).2.2.1).2 b3
      · exact (zero_le_iff (hn aLo.size le_rfl).2.2.2.1).2 b4
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      exact absurd h (by decide)
    · rintro ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩
      exact absurd ((sizesOk_iff hm).2 ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩) hsz

/-! ### The intervals of the node test -/

theorem encloses_pt (x : Float) : Encloses (point x) (value x.toBits) := fun h => (point_sound h).2

theorem encloses_congr {I : Interval} {x y : ℝ} (h : Encloses I x) (e : x = y) : Encloses I y :=
  e ▸ h

/-- The point interval of the conversion of `n ≤ 2^53` holds `n`. -/
theorem encloses_count {n : ℕ} (hn : n ≤ 2 ^ 53) :
    Encloses (point (UInt64.ofNat n).toFloat) (n : ℝ) := by
  have h' := Library.Numerics.Reductions.Binary64.toFloat_exact (UInt64.ofNat n)
    (by rw [ofNat_toNat (by omega)]; exact hn)
  rw [ofNat_toNat (by omega)] at h'
  have e : value (UInt64.ofNat n).toFloat.toBits = n := by
    have := h'.2
    rw [abs_nonpos_iff, sub_eq_zero] at this
    exact this
  exact encloses_congr (encloses_pt _) e

/-- `gridFactor n c` holds `c / n²` for `n ≤ 2^53`. -/
theorem gridFactor_encloses {n : ℕ} (hn : n ≤ 2 ^ 53) (c : Float) :
    Encloses (gridFactor n.toUInt64 c) (value c.toBits / (n : ℝ) ^ 2) := by
  have h := encloses_div (encloses_pt c) (encloses_mul (encloses_count hn) (encloses_count hn))
  exact encloses_congr h (by ring)

theorem secondDiff_encloses (xs : Array Float) {k : ℕ} (h1 : 1 ≤ k) (hk : k + 1 < 2 ^ 64) :
    Encloses (secondDiff xs (UInt64.ofNat k)) (2 * val xs k - val xs (k - 1) - val xs (k + 1)) := by
  unfold secondDiff
  rw [pred_toNat h1 (by omega), succ_toNat hk, ofNat_toNat (by omega)]
  exact encloses_congr (encloses_sub (encloses_sub (encloses_add (encloses_pt _) (encloses_pt _))
    (encloses_pt _)) (encloses_pt _)) (by unfold val; ring)

theorem rightSide_encloses {c : Interval} {x : ℝ} (hc : Encloses c x) (g : Array Float) {k : ℕ}
    (h1 : 1 ≤ k) (hk : k < 2 ^ 64) :
    Encloses (rightSide c g (UInt64.ofNat k)) (x * (val g (k - 1) + val g k)) := by
  unfold rightSide
  rw [pred_toNat h1 hk, ofNat_toNat hk]
  exact encloses_mul hc (encloses_add (encloses_pt _) (encloses_pt _))

instance (aLo aHi lo up : Array Float) (i : ℕ) : Decidable (Accepted aLo aHi lo up i) := by
  unfold Accepted
  infer_instance

instance (aLo aHi lo up : Array Float) (i : ℕ) : Decidable (Confirmed aLo aHi lo up i) := by
  unfold Confirmed
  infer_instance

/-- The node test is the two tests of the specification. -/
theorem nodeTest_eq (aLo aHi lo up : Array Float) (i : ℕ) :
    nodeTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) (UInt64.ofNat i) =
      if Accepted aLo aHi lo up i then (if Confirmed aLo aHi lo up i then 0 else 4) else 3 := by
  unfold nodeTest Accepted Confirmed
  by_cases ha : (secondDiff up (UInt64.ofNat i)).status = 0 ∧
      (rightSide (gridFactor aLo.size.toUInt64 0.5) aHi (UInt64.ofNat i)).status = 0 ∧
      (secondDiff lo (UInt64.ofNat i)).status = 0 ∧
      (rightSide (gridFactor aLo.size.toUInt64 0.5) aLo (UInt64.ofNat i)).status = 0
  · obtain ⟨a1, a2, a3, a4⟩ := ha
    simp only [a1, a2, a3, a4, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
    by_cases hc : (rightSide (gridFactor aLo.size.toUInt64 0.5) aHi (UInt64.ofNat i)).hi ≤
        (secondDiff up (UInt64.ofNat i)).lo ∧
      (secondDiff lo (UInt64.ofNat i)).hi ≤
        (rightSide (gridFactor aLo.size.toUInt64 0.5) aLo (UInt64.ofNat i)).lo
    · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, and_self]
    · simp only [hc, ↓reduceIte]
      rw [not_and_or] at hc
      rcases hc with hc | hc <;> simp [hc]
  · simp only [ha, ↓reduceIte]
    rw [not_and_or, not_and_or, not_and_or] at ha
    rcases ha with ha | ha | ha | ha <;> simp [ha]

/-- A passed test at an interior node gives both comparison inequalities over the exact values. -/
theorem comparisons_of_confirmed {aLo aHi lo up : Array Float} {i : ℕ} (h1 : 1 ≤ i)
    (hm : aLo.size < 2 ^ 53) (hi : i < aLo.size)
    (ha : Accepted aLo aHi lo up i) (hc : Confirmed aLo aHi lo up i) :
    (1 / (aLo.size : ℝ)) ^ 2 / 2 * (val aHi (i - 1) + val aHi i) ≤
        2 * val up i - val up (i - 1) - val up (i + 1) ∧
      2 * val lo i - val lo (i - 1) - val lo (i + 1) ≤
        (1 / (aLo.size : ℝ)) ^ 2 / 2 * (val aLo (i - 1) + val aLo i) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨c1, c2⟩ := hc
  have hg := gridFactor_encloses (n := aLo.size) (by omega) 0.5
  rw [half_value.2] at hg
  have e : (1 : ℝ) / 2 / (aLo.size : ℝ) ^ 2 = (1 / (aLo.size : ℝ)) ^ 2 / 2 := by ring
  rw [e] at hg
  have du := secondDiff_encloses up h1 (k := i) (by omega) a1
  have ru := rightSide_encloses hg aHi h1 (k := i) (by omega) a2
  have dl := secondDiff_encloses lo h1 (k := i) (by omega) a3
  have rl := rightSide_encloses hg aLo h1 (k := i) (by omega) a4
  have v1 := (le_iff_value ru.2.2.1 du.2.1).1 c1
  have v2 := (le_iff_value dl.2.2.1 rl.2.1).1 c2
  exact ⟨by linarith [ru.2.2.2.2, du.2.2.2.1], by linarith [dl.2.2.2.2, rl.2.2.2.1]⟩

/-! ### The loop over the interior nodes -/

/-- `nodesTest` returns `(0, 0)` when every interior node's test gives 0, and otherwise the first
nonzero outcome with its node. -/
theorem nodesTest_spec (aLo aHi lo up : Array Float) (c : Interval) {n : ℕ} (hn : 1 ≤ n)
    (hn2 : n < 2 ^ 53) :
    (nodesTest aLo aHi lo up c (UInt64.ofNat n) = (0, 0) ∧
        ∀ i, 0 < i → i < n → nodeTest aLo aHi lo up c (UInt64.ofNat i) = 0) ∨
      ∃ k, 0 < k ∧ k < n ∧ nodeTest aLo aHi lo up c (UInt64.ofNat k) ≠ 0 ∧
        (∀ i, 0 < i → i < k → nodeTest aLo aHi lo up c (UInt64.ofNat i) = 0) ∧
        nodesTest aLo aHi lo up c (UInt64.ofNat n) =
          (nodeTest aLo aHi lo up c (UInt64.ofNat k), UInt64.ofNat k) := by
  let T : ℕ → UInt64 := fun i => nodeTest aLo aHi lo up c (UInt64.ofNat i)
  have hcount : (UInt64.ofNat n - 1).toNat = n - 1 := pred_toNat hn (by omega)
  have key := LeanExe.Dialect.loop_induction (n := UInt64.ofNat n - 1)
    (init := ((0 : UInt64), (0 : UInt64)))
    (f := fun j s => if s.1 == 0 then
      (if nodeTest aLo aHi lo up c (j + 1) == 0 then s else (nodeTest aLo aHi lo up c (j + 1), j + 1))
      else s)
    (fun j s => (s = (0, 0) ∧ ∀ i, 0 < i → i ≤ j → T i = 0) ∨
      ∃ k, 0 < k ∧ k ≤ j ∧ T k ≠ 0 ∧ (∀ i, 0 < i → i < k → T i = 0) ∧ s = (T k, UInt64.ofNat k))
    (Or.inl ⟨rfl, fun i h1 h2 => absurd h2 (by omega)⟩) ?_
  · rw [hcount] at key
    unfold nodesTest
    rcases key with ⟨h1, h2⟩ | ⟨k, k1, k2, k3, k4, k5⟩
    · exact Or.inl ⟨h1, fun i a b => h2 i a (by omega)⟩
    · exact Or.inr ⟨k, k1, by omega, k3, k4, k5⟩
  · intro k s hk hP
    rw [hcount] at hk
    have hs : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := ofNat_succ (by omega)
    simp only [hs]
    rcases hP with ⟨rfl, h2⟩ | ⟨k0, k1, k2, k3, k4, rfl⟩
    · simp only [beq_self_eq_true, ↓reduceIte]
      by_cases ht : T (k + 1) = 0
      · have ht' : (nodeTest aLo aHi lo up c (UInt64.ofNat (k + 1)) == 0) = true := by
          simpa [T] using ht
        simp only [ht', ↓reduceIte]
        refine Or.inl ⟨by simp, fun i a b => ?_⟩
        rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact h2 i a (by omega)
        · have : i = k + 1 := by omega
          rw [this]; exact ht
      · have ht' : (nodeTest aLo aHi lo up c (UInt64.ofNat (k + 1)) == 0) = false := by
          simpa [T] using ht
        simp only [ht', Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨k + 1, by omega, le_rfl, ht, fun i a b => h2 i a (by omega), rfl⟩
    · have hn0 : ((T k0, UInt64.ofNat k0).1 == 0) = false := by simpa using k3
      simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨k0, k1, by omega, k3, k4, rfl⟩

/-! ### The words -/

theorem nodalWord_spec (vLo vHi lo up : Array Float) (h : (nodalWord vLo vHi lo up).status = 0) :
    Finite (nodalWord vLo vHi lo up).value.toBits ∧
      0 ≤ value (nodalWord vLo vHi lo up).value.toBits ∧
      ∀ i < vLo.size % 2 ^ 64, val vHi i - val lo i ≤ value (nodalWord vLo vHi lo up).value.toBits ∧
        val up i - val vLo i ≤ value (nodalWord vLo vHi lo up).value.toBits := by
  have key := LeanExe.Dialect.loop_induction (n := vLo.size.toUInt64)
    (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      let p := outSub true vHi[i.toNat]! lo[i.toNat]!
      let q := outSub true up[i.toNat]! vLo[i.toNat]!
      if s.status == 0 && p.status == 0 && q.status == 0 then
        (⟨0, fmax s.value (fmax p.value q.value)⟩ : Checked)
      else rejectedChecked)
    (fun k s => s.status = 0 → Finite s.value.toBits ∧ 0 ≤ value s.value.toBits ∧
      ∀ i < k, val vHi i - val lo i ≤ value s.value.toBits ∧
        val up i - val vLo i ≤ value s.value.toBits)
    (fun _ => ⟨zero_lit_value.1, zero_lit_value.2.ge, fun i hi => absurd hi (by omega)⟩) ?_
  · rw [size_word] at key
    exact key h
  · intro k s hk hP hs
    rw [size_word] at hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
    simp only [hk'] at hs ⊢
    by_cases hc : (s.status == 0 && (outSub true vHi[k]! lo[k]!).status == 0 &&
        (outSub true up[k]! vLo[k]!).status == 0) = true
    · simp only [hc, ↓reduceIte] at hs ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      obtain ⟨f0, z0, b0⟩ := hP c1
      obtain ⟨-, -, sp⟩ := outSub_accepted c2
      obtain ⟨-, -, sq⟩ := outSub_accepted c3
      obtain ⟨fp, bp⟩ := upper sp
      obtain ⟨fq, bq⟩ := upper sq
      obtain ⟨fm, vm⟩ := fmax_value fp fq
      obtain ⟨fM, vM⟩ := fmax_value f0 fm
      rw [vm] at vM
      refine ⟨fM, ?_, fun i hi => ?_⟩
      · rw [vM]; exact z0.trans (le_max_left _ _)
      · rw [vM]
        rcases Nat.lt_or_ge i k with h | h
        · obtain ⟨b1, b2⟩ := b0 i h
          exact ⟨b1.trans (le_max_left _ _), b2.trans (le_max_left _ _)⟩
        · have : i = k := by omega
          subst this
          unfold val
          exact ⟨bp.trans ((le_max_left _ _).trans (le_max_right _ _)),
            bq.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, rejectedChecked] at hs
      exact absurd hs (by decide)

theorem residualWord_spec (aLo aHi dLo dHi : Array Float)
    (hf : ∀ j < aLo.size % 2 ^ 64, Finite aLo[j]!.toBits ∧ Finite dLo[j]!.toBits)
    (h : (residualWord aLo aHi dLo dHi).status = 0) :
    Finite (residualWord aLo aHi dLo dHi).value.toBits ∧
      0 ≤ value (residualWord aLo aHi dLo dHi).value.toBits ∧
      ∀ j < aLo.size % 2 ^ 64,
        val dHi j + val aHi j ≤ value (residualWord aLo aHi dLo dHi).value.toBits ∧
          -val dLo j - val aLo j ≤ value (residualWord aLo aHi dLo dHi).value.toBits := by
  have key := LeanExe.Dialect.loop_induction (n := aLo.size.toUInt64)
    (init := (⟨0, 0.0⟩ : Checked))
    (f := fun j s =>
      let p := outAdd true dHi[j.toNat]! aHi[j.toNat]!
      let q := outAdd true (-dLo[j.toNat]!) (-aLo[j.toNat]!)
      if s.status == 0 && p.status == 0 && q.status == 0 then
        (⟨0, fmax s.value (fmax p.value q.value)⟩ : Checked)
      else rejectedChecked)
    (fun k s => s.status = 0 → Finite s.value.toBits ∧ 0 ≤ value s.value.toBits ∧
      ∀ j < k, val dHi j + val aHi j ≤ value s.value.toBits ∧
        -val dLo j - val aLo j ≤ value s.value.toBits)
    (fun _ => ⟨zero_lit_value.1, zero_lit_value.2.ge, fun i hi => absurd hi (by omega)⟩) ?_
  · rw [size_word] at key
    exact key h
  · intro k s hk hP hs
    rw [size_word] at hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
    simp only [hk'] at hs ⊢
    by_cases hc : (s.status == 0 && (outAdd true dHi[k]! aHi[k]!).status == 0 &&
        (outAdd true (-dLo[k]!) (-aLo[k]!)).status == 0) = true
    · simp only [hc, ↓reduceIte] at hs ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      obtain ⟨f0, z0, b0⟩ := hP c1
      obtain ⟨-, -, sp⟩ := outAdd_accepted c2
      obtain ⟨-, -, sq⟩ := outAdd_accepted c3
      obtain ⟨fp, bp⟩ := upper sp
      obtain ⟨fq, bq⟩ := upper sq
      obtain ⟨fa, fd⟩ := hf k hk
      rw [(neg_value fd).2, (neg_value fa).2] at bq
      obtain ⟨fm, vm⟩ := fmax_value fp fq
      obtain ⟨fM, vM⟩ := fmax_value f0 fm
      rw [vm] at vM
      refine ⟨fM, ?_, fun i hi => ?_⟩
      · rw [vM]; exact z0.trans (le_max_left _ _)
      · rw [vM]
        rcases Nat.lt_or_ge i k with h | h
        · obtain ⟨b1, b2⟩ := b0 i h
          exact ⟨b1.trans (le_max_left _ _), b2.trans (le_max_left _ _)⟩
        · have : i = k := by omega
          subst this
          unfold val
          refine ⟨bp.trans ((le_max_left _ _).trans (le_max_right _ _)),
            le_trans ?_ (bq.trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
          linarith
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, rejectedChecked] at hs
      exact absurd hs (by decide)

theorem boundWord_spec {e r : Float} {c : Interval} (h : (boundWord e r c).status = 0) :
    c.status = 0 ∧ Finite (boundWord e r c).value.toBits ∧
      value e.toBits + value r.toBits * value c.hi.toBits ≤ value (boundWord e r c).value.toBits := by
  unfold boundWord at h ⊢
  by_cases hc : (c.status == 0) = true
  · simp only [hc, ↓reduceIte] at h ⊢
    by_cases hb : ((outMul true r c.hi).status == 0 &&
        (outAdd true e (outMul true r c.hi).value).status == 0) = true
    · simp only [hb, ↓reduceIte] at h ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨-, -, sp⟩ := outMul_accepted hb.1
      obtain ⟨-, -, sb⟩ := outAdd_accepted hb.2
      obtain ⟨-, bp⟩ := upper sp
      obtain ⟨fb, bb⟩ := upper sb
      exact ⟨beq_iff_eq.mp hc, fb, by linarith⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, rejectedChecked] at h
      exact absurd h (by decide)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, rejectedChecked] at h
    exact absurd h (by decide)

/-! ### The report -/

theorem firstFailure_unique {aLo aHi lo up : Array Float} {k k' : ℕ}
    (h : FirstFailure aLo aHi lo up k) (h' : FirstFailure aLo aHi lo up k') : k = k' := by
  obtain ⟨a1, -, a3, a4⟩ := h
  obtain ⟨b1, -, b3, b4⟩ := h'
  rcases lt_trichotomy k k' with hl | he | hl
  · exact absurd (b4 k a1 hl) a3
  · exact he
  · exact absurd (a4 k' b1 hl) b3

theorem not_firstFailure {aLo aHi lo up : Array Float} (h : AllConfirmed aLo aHi lo up) (k : ℕ) :
    ¬FirstFailure aLo aHi lo up k := fun ⟨a1, a2, a3, _⟩ => a3 (h k a1 a2)

/-- The report in four cases: invalid arrays; a first failing interior node, with status 4 when its
intervals are accepted and 3 otherwise; every node confirmed and a rejected step of the words; and
every node confirmed with the words of the checked calculation and the threshold's verdict. -/
theorem report_cases {aLo aHi dLo dHi vLo vHi lo up : Array Float} (hm : aLo.size < 2 ^ 64) :
    (¬ValidW aLo aHi dLo dHi vLo vHi lo up ∧
        poissonCompare aLo aHi dLo dHi vLo vHi lo up = ⟨1, 0, 0.0, 0.0, 0.0⟩) ∨
      (ValidW aLo aHi dLo dHi vLo vHi lo up ∧ ∃ k, FirstFailure aLo aHi lo up k ∧
        poissonCompare aLo aHi dLo dHi vLo vHi lo up =
          ⟨if Accepted aLo aHi lo up k then 4 else 3, UInt64.ofNat k, 0.0, 0.0, 0.0⟩) ∨
      (ValidW aLo aHi dLo dHi vLo vHi lo up ∧ AllConfirmed aLo aHi lo up ∧
        ¬WordsAccepted aLo aHi dLo dHi vLo vHi lo up ∧
        poissonCompare aLo aHi dLo dHi vLo vHi lo up = ⟨3, 0, 0.0, 0.0, 0.0⟩) ∨
      (ValidW aLo aHi dLo dHi vLo vHi lo up ∧ AllConfirmed aLo aHi lo up ∧
        WordsAccepted aLo aHi dLo dHi vLo vHi lo up ∧
        poissonCompare aLo aHi dLo dHi vLo vHi lo up =
          ⟨if within (boundWord (nodalWord vLo vHi lo up).value
              (residualWord aLo aHi dLo dHi).value (gridFactor aLo.size.toUInt64 0.125)).value
            then 0 else 2, 0,
            (boundWord (nodalWord vLo vHi lo up).value (residualWord aLo aHi dLo dHi).value
              (gridFactor aLo.size.toUInt64 0.125)).value,
            (nodalWord vLo vHi lo up).value, (residualWord aLo aHi dLo dHi).value⟩) := by
  by_cases hv : inputOk aLo aHi dLo dHi vLo vHi lo up = true
  · have hV := (inputOk_iff hm).1 hv
    obtain ⟨s1, s2, -⟩ := hV
    have hT : ∀ i, nodeTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) (UInt64.ofNat i) = 0 ↔
        Accepted aLo aHi lo up i ∧ Confirmed aLo aHi lo up i := by
      intro i
      rw [nodeTest_eq]
      split_ifs <;> simp_all
    have hns : (nodesTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) aLo.size.toUInt64 = (0, 0) ∧
        ∀ i, 0 < i → i < aLo.size →
          nodeTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) (UInt64.ofNat i) = 0) ∨
        ∃ k, 0 < k ∧ k < aLo.size ∧
          nodeTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) (UInt64.ofNat k) ≠ 0 ∧
          (∀ i, 0 < i → i < k →
            nodeTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) (UInt64.ofNat i) = 0) ∧
          nodesTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) aLo.size.toUInt64 =
            (nodeTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) (UInt64.ofNat k),
              UInt64.ofNat k) :=
      nodesTest_spec aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) s1 s2
    unfold poissonCompare
    simp only [hv, ↓reduceIte]
    rcases hns with ⟨h1, h2⟩ | ⟨k, k1, k2, k3, k4, k5⟩
    · have hA : AllConfirmed aLo aHi lo up := fun i a b => (hT i).1 (h2 i a b)
      rw [h1]
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hw : ((nodalWord vLo vHi lo up).status == 0 &&
          (residualWord aLo aHi dLo dHi).status == 0) = true
      · simp only [hw, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hw
        by_cases hb : ((boundWord (nodalWord vLo vHi lo up).value (residualWord aLo aHi dLo dHi).value
            (gridFactor aLo.size.toUInt64 0.125)).status == 0) = true
        · simp only [hb, ↓reduceIte]
          refine Or.inr (Or.inr (Or.inr ⟨(inputOk_iff hm).1 hv, hA,
            ⟨hw.1, hw.2, beq_iff_eq.mp hb⟩, ?_⟩))
          split_ifs <;> rfl
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine Or.inr (Or.inr (Or.inl ⟨(inputOk_iff hm).1 hv, hA, fun hW => hb ?_, by simp⟩))
          exact beq_iff_eq.mpr hW.2.2
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        refine Or.inr (Or.inr (Or.inl ⟨(inputOk_iff hm).1 hv, hA, fun hW => hw ?_, by simp⟩))
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hW.1, hW.2.1⟩
    · rw [k5]
      have hk : (nodeTest aLo aHi lo up (gridFactor aLo.size.toUInt64 0.5) (UInt64.ofNat k) == 0) =
          false := by simpa using k3
      simp only [hk, Bool.false_eq_true, ↓reduceIte]
      have hff : FirstFailure aLo aHi lo up k :=
        ⟨k1, k2, fun h => k3 ((hT k).2 h), fun i a b => (hT i).1 (k4 i a b)⟩
      refine Or.inr (Or.inl ⟨(inputOk_iff hm).1 hv, k, hff, ?_⟩)
      rw [nodeTest_eq]
      have hnc : ¬(Accepted aLo aHi lo up k ∧ Confirmed aLo aHi lo up k) := hff.2.2.1
      by_cases ha : Accepted aLo aHi lo up k
      · have hc : ¬Confirmed aLo aHi lo up k := fun h => hnc ⟨ha, h⟩
        simp only [ha, hc, ↓reduceIte]
      · simp only [ha, ↓reduceIte]
  · refine Or.inl ⟨fun h => hv ((inputOk_iff hm).2 h), ?_⟩
    unfold poissonCompare
    simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- On valid arrays whose tests pass and whose words are accepted, the words of the checked
calculation meet the clauses of status 0 or 2 of `CompareSpec`. -/
theorem words_facts {aLo aHi dLo dHi vLo vHi lo up : Array Float} {E R B : Float}
    (hV : ValidW aLo aHi dLo dHi vLo vHi lo up) (hA : AllConfirmed aLo aHi lo up)
    (hW : WordsAccepted aLo aHi dLo dHi vLo vHi lo up) (hE : (nodalWord vLo vHi lo up).value = E)
    (hR : (residualWord aLo aHi dLo dHi).value = R)
    (hB : (boundWord E R (gridFactor aLo.size.toUInt64 0.125)).value = B) :
    Finite B.toBits ∧ Finite E.toBits ∧ Finite R.toBits ∧ Comparisons aLo aHi lo up ∧
      (∀ i ≤ aLo.size, val vHi i - val lo i ≤ value E.toBits ∧ val up i - val vLo i ≤ value E.toBits) ∧
      (∀ j < aLo.size, val dHi j + val aHi j ≤ value R.toBits ∧
        -val dLo j - val aLo j ≤ value R.toBits) ∧
      value E.toBits + value R.toBits / (8 * (aLo.size : ℝ) ^ 2) ≤ value B.toBits ∧
      Certified aLo aHi dLo dHi vLo vHi lo up (value B.toBits) := by
  obtain ⟨s1, s2, -, -, -, s6, -, -, -, hc, hn, b1, b2, b3, b4⟩ := hV
  obtain ⟨w1, w2, w3⟩ := hW
  rw [hE, hR] at w3
  have hm64 : aLo.size % 2 ^ 64 = aLo.size := Nat.mod_eq_of_lt (by omega)
  obtain ⟨fE, -, bE⟩ := nodalWord_spec vLo vHi lo up w1
  obtain ⟨fR, zR, bR⟩ := residualWord_spec aLo aHi dLo dHi
    (fun j hj => by rw [hm64] at hj; exact ⟨(hc j hj).1, (hc j hj).2.2.1⟩) w2
  rw [hE] at fE bE
  rw [hR] at fR zR bR
  obtain ⟨c0, fB, bB⟩ := boundWord_spec w3
  rw [hB] at fB bB
  have hg := gridFactor_encloses (n := aLo.size) (by omega) 0.125 c0
  rw [eighth_value.2] at hg
  have hm' : (0 : ℝ) < aLo.size := by exact_mod_cast (show 0 < aLo.size by omega)
  have hcge : 1 / (8 * (aLo.size : ℝ) ^ 2) ≤ value (gridFactor aLo.size.toUInt64 0.125).hi.toBits := by
    have := hg.2.2.2.2
    have e : (1 : ℝ) / 8 / (aLo.size : ℝ) ^ 2 = 1 / (8 * (aLo.size : ℝ) ^ 2) := by
      field_simp
    linarith
  have hEB : value E.toBits + value R.toBits / (8 * (aLo.size : ℝ) ^ 2) ≤ value B.toBits := by
    have := mul_le_mul_of_nonneg_left hcge zR
    have e : value R.toBits * (1 / (8 * (aLo.size : ℝ) ^ 2)) =
        value R.toBits / (8 * (aLo.size : ℝ) ^ 2) := by ring
    linarith
  have hEi : ∀ i ≤ aLo.size, val vHi i - val lo i ≤ value E.toBits ∧
      val up i - val vLo i ≤ value E.toBits := fun i hi => bE i (by rw [s6]; omega)
  have hRj : ∀ j < aLo.size, val dHi j + val aHi j ≤ value R.toBits ∧
      -val dLo j - val aLo j ≤ value R.toBits := fun j hj => bR j (by rw [hm64]; exact hj)
  have hcmp : Comparisons aLo aHi lo up := fun i a b =>
    comparisons_of_confirmed (by omega) s2 b (hA i a b).1 (hA i a b).2
  refine ⟨fB, fE, fR, hcmp, hEi, hRj, hEB, ?_⟩
  intro a u v henc hu
  have cb := comparison_bound (m := aLo.size) (by omega) (aLo := val aLo) (aHi := val aHi)
    (dLo := val dLo) (dHi := val dHi) (vLo := val vLo) (vHi := val vHi) (L := val lo)
    (U := val up) (E := value E.toBits) (R := value R.toBits) hu henc.forcing henc.regular
    henc.second henc.nodes b1 b2 b3 b4
    (fun j hj => by
      have := (hcmp (j + 1) (by omega) hj).1
      simpa only [Nat.add_sub_cancel, show j + 1 + 1 = j + 2 by omega] using this)
    (fun j hj => by
      have := (hcmp (j + 1) (by omega) hj).2
      simpa only [Nat.add_sub_cancel, show j + 1 + 1 = j + 2 by omega] using this)
    hEi hRj
  exact ⟨cb.1, fun x hx => (cb.2 x hx).trans hEB⟩

/-- The composable theorem: when `aLo` has fewer than `2^64` words, a report of status 0 or 2
certifies, for every forcing and candidate that the arrays enclose, every solution of
`-u'' = a` on `(0, 1)` with zero boundary values, between the proposals at the nodes and within
the bound on `[0, 1]`, with a finite bound; status 0 means `50 B ≤ 1` and status 2 `50 B > 1`. -/
theorem poissonCompare_certified {aLo aHi dLo dHi vLo vHi lo up : Array Float}
    (hm : aLo.size < 2 ^ 64)
    (hs : (poissonCompare aLo aHi dLo dHi vLo vHi lo up).status = 0 ∨
      (poissonCompare aLo aHi dLo dHi vLo vHi lo up).status = 2) :
    Finite (poissonCompare aLo aHi dLo dHi vLo vHi lo up).bound.toBits ∧
      Certified aLo aHi dLo dHi vLo vHi lo up
        (value (poissonCompare aLo aHi dLo dHi vLo vHi lo up).bound.toBits) ∧
      ((poissonCompare aLo aHi dLo dHi vLo vHi lo up).status = 0 →
        50 * value (poissonCompare aLo aHi dLo dHi vLo vHi lo up).bound.toBits ≤ 1) ∧
      ((poissonCompare aLo aHi dLo dHi vLo vHi lo up).status = 2 →
        1 < 50 * value (poissonCompare aLo aHi dLo dHi vLo vHi lo up).bound.toBits) := by
  rcases report_cases (dLo := dLo) (dHi := dHi) (vLo := vLo) (vHi := vHi) hm with
    ⟨-, hr⟩ | ⟨-, k, -, hr⟩ | ⟨-, -, -, hr⟩ | ⟨hV, hA, hW, hr⟩
  · rw [hr] at hs; simp at hs
  · rw [hr] at hs; split_ifs at hs <;> simp at hs
  · rw [hr] at hs; simp at hs
  · rw [hr]
    obtain ⟨fB, -, -, -, -, -, -, hc⟩ := words_facts hV hA hW rfl rfl rfl
    refine ⟨fB, hc, fun h0 => ?_, fun h2 => ?_⟩
    · split_ifs at h0 with ht
      · exact (within_iff fB).1 ht
      · simp at h0
    · split_ifs at h2 with ht
      · simp at h2
      · exact not_le.mp fun h => ht ((within_iff fB).2 h)

/-- The Lean function meets `CompareSpec` when every array has fewer than `2^64` words. -/
theorem poissonCompare_sound {aLo aHi dLo dHi vLo vHi lo up : Array Float}
    (hs : aLo.size < 2 ^ 64 ∧ aHi.size < 2 ^ 64 ∧ dLo.size < 2 ^ 64 ∧ dHi.size < 2 ^ 64 ∧
      vLo.size < 2 ^ 64 ∧ vHi.size < 2 ^ 64 ∧ lo.size < 2 ^ 64 ∧ up.size < 2 ^ 64) :
    CompareSpec aLo aHi dLo dHi vLo vHi lo up (poissonCompare aLo aHi dLo dHi vLo vHi lo up) := by
  have hiff := validW_iff (aLo := aLo) (aHi := aHi) (dLo := dLo) (dHi := dHi) (vLo := vLo)
    (vHi := vHi) (lo := lo) (up := up) hs.2
  have cert := poissonCompare_certified (dLo := dLo) (dHi := dHi) (vLo := vLo) (vHi := vHi)
    (aHi := aHi) (lo := lo) (up := up) hs.1
  rcases report_cases (dLo := dLo) (dHi := dHi) (vLo := vLo) (vHi := vHi) hs.1 with
    ⟨hV, hr⟩ | ⟨hV, k, hk, hr⟩ | ⟨hV, hA, hW, hr⟩ | ⟨hV, hA, hW, hr⟩
  · have hV' : ¬Valid aLo aHi dLo dHi vLo vHi lo up := fun h => hV (hiff.2 h)
    rw [hr]
    unfold CompareSpec
    refine ⟨by simp, by simp [hV'], by simp [hV'], by simp [hV'], by simp [hV'],
      fun h => absurd h hV', fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, by simp, by simp, by simp⟩
  · have hV' := hiff.1 hV
    have hk64 : k < 2 ^ 64 := by have := hk.2.1; omega
    have hnot : ¬AllConfirmed aLo aHi lo up := fun h => not_firstFailure h k hk
    rw [hr]
    unfold CompareSpec
    by_cases ha : Accepted aLo aHi lo up k
    · simp only [ha, ↓reduceIte]
      refine ⟨by simp, by simp [hV'], by simp [hV']; exact ⟨k, hk, ha⟩, ?_, by simp [hnot],
        fun _ k' hk' => by rw [ofNat_toNat hk64]; exact firstFailure_unique hk hk',
        fun h => by simp [hV', hnot] at h, fun _ => by simp, by simp, by simp, by simp⟩
      simp only [hV', true_and, hnot, false_and, or_false]
      constructor
      · intro h; simp at h
      · rintro ⟨k', hk', ha'⟩
        exact absurd (firstFailure_unique hk hk' ▸ ha) ha'
    · simp only [ha, ↓reduceIte]
      refine ⟨by simp, by simp [hV'], ?_, ?_, by simp [hnot],
        fun _ k' hk' => by rw [ofNat_toNat hk64]; exact firstFailure_unique hk hk',
        fun h => by simp [hV', hnot] at h, fun _ => by simp, by simp, by simp, by simp⟩
      · simp only [hV', true_and]
        constructor
        · intro h; simp at h
        · rintro ⟨k', hk', ha'⟩
          exact absurd (firstFailure_unique hk hk' ▸ ha') ha
      · simp only [hV', true_and, hnot, false_and, or_false, true_iff]
        exact ⟨k, hk, ha⟩
  · have hV' := hiff.1 hV
    rw [hr]
    unfold CompareSpec
    refine ⟨by simp, by simp [hV'], ?_, ?_, by simp [hW], fun _ k hk => absurd hk (not_firstFailure hA k),
      fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, by simp, by simp, by simp⟩
    · simp only [hV', true_and]
      constructor
      · intro h; simp at h
      · rintro ⟨k, hk, -⟩
        exact absurd hk (not_firstFailure hA k)
    · simp only [hV', true_and, true_iff]
      exact Or.inr ⟨hA, hW⟩
  · have hV' := hiff.1 hV
    obtain ⟨fB, fE, fR, hcmp, hEi, hRj, hEB, hc⟩ := words_facts hV hA hW rfl rfl rfl
    rw [hr] at cert
    rw [hr]
    unfold CompareSpec
    have hst : (if within (boundWord (nodalWord vLo vHi lo up).value
        (residualWord aLo aHi dLo dHi).value (gridFactor aLo.size.toUInt64 0.125)).value
        then (0 : UInt64) else 2) = 0 ∨
        (if within (boundWord (nodalWord vLo vHi lo up).value
        (residualWord aLo aHi dLo dHi).value (gridFactor aLo.size.toUInt64 0.125)).value
        then (0 : UInt64) else 2) = 2 := by split_ifs <;> simp
    obtain ⟨-, -, c0, c2⟩ := cert hst
    refine ⟨by split_ifs <;> simp, ?_, ?_, ?_, ?_, fun _ k hk => absurd hk (not_firstFailure hA k),
      fun _ => rfl, fun h => by split_ifs at h <;> simp at h,
      fun _ => ⟨fB, fE, fR, rfl, rfl, rfl, hcmp, hEi, hRj, hEB, hc⟩, c0, c2⟩
    · constructor
      · intro h; split_ifs at h <;> simp at h
      · intro h; exact absurd hV' h
    · constructor
      · intro h; split_ifs at h <;> simp at h
      · rintro ⟨-, k, hk, -⟩; exact absurd hk (not_firstFailure hA k)
    · constructor
      · intro h; split_ifs at h <;> simp at h
      · rintro ⟨-, ⟨k, hk, -⟩ | ⟨-, hW'⟩⟩
        · exact absurd hk (not_firstFailure hA k)
        · exact absurd hW hW'
    · exact ⟨fun _ => ⟨hV', hA, hW⟩, fun _ => hst⟩

end Library.Numerics.Poisson.Comparison
