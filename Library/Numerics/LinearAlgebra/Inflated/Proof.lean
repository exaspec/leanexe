module

public import Library.Numerics.LinearAlgebra.Inflated.Program
public import Library.Numerics.LinearAlgebra.Interval.Accept
public import Library.Numerics.LinearAlgebra.Float64.Master
public import Library.Numerics.Bounds.Master

@[expose] public section

/-!
Soundness of the interval dot product by error inflation.  `selDot_eq` equates each sum of the
program with `Library.Numerics.LinearAlgebra.Float64.dot` of the weights and the array of the
selected ends, so that `Library.Numerics.LinearAlgebra.Float64.dot_spec`, and through it
`Library.Numerics.Reductions.Binary64.dot_bound`, bound its error by `γ_n P + n 2^-1074` with
`P ≤ S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|)` (`selDot_err`).  An accepted magnitude bound is at least `S`
(`magBound_ge`), an accepted budget is at least `γ_n m + n 2^-1074` for its argument `m ≥ 0`
(`budget_ge`), and the outward steps of the two ends keep the exact ends inside
(`dotCore_ends`).  `dotEnclosure_sound` states the inclusion for every point of the box.
-/

namespace Library.Numerics.LinearAlgebra.Inflated

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open LeanExe.ProofKit
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### Constants and conversions -/

theorem word_finite {w : UInt64} (h : w.toNat % 2 ^ 63 < 0x7FF0000000000000) : Finite w :=
  Library.Numerics.Polynomial.finite_of_abs w h

theorem minSub_bits : minSub.toBits = 1 := toBits_ofBits_of_finite (by decide)

theorem minSub_value : Finite minSub.toBits ∧ value minSub.toBits = 1 / 2 ^ 1074 := by
  rw [minSub_bits]
  refine ⟨word_finite (by decide), ?_⟩
  have hs : Wasm.IEEE64.scaledValue 1 = 1 := by decide
  simp [value, hs]

theorem magLimit_bits : magLimit.toBits = 0x7FC0000000000000 := toBits_ofBits_of_finite (by decide)

theorem magLimit_value : Finite magLimit.toBits ∧ value magLimit.toBits = 2 ^ 1021 := by
  rw [magLimit_bits]
  refine ⟨word_finite (by decide), ?_⟩
  have h := F64PositiveSpacing.boundary_value 2044 (by norm_num) (by norm_num)
  rw [show (UInt64.ofNat (2044 * 2 ^ 52)) = 0x7FC0000000000000 from rfl] at h
  rw [h]
  norm_num

/-- A word up to `2^53` converts exactly. -/
theorem toFloat_value {n : UInt64} (h : n.toNat ≤ 2 ^ 53) :
    Finite n.toFloat.toBits ∧ value n.toFloat.toBits = n.toNat := by
  obtain ⟨f, e⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact n h
  exact ⟨f, by linarith [abs_nonneg (value n.toFloat.toBits - n.toNat), abs_sub_le_iff.mp e]⟩

theorem sub_toNat {n : UInt64} (h : n.toNat < 2 ^ 52) :
    (9007199254740992 - n).toNat = 2 ^ 53 - n.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
  rfl

theorem abs_value (x : Float) : value x.abs.toBits = |value x.toBits| := by
  rw [F64Bits.toBits_abs, abs_eq_absBits]
  exact F64Order.absBits_value _

theorem abs_finite {x : Float} (hx : Finite x.toBits) : Finite x.abs.toBits := by
  rw [F64Bits.toBits_abs, abs_eq_absBits]
  exact F64Order.absBits_finite _ hx

/-! ### The selected ends -/

/-- The value of the selected end. -/
noncomputable def selVal (up : Bool) (w l u : ℝ) : ℝ :=
  if 0 ≤ w then (if up then u else l) else (if up then l else u)

theorem selEnd_finite (up : Bool) (w : Float) {l u : Float} (fl : Finite l.toBits)
    (fu : Finite u.toBits) : Finite (selEnd up w l u).toBits := by
  unfold selEnd
  cases up <;> split_ifs <;> assumption

theorem selEnd_value (up : Bool) {w : Float} (l u : Float) (fw : Finite w.toBits) :
    value (selEnd up w l u).toBits = selVal up (value w.toBits) (value l.toBits) (value u.toBits) := by
  unfold selEnd selVal
  by_cases hw : (0.0 : Float) ≤ w
  · rw [ite_eq_left hw, ite_eq_left ((value_nonneg_iff fw).mp hw)]
    cases up <;> rfl
  · rw [ite_eq_right hw, ite_eq_right fun h => hw ((value_nonneg_iff fw).mpr h)]
    cases up <;> rfl

theorem selVal_abs (up : Bool) (w l u : ℝ) : |w * selVal up w l u| ≤ |w| * max |l| |u| := by
  unfold selVal
  cases up
  · exact term_abs_le w l u w
  · exact term_abs_le' w l u w

/-- The sum of the products with the selected ends. -/
noncomputable def selSum (up : Bool) (w lo hi : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, val w i * selVal up (val w i) (val lo i) (val hi i)

theorem selSum_false (w lo hi : Array Float) (k : ℕ) : selSum false w lo hi k = lowSum w lo hi k :=
  rfl

theorem selSum_true (w lo hi : Array Float) (k : ℕ) : selSum true w lo hi k = highSum w lo hi k :=
  rfl

/-- The sum of the products with the lower ends is `lowerEnd` of the specification. -/
theorem selSum_false_eq (w lo hi : Array Float) :
    selSum false w lo hi w.size = lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi) :=
  (lowerEnd_eq w lo hi).symm

/-- The sum of the products with the upper ends is `upperEnd` of the specification. -/
theorem selSum_true_eq (w lo hi : Array Float) :
    selSum true w lo hi w.size = upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi) :=
  (upperEnd_eq w lo hi).symm

/-- The array of the selected ends, which the program reads without building it. -/
def selArr (up : Bool) (w lo hi : Array Float) : Array Float :=
  Array.ofFn fun i : Fin w.size => selEnd up w[i] lo[i.val]! hi[i.val]!

theorem selArr_get (up : Bool) (w lo hi : Array Float) {i : ℕ} (h : i < w.size) :
    (selArr up w lo hi)[i]! = selEnd up w[i]! lo[i]! hi[i]! := by
  unfold selArr
  rw [getElem!_pos _ i (by simpa using h), Array.getElem_ofFn, getElem!_pos w i h]
  rfl

theorem selDot_eq (up : Bool) (w lo hi : Array Float) (hw : w.size < 2 ^ 64) :
    selDot up w lo hi = Library.Numerics.LinearAlgebra.Float64.dot w (selArr up w lo hi) := by
  have h1 : selDot up w lo hi = (List.range w.size.toUInt64.toNat).foldl
      (fun acc j => acc + w[j]! * selEnd up w[j]! lo[j]! hi[j]!) 0.0 :=
    Library.Numerics.Reductions.Binary64.loop_toNat _ _
      (fun j acc => acc + w[j]! * selEnd up w[j]! lo[j]! hi[j]!)
  have h2 : Library.Numerics.LinearAlgebra.Float64.dot w (selArr up w lo hi) =
      (List.range w.size.toUInt64.toNat).foldl
        (fun acc j => acc + w[j]! * (selArr up w lo hi)[j]!) 0.0 :=
    Library.Numerics.Reductions.Binary64.loop_toNat _ _
      (fun j acc => acc + w[j]! * (selArr up w lo hi)[j]!)
  rw [h1, h2, toNat_toUInt64 hw]
  refine List.foldl_ext _ _ _ fun acc i hk => ?_
  rw [selArr_get up w lo hi (List.mem_range.mp hk)]

/-- **The error of each sum.**  For valid input of fewer than `2^52` terms with
`S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|) ≤ 2^1021`, the sum of the products with the selected ends, rounded to
nearest, is finite and within `γ_n S + n 2^-1074` of the exact sum, by `dot_spec`. -/
theorem selDot_err (up : Bool) {w lo hi : Array Float} (hv : Valid w lo hi)
    (hn : w.size < 2 ^ 52) (hS : magSum w lo hi w.size ≤ 2 ^ 1021) :
    Finite (selDot up w lo hi).toBits ∧
      |value (selDot up w lo hi).toBits - selSum up w lo hi w.size| ≤
        w.size / (2 ^ 53 - w.size) * magSum w lo hi w.size + w.size / 2 ^ 1074 := by
  have hw64 : w.size < 2 ^ 64 := hn.trans (by norm_num)
  have fw : ∀ i < w.size, Finite w[i]!.toBits := fun i hk => (hv.2.2 i hk).1
  have fs : ∀ i < w.size, Finite (selArr up w lo hi)[i]!.toBits := fun i hk => by
    rw [selArr_get up w lo hi hk]
    exact selEnd_finite up _ (hv.2.2 i hk).2.1 (hv.2.2 i hk).2.2.1
  have hsv : ∀ i < w.size, value w[i]!.toBits * value (selArr up w lo hi)[i]!.toBits =
      val w i * selVal up (val w i) (val lo i) (val hi i) := fun i hk => by
    rw [selArr_get up w lo hi hk, selEnd_value up _ _ (fw i hk)]
  have hP : ∑ i ∈ Finset.range w.size,
      |value w[i]!.toBits * value (selArr up w lo hi)[i]!.toBits| ≤ magSum w lo hi w.size :=
    Finset.sum_le_sum fun i hk => by
      rw [hsv i (Finset.mem_range.mp hk)]
      exact selVal_abs up _ _ _
  have memw : ∀ v ∈ w, Finite v.toBits := fun v hv' => by
    obtain ⟨i, hk, rfl⟩ := Array.mem_iff_getElem.mp hv'
    have := fw i hk
    rwa [getElem!_pos w i hk] at this
  have mems : ∀ v ∈ selArr up w lo hi, Finite v.toBits := fun v hv' => by
    obtain ⟨i, hk, rfl⟩ := Array.mem_iff_getElem.mp hv'
    have hk' : i < w.size := by simpa [selArr] using hk
    have := fs i hk'
    rwa [getElem!_pos _ i hk] at this
  obtain ⟨f, e⟩ := Library.Numerics.LinearAlgebra.Float64.dot_spec w (selArr up w lo hi) hn memw
    mems (hP.trans hS)
  rw [selDot_eq up w lo hi hw64]
  have hsum : ∑ i ∈ Finset.range w.size,
      value w[i]!.toBits * value (selArr up w lo hi)[i]!.toBits = selSum up w lo hi w.size :=
    Finset.sum_congr rfl fun i hk => hsv i (Finset.mem_range.mp hk)
  rw [hsum] at e
  refine ⟨f, e.trans ?_⟩
  have hg : (0 : ℝ) ≤ w.size / (2 ^ 53 - w.size) := by
    have : (w.size : ℝ) < 2 ^ 52 := by exact_mod_cast hn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hP hg]

/-! ### The magnitude bound -/

theorem magTerm_ge {w l u : Float} (h : (magTerm w l u).status = 0) (fl : Finite l.toBits)
    (fu : Finite u.toBits) :
    Finite (magTerm w l u).value.toBits ∧
      |value w.toBits| * max |value l.toBits| |value u.toBits| ≤
        value (magTerm w l u).value.toBits := by
  unfold magTerm at h ⊢
  obtain ⟨-, -, so⟩ := outMul_accepted h
  obtain ⟨fr, b⟩ := upper so
  obtain ⟨-, em⟩ := fmax_value (abs_finite fl) (abs_finite fu)
  rw [em, abs_value, abs_value, abs_value] at b
  exact ⟨fr, b⟩

/-- An accepted step of `magBound` adds its accepted state and accepted term. -/
theorem addUp_accepted {s t : Checked}
    (h : (if s.status == 0 && t.status == 0 then outAdd true s.value t.value
      else rejectedChecked).status = 0) :
    s.status = 0 ∧ t.status = 0 ∧ (outAdd true s.value t.value).status = 0 ∧
      (if s.status == 0 && t.status == 0 then outAdd true s.value t.value else rejectedChecked) =
        outAdd true s.value t.value := by
  by_cases hc : (s.status == 0 && t.status == 0) = true
  · rw [ite_eq_left hc] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1, hc.2, h, rfl⟩
  · rw [ite_eq_right hc] at h
    exact absurd h (by decide)

/-- An accepted state of `magBound` after `k` terms is finite and at least `S_k`. -/
def MagGe (w lo hi : Array Float) (k : ℕ) (s : Checked) : Prop :=
  s.status = 0 → Finite s.value.toBits ∧ magSum w lo hi k ≤ value s.value.toBits

theorem magSum_succ (w lo hi : Array Float) (k : ℕ) :
    magSum w lo hi (k + 1) = magSum w lo hi k + |val w k| * max |val lo k| |val hi k| :=
  Finset.sum_range_succ _ _

/-- **The magnitude bound.**  An accepted `magBound` of finite ends is finite and at least
`S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|)`. -/
theorem magBound_ge {w lo hi : Array Float} (hw : w.size < 2 ^ 64)
    (hf : ∀ i < w.size, Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits)
    (h : (magBound w lo hi).status = 0) :
    Finite (magBound w lo hi).value.toBits ∧
      magSum w lo hi w.size ≤ value (magBound w lo hi).value.toBits := by
  unfold magBound at h ⊢
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      let t := magTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!
      if s.status == 0 && t.status == 0 then outAdd true s.value t.value else rejectedChecked)
    (MagGe w lo hi) (fun _ => ⟨zero_lit_value.1, by simp [magSum, zero_lit_value.2]⟩)
    (fun k s hk ih hs => by
      rw [toNat_toUInt64 hw] at hk
      simp only [ofNat_toNat (hk.trans hw)] at hs ⊢
      obtain ⟨ss, ts, hs', he⟩ := addUp_accepted hs
      rw [he]
      obtain ⟨-, -, so⟩ := outAdd_accepted hs'
      obtain ⟨fr, b⟩ := upper so
      obtain ⟨-, hle⟩ := ih ss
      obtain ⟨-, tb⟩ := magTerm_ge ts (hf k hk).1 (hf k hk).2
      refine ⟨fr, ?_⟩
      rw [magSum_succ]
      linarith)
  rw [toNat_toUInt64 hw] at this
  exact this h

/-! ### The error budget -/

theorem two53_sub_value {n : UInt64} (hn : n.toNat < 2 ^ 52) :
    Finite (9007199254740992 - n).toFloat.toBits ∧
      value (9007199254740992 - n).toFloat.toBits = 2 ^ 53 - (n.toNat : ℝ) := by
  obtain ⟨fd, vd⟩ := toFloat_value (n := 9007199254740992 - n) (by rw [sub_toNat hn]; omega)
  rw [sub_toNat hn, Nat.cast_sub (by omega)] at vd
  exact ⟨fd, by rw [vd]; norm_num⟩

/-- **The computed error bound.**  An accepted `budget n m`, for `n < 2^52` and `m ≥ 0`, is finite
and at least `γ_n m + n 2^-1074` with `γ_n = n / (2^53 - n)`, its own roundings included. -/
theorem budget_ge {n : UInt64} {m : Float} (hn : n.toNat < 2 ^ 52) (hm : 0 ≤ value m.toBits)
    (h : (budget n m).status = 0) :
    Finite (budget n m).value.toBits ∧
      (n.toNat : ℝ) / (2 ^ 53 - n.toNat) * value m.toBits + n.toNat / 2 ^ 1074 ≤
        value (budget n m).value.toBits := by
  obtain ⟨-, vn⟩ := toFloat_value (n := n) (by omega)
  obtain ⟨-, vd⟩ := two53_sub_value hn
  unfold budget at h ⊢
  simp only at h ⊢
  by_cases c1 : ((outDiv true n.toFloat (9007199254740992 - n).toFloat).status == 0 &&
      (outMul true n.toFloat minSub).status == 0) = true
  · rw [ite_eq_left c1] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at c1
    by_cases c2 : ((outMul true (outDiv true n.toFloat (9007199254740992 - n).toFloat).value
        m).status == 0) = true
    · rw [ite_eq_left c2] at h ⊢
      simp only [beq_iff_eq] at c2
      obtain ⟨-, -, -, sg⟩ := outDiv_accepted c1.1
      obtain ⟨-, bg⟩ := upper sg
      obtain ⟨-, -, st⟩ := outMul_accepted c1.2
      obtain ⟨-, bt⟩ := upper st
      obtain ⟨-, -, ss⟩ := outMul_accepted c2
      obtain ⟨-, bs⟩ := upper ss
      obtain ⟨-, -, se⟩ := outAdd_accepted h
      obtain ⟨fe, be⟩ := upper se
      rw [vn, vd] at bg
      rw [vn, minSub_value.2] at bt
      have := mul_le_mul_of_nonneg_right bg hm
      refine ⟨fe, ?_⟩
      have e : (n.toNat : ℝ) / 2 ^ 1074 = n.toNat * (1 / 2 ^ 1074) := by ring
      rw [e]
      linarith
    · rw [ite_eq_right c2] at h
      exact absurd h (by decide)
  · rw [ite_eq_right c1] at h
    exact absurd h (by decide)

/-! ### The result -/

/-- The part of `dotEnclosure` after the input check. -/
def dotCore (w lo hi : Array Float) : Interval :=
  let n := w.size.toUInt64
  if n == 0 then ⟨0, 0.0, 0.0⟩
  else if n < 4503599627370496 then
    let m := magBound w lo hi
    if m.status == 0 && m.value ≤ magLimit then
      let e := budget n m.value
      if e.status == 0 then
        join true (outSub false (selDot false w lo hi) e.value)
          (outAdd true (selDot true w lo hi) e.value)
      else rejected
    else rejected
  else rejected

theorem dotEnclosure_eq (w lo hi : Array Float) :
    dotEnclosure w lo hi = if validDot w lo hi then dotCore w lo hi else ⟨3, 0.0, 0.0⟩ := rfl

theorem dotCore_status (w lo hi : Array Float) :
    (dotCore w lo hi).status = 0 ∨ (dotCore w lo hi).status = 1 := by
  unfold dotCore join
  dsimp only
  split_ifs <;> simp

theorem size_zero_of {w : Array Float} (hw : w.size < 2 ^ 64) (h : (w.size.toUInt64 == 0) = true) :
    w.size = 0 := by
  have := congrArg UInt64.toNat (beq_iff_eq.mp h)
  rwa [toNat_toUInt64 hw] at this

theorem size_lt_of {w : Array Float} (hw : w.size < 2 ^ 64)
    (h : w.size.toUInt64 < 4503599627370496) : w.size < 2 ^ 52 := by
  have := UInt64.lt_iff_toNat_lt.mp h
  rwa [toNat_toUInt64 hw] at this

/-- The magnitude test of `dotEnclosure`: an accepted magnitude bound at most `2^1021`. -/
theorem magTest {m : Checked} (h : (m.status == 0 && m.value ≤ magLimit) = true) :
    m.status = 0 ∧ (Finite m.value.toBits → value m.value.toBits ≤ 2 ^ 1021) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1, fun fm => ?_⟩
  rw [← magLimit_value.2]
  exact (le_iff_value fm magLimit_value.1).mp h.2

/-- The error bound that `dotEnclosure` computes. -/
def errBound (w lo hi : Array Float) : Checked := budget w.size.toUInt64 (magBound w lo hi).value

/-- The lower end of `dotEnclosure` before `join`. -/
def lowEnd (w lo hi : Array Float) : Checked :=
  outSub false (selDot false w lo hi) (errBound w lo hi).value

/-- The upper end of `dotEnclosure` before `join`. -/
def highEnd (w lo hi : Array Float) : Checked :=
  outAdd true (selDot true w lo hi) (errBound w lo hi).value

/-- **The accepted results after the input check.**  The point 0 for no terms, and otherwise, for
fewer than `2^52` terms, the ends of the two sums widened by an accepted error bound of an
accepted magnitude bound at most `2^1021`. -/
theorem dotCore_cases {w lo hi : Array Float} (hw : w.size < 2 ^ 64)
    (h : (dotCore w lo hi).status = 0) :
    (w.size = 0 ∧ dotCore w lo hi = ⟨0, 0.0, 0.0⟩) ∨
      (0 < w.size ∧ w.size < 2 ^ 52 ∧ (magBound w lo hi).status = 0 ∧
        (Finite (magBound w lo hi).value.toBits →
          value (magBound w lo hi).value.toBits ≤ 2 ^ 1021) ∧
        (errBound w lo hi).status = 0 ∧ (lowEnd w lo hi).status = 0 ∧
        (highEnd w lo hi).status = 0 ∧
        dotCore w lo hi = ⟨0, (lowEnd w lo hi).value, (highEnd w lo hi).value⟩) := by
  unfold dotCore at h ⊢
  simp only at h ⊢
  by_cases h0 : (w.size.toUInt64 == 0) = true
  · rw [ite_eq_left h0]
    exact Or.inl ⟨size_zero_of hw h0, rfl⟩
  rw [ite_eq_right h0] at h ⊢
  have hpos : 0 < w.size :=
    Nat.pos_of_ne_zero fun he => h0 (by rw [he]; rfl)
  by_cases h1 : w.size.toUInt64 < 4503599627370496
  swap
  · rw [ite_eq_right h1] at h
    exact absurd h (by decide)
  rw [ite_eq_left h1] at h ⊢
  by_cases h2 : ((magBound w lo hi).status == 0 && (magBound w lo hi).value ≤ magLimit) = true
  swap
  · rw [ite_eq_right h2] at h
    exact absurd h (by decide)
  rw [ite_eq_left h2] at h ⊢
  obtain ⟨hms, hml⟩ := magTest h2
  by_cases h3 : ((budget w.size.toUInt64 (magBound w lo hi).value).status == 0) = true
  swap
  · rw [ite_eq_right h3] at h
    exact absurd h (by decide)
  rw [ite_eq_left h3] at h ⊢
  obtain ⟨-, hl, hh, he⟩ := join_accepted h
  exact Or.inr ⟨hpos, size_lt_of hw h1, hms, hml, beq_iff_eq.mp h3, hl, hh, he⟩

/-- **The computed widening covers the error.**  For valid input of fewer than `2^52` terms, an
accepted magnitude bound `S̄ ≤ 2^1021`, and an accepted error bound `E`, each sum of the program,
rounded to nearest, lies within `E` of its exact end: `E ≥ γ_n S̄ + n 2^-1074 ≥ γ_n S + n 2^-1074`,
which bounds the error by `dot_spec`. -/
theorem errBound_covers (up : Bool) {w lo hi : Array Float} (hv : Valid w lo hi)
    (hn : w.size < 2 ^ 52) (hms : (magBound w lo hi).status = 0)
    (hm : value (magBound w lo hi).value.toBits ≤ 2 ^ 1021) (hes : (errBound w lo hi).status = 0) :
    Finite (selDot up w lo hi).toBits ∧ Finite (errBound w lo hi).value.toBits ∧
      |value (selDot up w lo hi).toBits - selSum up w lo hi w.size| ≤
        value (errBound w lo hi).value.toBits := by
  have hw : w.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨-, hSm⟩ := magBound_ge hw (fun i hk => ⟨(hv.2.2 i hk).2.1, (hv.2.2 i hk).2.2.1⟩) hms
  have hS0 := magSum_nonneg w lo hi w.size
  obtain ⟨fe, be⟩ := budget_ge (by rw [toNat_toUInt64 hw]; exact hn) (hS0.trans hSm) hes
  rw [toNat_toUInt64 hw] at be
  obtain ⟨fs, e⟩ := selDot_err up hv hn (hSm.trans hm)
  have hg0 : (0 : ℝ) ≤ w.size / (2 ^ 53 - w.size) := by
    have : (w.size : ℝ) < 2 ^ 52 := by exact_mod_cast hn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hγ := mul_le_mul_of_nonneg_left hSm hg0
  exact ⟨fs, fe, by unfold errBound; linarith⟩

/-- **The ends of an accepted result after the input check.**  For valid input, they are finite,
the lower end is at most the exact lower end `lowerEnd`, and the upper end at least `upperEnd`. -/
theorem dotCore_ends {w lo hi : Array Float} (hv : Valid w lo hi) (hw : w.size < 2 ^ 64)
    (h : (dotCore w lo hi).status = 0) :
    Finite (dotCore w lo hi).lo.toBits ∧ Finite (dotCore w lo hi).hi.toBits ∧
      value (dotCore w lo hi).lo.toBits ≤ lowSum w lo hi w.size ∧
      highSum w lo hi w.size ≤ value (dotCore w lo hi).hi.toBits := by
  rcases dotCore_cases hw h with ⟨h0, he⟩ | ⟨-, hn, hms, hml, hes, hl, hh, he⟩
  · rw [he, h0]
    simp [lowSum, highSum, zero_lit_value.1, zero_lit_value.2]
  obtain ⟨fm, -⟩ := magBound_ge hw
    (fun i hk => ⟨(hv.2.2 i hk).2.1, (hv.2.2 i hk).2.2.1⟩) hms
  obtain ⟨-, -, el⟩ := errBound_covers false hv hn hms (hml fm) hes
  obtain ⟨-, -, eh⟩ := errBound_covers true hv hn hms (hml fm) hes
  rw [selSum_false] at el
  rw [selSum_true] at eh
  unfold lowEnd at hl
  unfold highEnd at hh
  rw [he]
  obtain ⟨-, -, sl⟩ := outSub_accepted hl
  obtain ⟨fl, bl⟩ := lower sl
  obtain ⟨-, -, sh⟩ := outAdd_accepted hh
  obtain ⟨fh, bh⟩ := upper sh
  have el' := abs_sub_le_iff.mp el
  have eh' := abs_sub_le_iff.mp eh
  exact ⟨fl, fh, by unfold lowEnd; linarith, by unfold highEnd; linarith⟩

/-- The status of `dotEnclosure` is 0, 1, or 3, and it is 3 exactly when the input check
fails. -/
theorem dotEnclosure_status (w lo hi : Array Float) :
    ((dotEnclosure w lo hi).status = 0 ∨ (dotEnclosure w lo hi).status = 1 ∨
        (dotEnclosure w lo hi).status = 3) ∧
      ((dotEnclosure w lo hi).status = 3 ↔ validDot w lo hi = false) := by
  rw [dotEnclosure_eq]
  cases hv : validDot w lo hi
  · simp
  · simp only [ite_true, Bool.true_eq_false, iff_false]
    rcases dotCore_status w lo hi with h | h <;> simp [h]

/-- **The exact range.**  An accepted result comes from valid input, has finite ends, and its lower
end is at most `lowerEnd` and its upper end at least `upperEnd`. -/
theorem dotEnclosure_ends {w lo hi : Array Float} (hw : w.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (h : (dotEnclosure w lo hi).status = 0) :
    Valid w lo hi ∧ Finite (dotEnclosure w lo hi).lo.toBits ∧
      Finite (dotEnclosure w lo hi).hi.toBits ∧
      value (dotEnclosure w lo hi).lo.toBits ≤
        lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi) ∧
      upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi) ≤
        value (dotEnclosure w lo hi).hi.toBits := by
  rw [dotEnclosure_eq] at h ⊢
  by_cases hv : validDot w lo hi = true
  · rw [ite_eq_left hv] at h ⊢
    have hV := (validDot_iff hw hl hh).mp hv
    rw [lowerEnd_eq, upperEnd_eq]
    exact ⟨hV, dotCore_ends hV hw h⟩
  · rw [ite_eq_right hv] at h
    exact absurd h (by decide)

/-- **Soundness.**  An accepted result comes from valid input and contains `w ⬝ᵥ z` for every `z`
in the box of the input intervals. -/
theorem dotEnclosure_sound {w lo hi : Array Float} (hw : w.size < 2 ^ 64)
    (hl : lo.size < 2 ^ 64) (hh : hi.size < 2 ^ 64) (h : (dotEnclosure w lo hi).status = 0) :
    Valid w lo hi ∧ ∀ z ∈ Set.Icc (vec w.size lo) (vec w.size hi),
      Contains (dotEnclosure w lo hi) (vec w.size w ⬝ᵥ z) := by
  obtain ⟨hV, f1, f2, b1, b2⟩ := dotEnclosure_ends hw hl hh h
  exact ⟨hV, fun z hz => ⟨h, f1, f2, b1.trans (lowerEnd_le hz), (le_upperEnd hz).trans b2⟩⟩

/-- The empty input gives the point 0. -/
theorem dotEnclosure_empty : dotEnclosure #[] #[] #[] = ⟨0, 0.0, 0.0⟩ := by
  have h0 : (#[] : Array Float).size.toUInt64 = 0 := rfl
  have hl : ∀ {α : Type} (init : α) (f : UInt64 → α → α), LeanExe.loop 0 init f = init :=
    fun init _ => Nat.fold_zero _ init
  unfold dotEnclosure validDot
  simp only [h0, hl]
  rfl

end Library.Numerics.LinearAlgebra.Inflated
