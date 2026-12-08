module

public import Library.Numerics.Positivity.Spec
public import Library.Numerics.Positivity.Program
public import Library.Numerics.Trajectory.Proof

@[expose] public section

/-!
The soundness of the positivity check.  `rowI_eq` and `patchI_eq` equate the program's in-place
Horner rules with `Polynomial.hornerI` of a row's array and the trajectory checker's `evalI` of the
rows' intervals.  `patchI_encloses` encloses the field of a patch over a box of two intervals: each
row's interval from `Polynomial.hornerI_encloses` encloses the row's polynomial in `r`, so the
array of the rows' intervals encloses, in the sense of the trajectory checker's `PolyEncloses`, the
polynomial in `s` whose coefficients are those values, and `evalI_encloses` encloses its value.
The cells of `[0, h]` cover it by `exists_bracket`, from its first edge 0 and its last edge `h`,
whatever the rounding of the edges between.  `check_claim` proves a cell invariant at every step of
the loop by `LeanExe.Dialect.loop_induction`.
-/

namespace Library.Numerics.Positivity

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
  LeanExe.Dialect
open Library.Numerics.Trajectory (PolyEncloses evalI evalI_encloses ofNat_toNat poly_coeff
  allFinite_iff add_hi_finite)

set_option exponentiation.threshold 4096

/-! ### The field of a patch over a box -/

/-- Row `i` of patch `k` as an array: the coefficients of `r^0, …, r^(ny-1)` that multiply `s^i`.
The program reads them in place. -/
def row (c : Array Float) (nx ny k i : UInt64) : Array Float :=
  LeanExe.build ny fun j => c[(k * (nx * ny) + i * ny + j).toNat]!

theorem toNat_sub_one' {n : UInt64} (h : 0 < n.toNat) : (n - 1).toNat = n.toNat - 1 := by
  have := toNat_sub_one (N := n.toNat) n.toNat_lt h
  rwa [show (n.toNat).toUInt64 = n by simp] at this

theorem toNat_sub_two' {n : UInt64} {m : ℕ} (h : m + 2 ≤ n.toNat) :
    (n - 2 - UInt64.ofNat m).toNat = n.toNat - 2 - m := by
  have := toNat_sub_two (N := n.toNat) (k := m) n.toNat_lt h
  rwa [show (n.toNat).toUInt64 = n by simp] at this

/-- The program's in-place Horner rule over a row is `Polynomial.hornerI` of the row's array. -/
theorem rowI_eq (c : Array Float) (nx ny k i : UInt64) (R : Interval) :
    rowI c (k * (nx * ny) + i * ny) ny R = hornerI (row c nx ny k i) R := by
  have hs : (row c nx ny k i).size.toUInt64 = ny := by
    unfold row; rw [build_size]; simp
  have hget : ∀ j : UInt64, j.toNat < ny.toNat →
      (row c nx ny k i)[j.toNat]! = c[(k * (nx * ny) + i * ny + j).toNat]! := fun j hj => by
    unfold row; rw [build_get hj, UInt64.ofNat_toNat]
  unfold rowI hornerI
  dsimp only
  rw [hs]
  by_cases hR : (R.status == 0) = true
  · simp only [hR, ite_true]
    by_cases hn : (ny == 0) = true
    · simp only [hn, ite_true]
    · simp only [hn, ite_false, Bool.false_eq_true]
      have hn' : 0 < ny.toNat := by
        rcases Nat.eq_zero_or_pos ny.toNat with h | h
        · exact absurd (by rw [beq_iff_eq, ← UInt64.toNat_inj, h]; rfl) hn
        · exact h
      rw [hget (ny - 1) (by rw [toNat_sub_one' hn']; omega)]
      apply loop_congr
      intro m hm p
      rw [toNat_sub_one' hn'] at hm
      rw [hget _ (by rw [toNat_sub_two' (by omega)]; omega)]
  · simp only [hR, ite_false, Bool.false_eq_true]

/-- The program's patch interval is the trajectory checker's `evalI` over the array of the rows'
intervals from `Polynomial.hornerI`. -/
theorem patchI_eq (c : Array Float) (nx ny k : UInt64) (S R : Interval) :
    patchI c nx ny k S R = evalI (LeanExe.build nx fun i => hornerI (row c nx ny k i) R) S := by
  have hs : (LeanExe.build nx fun i => hornerI (row c nx ny k i) R).size.toUInt64 = nx := by
    rw [build_size]; simp
  have hget : ∀ j : UInt64, j.toNat < nx.toNat →
      (LeanExe.build nx fun i => hornerI (row c nx ny k i) R)[j.toNat]! =
        rowI c (k * (nx * ny) + j * ny) ny R := fun j hj => by
    rw [build_get hj, UInt64.ofNat_toNat, rowI_eq]
  unfold patchI evalI
  dsimp only
  rw [hs]
  by_cases hn : (nx == 0) = true
  · simp only [hn, ite_true]
  · simp only [hn, ite_false, Bool.false_eq_true]
    have hn' : 0 < nx.toNat := by
      rcases Nat.eq_zero_or_pos nx.toNat with h | h
      · exact absurd (by rw [beq_iff_eq, ← UInt64.toNat_inj, h]; rfl) hn
      · exact h
    rw [hget (nx - 1) (by rw [toNat_sub_one' hn']; omega)]
    apply loop_congr
    intro m hm acc
    rw [toNat_sub_one' hn'] at hm
    rw [hget _ (by rw [toNat_sub_two' (by omega)]; omega)]

/-- The row's polynomial in `r` is the inner sum of the patch's field. -/
theorem row_eval (c : Array Float) (nx ny k i : UInt64)
    (hidx : ∀ j < ny.toNat, (k * (nx * ny) + i * ny + UInt64.ofNat j).toNat =
      k.toNat * (nx.toNat * ny.toNat) + i.toNat * ny.toNat + j) (r : ℝ) :
    (poly (row c nx ny k i)).eval r = ∑ j ∈ Finset.range ny.toNat,
      value c[k.toNat * (nx.toNat * ny.toNat) + i.toNat * ny.toNat + j]!.toBits * r ^ j := by
  unfold row
  rw [poly_eval, build_size]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [Library.Numerics.Polynomial.coeffs]
  rw [build_get hj', hidx j hj']

/-- **The field of a patch over a box.**  For a patch whose indices do not wrap, `patchI`
encloses the field at every point that the two intervals enclose.  `hidx` states that each
coefficient index of the patch, computed in 64-bit words, equals its natural value, which holds when
`(k + 1) nx ny < 2^64`.  `index_toNat` proves it for every patch of an array below `2^29`
elements. -/
theorem patchI_encloses (c : Array Float) (nx ny k : UInt64) (hnx : nx.toNat < 2 ^ 32)
    (hny : ny.toNat < 2 ^ 32)
    (hidx : ∀ i < nx.toNat, ∀ j < ny.toNat,
      (k * (nx * ny) + UInt64.ofNat i * ny + UInt64.ofNat j).toNat =
        k.toNat * (nx.toNat * ny.toNat) + i * ny.toNat + j)
    {S R : Interval} {s r : ℝ} (hS : Encloses S s) (hR : Encloses R r) :
    Encloses (patchI c nx ny k S R) (patchVal c nx.toNat ny.toNat k.toNat s r) := by
  rw [patchI_eq]
  set q : ℕ → ℝ := fun i => ∑ j ∈ Finset.range ny.toNat,
    value c[k.toNat * (nx.toNat * ny.toNat) + i * ny.toNat + j]!.toBits * r ^ j with hq
  set P : Polynomial ℝ := ∑ i ∈ Finset.range nx.toNat, Polynomial.C (q i) * Polynomial.X ^ i
    with hP
  have hcoeff : ∀ i, P.coeff i = if i < nx.toNat then q i else 0 := fun i => by
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hA : PolyEncloses (LeanExe.build nx fun i => hornerI (row c nx ny k i) R) P := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [build_size] at hi
      rw [build_get hi, hcoeff, ite_eq_left hi]
      have hiw : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      have he := hornerI_encloses (row c nx ny k (UInt64.ofNat i)) R
        (by unfold row; rw [build_size]; omega) hR
      rwa [row_eval c nx ny k (UInt64.ofNat i)
        (fun j hj => by rw [hidx i hi j hj, hiw]), hiw] at he
    · rw [build_size] at hi
      rw [hcoeff, ite_eq_right (by omega)]
  have he := evalI_encloses hA (by rw [build_size]; omega) hS
  have hv : P.eval s = patchVal c nx.toNat ny.toNat k.toNat s r := by
    rw [hP, Polynomial.eval_finsetSum]
    unfold patchVal
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hv]
  exact he

/-! ### The cells -/

theorem edge_zero (h : Float) (K : UInt64) : value (edge h K 0).toBits = 0 := by
  unfold edge
  simp only [beq_self_eq_true, ite_true]
  exact zero_lit_value.2

theorem edge_last (h : Float) {K : UInt64} (hK : K ≠ 0) : edge h K K = h := by
  unfold edge
  have : (K == 0) = false := by simpa using hK
  simp [this]

/-- Some cell of `N` holds `τ` when the first end lies at or below it and the last at or above
it, whatever the ends between. -/
theorem exists_bracket {f : ℕ → ℝ} {τ : ℝ} {N : ℕ} (hN : 0 < N) (h0 : f 0 ≤ τ) (hN' : τ ≤ f N) :
    ∃ e < N, f e ≤ τ ∧ τ ≤ f (e + 1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : f N ≤ τ
    · exact ⟨N, by omega, h, hN'⟩
    · rcases Nat.eq_zero_or_pos N with rfl | hpos
      · exact absurd h0 h
      · obtain ⟨e, he, h1, h2⟩ := ih hpos (le_of_lt (not_le.mp h))
        exact ⟨e, by omega, h1, h2⟩

/-- The cells of `K` cover `[0, h]`. -/
theorem cell_of_mem {h : Float} {K : UInt64} (hK : 0 < K.toNat) {s : ℝ}
    (hs : s ∈ Icc 0 (value h.toBits)) :
    ∃ a < K.toNat, value (edge h K (UInt64.ofNat a)).toBits ≤ s ∧
      s ≤ value (edge h K (UInt64.ofNat a + 1)).toBits := by
  have hK0 : K ≠ 0 := fun h0 => by rw [h0] at hK; simp at hK
  have h0 : value (edge h K (UInt64.ofNat 0)).toBits ≤ s := by
    rw [show UInt64.ofNat 0 = 0 from rfl, edge_zero]
    exact hs.1
  have hN : s ≤ value (edge h K (UInt64.ofNat K.toNat)).toBits := by
    rw [UInt64.ofNat_toNat, edge_last h hK0]
    exact hs.2
  obtain ⟨a, ha, h1, h2⟩ :=
    exists_bracket (f := fun e => value (edge h K (UInt64.ofNat e)).toBits) hK h0 hN
  refine ⟨a, ha, h1, ?_⟩
  simpa [UInt64.ofNat_add] using h2

/-- Every real between the values of the ends is enclosed by the cell's interval. -/
theorem encloses_make {lo hi : Float} {x : ℝ}
    (hx : x ∈ Icc (value lo.toBits) (value hi.toBits)) : Encloses (make lo hi) x := fun h =>
  (make_sound h).2.2.2 x hx.1 hx.2

theorem encloses_point (x : Float) : Encloses (point x) (value x.toBits) := fun h =>
  (point_sound h).2

/-! ### Floats -/

theorem maxFloat_bits : maxFloat.toBits = 0x7FEFFFFFFFFFFFFF := by decide +kernel

/-- Every finite double lies at or below the largest finite double. -/
theorem le_maxFloat {x : Float} (hx : Finite x.toBits) :
    value x.toBits ≤ value maxFloat.toBits := by
  have ha := Library.Numerics.Trajectory.absBits_of_finite hx
  have hm : value maxFloat.toBits = value (0x7FEFFFFFFFFFFFFF : UInt64) := by rw [maxFloat_bits]
  have hmax : 0 ≤ value maxFloat.toBits := by
    rw [hm]; exact LeanExe.ProofKit.F64RoundNearest.value_nonneg_of_lt _ (by decide)
  by_cases hs : x.toBits.toNat < 2 ^ 63
  · have ht : (absBits x.toBits).toNat = x.toBits.toNat := by
      rw [show absBits x.toBits = LeanExe.ProofKit.F64Order.absBits x.toBits from rfl,
        LeanExe.ProofKit.F64Order.absBits_toNat]
      exact Nat.mod_eq_of_lt hs
    have hlt : x.toBits.toNat < 0x7FF0000000000000 := by
      rw [← ht]; exact UInt64.lt_iff_toNat_lt.mp ha
    rw [hm]
    exact (LeanExe.ProofKit.F64PositiveOrder.value_le_iff hs (by decide)).mpr (by
      have hc : (0x7FEFFFFFFFFFFFFF : UInt64).toNat = 0x7FEFFFFFFFFFFFFF := by decide
      omega)
  · have hsg : Wasm.IEEE64.sign x.toBits = true := by
      simpa only [Wasm.IEEE64.sign, decide_eq_true_eq, not_lt] using hs
    have : value x.toBits ≤ 0 := by
      simp only [value, Wasm.IEEE64.scaledValue, hsg, ite_true]
      have : (0 : ℝ) ≤ ((Wasm.IEEE64.scaledMagnitude x.toBits : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith
    linarith

theorem maxFloat_finite : Finite maxFloat.toBits := by
  rw [maxFloat_bits]; unfold CodeLib.IEEE64.Finite; decide +kernel

/-! ### Indices -/

/-- The coefficient indices of a patch do not wrap. -/
theorem index_toNat (c : Array Float) (nx ny k : UInt64) (hnx : nx.toNat ≤ 2 ^ 16)
    (hny : ny.toNat ≤ 2 ^ 16) (hcs : c.size < 2 ^ 29) (hk : k.toNat < patches c nx ny) :
    ∀ i < nx.toNat, ∀ j < ny.toNat,
      (k * (nx * ny) + UInt64.ofNat i * ny + UInt64.ofNat j).toNat =
        k.toNat * (nx.toNat * ny.toNat) + i * ny.toNat + j := by
  intro i hi j hj
  have hN : nx.toNat * ny.toNat ≤ 2 ^ 32 := by
    calc nx.toNat * ny.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hnx hny
      _ = 2 ^ 32 := by norm_num
  have hk1 : (k.toNat + 1) * (nx.toNat * ny.toNat) ≤ c.size :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)).trans (Nat.div_mul_le_self _ _)
  have hij : i * ny.toNat + j < nx.toNat * ny.toNat := by
    calc i * ny.toNat + j < i * ny.toNat + ny.toNat := by omega
      _ = (i + 1) * ny.toNat := by ring
      _ ≤ nx.toNat * ny.toNat := Nat.mul_le_mul_right _ hi
  have hsum : k.toNat * (nx.toNat * ny.toNat) + i * ny.toNat + j < 2 ^ 29 := by
    have : k.toNat * (nx.toNat * ny.toNat) + nx.toNat * ny.toNat =
        (k.toNat + 1) * (nx.toNat * ny.toNat) := by ring
    omega
  have hiN : i * ny.toNat ≤ k.toNat * (nx.toNat * ny.toNat) + i * ny.toNat := Nat.le_add_left _ _
  have hkN : k.toNat * (nx.toNat * ny.toNat) ≤ k.toNat * (nx.toNat * ny.toNat) + i * ny.toNat :=
    Nat.le_add_right _ _
  have hm : (nx * ny).toNat = nx.toNat * ny.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : (k * (nx * ny)).toNat = k.toNat * (nx.toNat * ny.toNat) := by
    rw [UInt64.toNat_mul, hm]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (UInt64.ofNat i * ny).toNat = i * ny.toNat := by
    rw [UInt64.toNat_mul, ofNat_toNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_add, h1, h2, ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (by omega : k.toNat * (nx.toNat * ny.toNat) + i * ny.toNat < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

/-- The flat index `k K² + a K + b` of cell `(a, b)` of patch `k`. -/
theorem decode {K k a b : ℕ} (hK : 0 < K) (ha : a < K) (hb : b < K) :
    (k * (K * K) + a * K + b) / (K * K) = k ∧ (k * (K * K) + a * K + b) / K % K = a ∧
      (k * (K * K) + a * K + b) % K = b := by
  have h1 : a * K + b < K * K := by
    calc a * K + b < a * K + K := by omega
      _ = (a + 1) * K := by ring
      _ ≤ K * K := Nat.mul_le_mul_right _ ha
  have e1 : k * (K * K) + a * K + b = K * (k * K + a) + b := by ring
  have e2 : k * (K * K) + a * K + b = K * K * k + (a * K + b) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h1, add_zero]
  · rw [e1, Nat.mul_add_div hK, Nat.div_eq_of_lt hb, add_zero, Nat.add_mod, Nat.mul_mod_left,
      zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  · rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-! ### The loop over the cells -/

/-- The field on cell `(a, b)` of patch `k` lies at or above `L`. -/
def CellOK (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (L : Float)
    (k a b : ℕ) : Prop :=
  ∀ s ∈ Icc (value (edge hx K (UInt64.ofNat a)).toBits)
      (value (edge hx K (UInt64.ofNat a + 1)).toBits),
    ∀ r ∈ Icc (value (edge hy K (UInt64.ofNat b)).toBits)
      (value (edge hy K (UInt64.ofNat b + 1)).toBits),
      value L.toBits ≤ patchVal c nx.toNat ny.toNat k s r

/-- A point `(s, r)` of patch `k` at which the field lies below `δ`. -/
def Witness (c : Array Float) (nx ny : UInt64) (hx hy δ : Float) (w : UInt64 × Float × Float) :
    Prop :=
  w.1.toNat < patches c nx ny ∧ Finite w.2.1.toBits ∧ Finite w.2.2.toBits ∧
    value w.2.1.toBits ∈ Icc 0 (value hx.toBits) ∧ value w.2.2.toBits ∈ Icc 0 (value hy.toBits) ∧
    patchVal c nx.toNat ny.toNat w.1.toNat (value w.2.1.toBits) (value w.2.2.toBits) <
      value δ.toBits

/-- The state `(status, L, k, s, r)` after `j` cells.  The status is 0, 2, or 3, and `L` is finite
and at least `δ`.  With status 0, the field on each of the first `j` cells lies at or above `L`.
With status 3, `(k, s, r)` is a witness. -/
def LoopInv (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float) (j : ℕ)
    (st : UInt64 × Float × UInt64 × Float × Float) : Prop :=
  (st.1 = 0 ∨ st.1 = 2 ∨ st.1 = 3) ∧ Finite st.2.1.toBits ∧
    value δ.toBits ≤ value st.2.1.toBits ∧
    (st.1 = 0 → ∀ idx < j, CellOK c nx ny hx hy K st.2.1 (idx / (K.toNat * K.toNat))
      (idx / K.toNat % K.toNat) (idx % K.toNat)) ∧
    (st.1 = 3 → Witness c nx ny hx hy δ st.2.2)

theorem loopInv_zero (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float)
    (hδ : Finite δ.toBits) :
    LoopInv c nx ny hx hy K δ 0 ((0 : UInt64), maxFloat, (0 : UInt64), 0.0, 0.0) :=
  ⟨Or.inl rfl, maxFloat_finite, le_maxFloat hδ, fun _ idx h => absurd h (Nat.not_lt_zero _),
    fun h => by simp at h⟩

theorem loopInv_step (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float)
    (hV : Valid c nx ny hx hy K δ) (hcs : c.size < 2 ^ 29) (j : ℕ)
    (hj : j < patches c nx ny * (K.toNat * K.toNat))
    (st : UInt64 × Float × UInt64 × Float × Float) (hst : LoopInv c nx ny hx hy K δ j st) :
    LoopInv c nx ny hx hy K δ (j + 1) (cellStep c nx ny hx hy K δ (UInt64.ofNat j) st) := by
  obtain ⟨hnx, hnx16, hny, hny16, -, -, -, hhxf, hhx, hhyf, hhy, hK, hK16, hδ⟩ := hV
  obtain ⟨hs, hL, hδL, h0, h3⟩ := hst
  have hKK : K.toNat * K.toNat ≤ 2 ^ 32 := by
    calc K.toNat * K.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hK16 hK16
      _ = 2 ^ 32 := by norm_num
  have hS : patches c nx ny ≤ c.size := Nat.div_le_self _ _
  have hj64 : j < 2 ^ 64 := by
    have := Nat.mul_le_mul hS hKK
    omega
  have hjt : (UInt64.ofNat j).toNat = j := ofNat_toNat hj64
  have hKt : (K * K).toNat = K.toNat * K.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have hkt : (UInt64.ofNat j / (K * K)).toNat = j / (K.toNat * K.toNat) := by
    rw [UInt64.toNat_div, hjt, hKt]
  have hat : (UInt64.ofNat j / K % K).toNat = j / K.toNat % K.toNat := by
    rw [UInt64.toNat_mod, UInt64.toNat_div, hjt]
  have hbt : (UInt64.ofNat j % K).toNat = j % K.toNat := by
    rw [UInt64.toNat_mod, hjt]
  have hkS : j / (K.toNat * K.toNat) < patches c nx ny :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr hj
  have hidx := index_toNat c nx ny (UInt64.ofNat j / (K * K)) hnx16 hny16 hcs (by rw [hkt]; exact hkS)
  have h32x : nx.toNat < 2 ^ 32 := by omega
  have h32y : ny.toNat < 2 ^ 32 := by omega
  unfold cellStep
  by_cases h3' : st.1 = 3
  · rw [ite_eq_left (by simp [h3'])]
    exact ⟨hs, hL, hδL, fun h => absurd (h3'.symm.trans h) (by decide), h3⟩
  rw [ite_eq_right (by simpa using h3')]
  dsimp only
  set k := UInt64.ofNat j / (K * K) with hkdef
  set a := UInt64.ofNat j / K % K with hadef
  set b := UInt64.ofNat j % K with hbdef
  set P := patchI c nx ny k (make (edge hx K a) (edge hx K (a + 1)))
    (make (edge hy K b) (edge hy K (b + 1))) with hP
  set s := edge hx K a with hsdef
  set r := edge hy K b with hrdef
  set Q := patchI c nx ny k (point s) (point r) with hQ
  by_cases hc : (P.status == 0 && finite P.lo && decide (δ ≤ P.lo)) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hP0, hPf⟩, hδP⟩ := hc
    have hPf' := Library.Numerics.Trajectory.finite_of_absBits hPf
    have hδP' := (le_iff_value hδ hPf').mp hδP
    obtain ⟨hmf, hmv⟩ := fmin_value hL hPf'
    refine ⟨hs, hmf, by rw [hmv]; exact le_min hδL hδP', fun h0' idx hidx' => ?_,
      fun h => absurd h h3'⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx' with hlt | heq
    · intro s' hs' r' hr'
      have := h0 h0' idx hlt s' hs' r' hr'
      rw [hmv]
      exact (min_le_left _ _).trans this
    · subst heq
      intro s' hs' r' hr'
      have hsa : UInt64.ofNat (idx / K.toNat % K.toNat) = a := by
        rw [← hat, UInt64.ofNat_toNat]
      have hrb : UInt64.ofNat (idx % K.toNat) = b := by
        rw [← hbt, UInt64.ofNat_toNat]
      rw [hsa] at hs'
      rw [hrb] at hr'
      have he := patchI_encloses c nx ny k h32x h32y hidx (encloses_make hs') (encloses_make hr')
      rw [← hP, hkt] at he
      obtain ⟨-, -, -, hle, -⟩ := he hP0
      rw [hmv]
      exact (min_le_right _ _).trans hle
  · rw [ite_eq_right hc]
    by_cases hq : (Q.status == 0 && decide (Q.hi < δ) && finite s && finite r &&
        decide (0.0 ≤ s) && decide (s ≤ hx) && decide (0.0 ≤ r) && decide (r ≤ hy)) = true
    · rw [ite_eq_left hq]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      obtain ⟨⟨⟨⟨⟨⟨⟨hQ0, hQδ⟩, hsf⟩, hrf⟩, h0s⟩, hshx⟩, h0r⟩, hrhy⟩ := hq
      have hsf' := Library.Numerics.Trajectory.finite_of_absBits hsf
      have hrf' := Library.Numerics.Trajectory.finite_of_absBits hrf
      have he := patchI_encloses c nx ny k h32x h32y hidx (encloses_point s) (encloses_point r)
      rw [← hQ] at he
      obtain ⟨-, -, hQhf, -, hle⟩ := he hQ0
      have hlt := (lt_iff_value hQhf hδ).mp hQδ
      refine ⟨Or.inr (Or.inr rfl), hL, hδL, fun h => by simp at h, fun _ => ?_⟩
      refine ⟨by rw [hkt]; exact hkS, hsf', hrf', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · have := (le_iff_value zero_lit_value.1 hsf').mp h0s
        rwa [zero_lit_value.2] at this
      · exact (le_iff_value hsf' hhxf).mp hshx
      · have := (le_iff_value zero_lit_value.1 hrf').mp h0r
        rwa [zero_lit_value.2] at this
      · exact (le_iff_value hrf' hhyf).mp hrhy
      · exact lt_of_le_of_lt hle hlt
    · rw [ite_eq_right hq]
      exact ⟨Or.inr (Or.inl rfl), hL, hδL, fun h => by simp at h, fun h => by simp at h⟩

/-! ### The input test and the check -/

/-- The program's input test is `Valid`. -/
theorem valid_iff (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float)
    (hcs : c.size < 2 ^ 64) :
    valid c nx ny hx hy K δ = true ↔ Valid c nx ny hx hy K δ := by
  have hne : ∀ x : UInt64, (x != 0) = true ↔ 0 < x.toNat := fun x => by
    rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  have hle : ∀ x : UInt64, x ≤ 65536 ↔ x.toNat ≤ 2 ^ 16 := fun x => by
    rw [UInt64.le_iff_toNat_le]; rfl
  have hm : nx.toNat ≤ 2 ^ 16 → ny.toNat ≤ 2 ^ 16 →
      ((c.size.toUInt64 % (nx * ny) == 0) = true ↔ c.size % (nx.toNat * ny.toNat) = 0) :=
    fun h1 h2 => by
      have hN : nx.toNat * ny.toNat < 2 ^ 64 :=
        lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by norm_num)
      rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero, UInt64.toNat_mod, size_toNat hcs,
        UInt64.toNat_mul, Nat.mod_eq_of_lt hN]
  unfold valid Valid
  simp only [Bool.and_eq_true, hne, size_toNat hcs, allFinite_iff c hcs, decide_eq_true_eq, hle]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
    have f8 := Library.Numerics.Trajectory.finite_of_absBits h8
    have f10 := Library.Numerics.Trajectory.finite_of_absBits h10
    exact ⟨h1, h2, h3, h4, h5, (hm h2 h4).mp h6, h7, f8,
      (Library.Numerics.Trajectory.zero_lt_iff_value f8).mp h9, f10,
      (Library.Numerics.Trajectory.zero_lt_iff_value f10).mp h11, h12, h13,
      Library.Numerics.Trajectory.finite_of_absBits h14⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, (hm h2 h4).mpr h6⟩, h7⟩,
      Library.Numerics.Trajectory.absBits_of_finite h8⟩,
      (Library.Numerics.Trajectory.zero_lt_iff_value h8).mpr h9⟩,
      Library.Numerics.Trajectory.absBits_of_finite h10⟩,
      (Library.Numerics.Trajectory.zero_lt_iff_value h10).mpr h11⟩, h12⟩, h13⟩,
      Library.Numerics.Trajectory.absBits_of_finite h14⟩

/-- **The check meets its claim.**  For coefficient arrays that fit in memory, `check` returns a
result that meets `CheckClaim`. -/
theorem check_claim (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float)
    (hcs : c.size < 2 ^ 29) :
    CheckClaim c nx ny hx hy K δ (check c nx ny hx hy K δ) := by
  by_cases hv : valid c nx ny hx hy K δ = true
  · have hV := (valid_iff c nx ny hx hy K δ (by omega)).mp hv
    obtain ⟨-, hnx16, -, hny16, -, -, -, -, -, -, -, hK, hK16, hδ⟩ := id hV
    have hN : (nx * ny).toNat = nx.toNat * ny.toNat := by
      rw [UInt64.toNat_mul]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul hnx16 hny16) (by norm_num))
    have hKK : K.toNat * K.toNat ≤ 2 ^ 32 := by
      calc K.toNat * K.toNat ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hK16 hK16
        _ = 2 ^ 32 := by norm_num
    have hKt : (K * K).toNat = K.toNat * K.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
    have hS : (c.size.toUInt64 / (nx * ny)).toNat = patches c nx ny := by
      rw [UInt64.toNat_div, size_toNat (by omega), hN]; rfl
    have hPc : patches c nx ny ≤ c.size := Nat.div_le_self _ _
    have hn : (c.size.toUInt64 / (nx * ny) * (K * K)).toNat =
        patches c nx ny * (K.toNat * K.toNat) := by
      rw [UInt64.toNat_mul, hS, hKt]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul hPc hKK) (by
        calc c.size * 2 ^ 32 < 2 ^ 29 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hcs (by norm_num)
          _ ≤ 2 ^ 64 := by norm_num))
    have key := loop_induction (n := c.size.toUInt64 / (nx * ny) * (K * K))
      (init := ((0 : UInt64), maxFloat, (0 : UInt64), 0.0, 0.0))
      (f := fun idx st => cellStep c nx ny hx hy K δ idx st)
      (LoopInv c nx ny hx hy K δ) (loopInv_zero c nx ny hx hy K δ hδ)
      (fun j st hj hst => loopInv_step c nx ny hx hy K δ hV hcs j (by rw [hn] at hj; exact hj)
        st hst)
    rw [hn] at key
    unfold check
    rw [ite_eq_left hv]
    obtain ⟨hs, hL, hδL, h0, h3⟩ := key
    refine ⟨?_, ⟨fun h1 => ?_, fun hn' => absurd hV hn'⟩, fun h0' => ⟨hL, hδL, ?_⟩, h3⟩
    · rcases hs with hs | hs | hs
      · exact Or.inl hs
      · exact Or.inr (Or.inr (Or.inl hs))
      · exact Or.inr (Or.inr (Or.inr hs))
    · rcases hs with hs | hs | hs <;> rw [hs] at h1 <;> simp at h1
    · intro k hk s hs' r hr'
      obtain ⟨a, ha, hs1, hs2⟩ := cell_of_mem hK hs'
      obtain ⟨b, hb, hr1, hr2⟩ := cell_of_mem hK hr'
      have hab : a * K.toNat + b < K.toNat * K.toNat := by
        calc a * K.toNat + b < a * K.toNat + K.toNat := by omega
          _ = (a + 1) * K.toNat := by ring
          _ ≤ K.toNat * K.toNat := Nat.mul_le_mul_right _ ha
      have hidx : k * (K.toNat * K.toNat) + a * K.toNat + b <
          patches c nx ny * (K.toNat * K.toNat) := by
        calc k * (K.toNat * K.toNat) + a * K.toNat + b
            < k * (K.toNat * K.toNat) + K.toNat * K.toNat := by omega
          _ = (k + 1) * (K.toNat * K.toNat) := by ring
          _ ≤ patches c nx ny * (K.toNat * K.toNat) := Nat.mul_le_mul_right _ hk
      have hc := h0 h0' _ hidx
      obtain ⟨d1, d2, d3⟩ := decode (k := k) hK ha hb
      rw [d1, d2, d3] at hc
      exact hc s ⟨hs1, hs2⟩ r ⟨hr1, hr2⟩
  · unfold check
    rw [ite_eq_right hv]
    exact ⟨Or.inr (Or.inl rfl), ⟨fun _ hV => hv ((valid_iff c nx ny hx hy K δ (by omega)).mpr hV),
      fun _ => rfl⟩, fun h => by simp at h, fun h => by simp at h⟩

end Library.Numerics.Positivity
