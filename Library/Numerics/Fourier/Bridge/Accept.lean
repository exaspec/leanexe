module

public import Library.Numerics.Fourier.Bridge.Proof
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
Acceptance of the bridge's program on valid input of moderate magnitude, and its relation
`BridgeSpec`.  `div_point_bounded` adds to the interval library's `mul_bounded` and `add_bounded`
the quotient of a bounded interval by a point at least 1, from `F64DivBounds.div_real_mixed`; the
lemmas `mul_pow2`, `add_pow2`, and `div_pow2` restate the three for bounds that are powers of two.
`massI_fine` bounds the mass loop over the `n` floats of the input by
`(1 + n/2^50)(Σ_(i<n) |xᵢ| + n/2^1072)`, with the consequence `2 Σ |xᵢ| + 1` in `massI_bounded`.
With a mass of at most `2^500` and `L`, `M₂`, `η` at most `2^100`, the radius stays below `2^514`,
each widened entry below `2^516`, and every interval of the program is accepted.
-/

namespace Library.Numerics.Fourier.Bridge

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded point_bounded add_bounded mul_bounded neighbor_bound
  mulB_le rho rho_le one_le_rho abs_min4 abs_max4)
open Library.Numerics.Polynomial.Rounding (u η u_eq η_eq u_nonneg η_nonneg)
open Library.Numerics.Interval.Cells (size_word idx)
open Library.Numerics.Fourier.Fft (levels fftWith fft abs_value abs_finite_iff)
open LeanExe.Dialect LeanExe.ProofKit

set_option exponentiation.threshold 4096

/-! ### Bounded steps -/

/-- The quotient of a bounded interval by a point at least 1 is accepted and bounded when the
rounded corner quotients stay below `2^900`. -/
theorem div_point_bounded {X : Interval} {W : ℝ} (hX : Bounded X W) {d : Float}
    (fd : Finite d.toBits) (hd : 1 ≤ value d.toBits)
    (h : (1 + u) * (W / value d.toBits) + η < 2 ^ 900) :
    Bounded (div X (point d))
      (((1 + u) * (W / value d.toBits) + η) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
  obtain ⟨sX, fXl, fXh, bXl, bXh⟩ := hX
  have hW : 0 ≤ W := (abs_nonneg _).trans bXl
  have hu := u_nonneg
  have hη := η_nonneg
  have hd0 : value d.toBits ≠ 0 := by intro h0; rw [h0] at hd; norm_num at hd
  have hmag : Wasm.IEEE64.scaledMagnitude d.toBits ≠ 0 := by
    intro h0
    apply hd0
    simp only [value, Wasm.IEEE64.scaledValue, h0]
    split <;> simp
  have hdp : 0 < value d.toBits := by linarith
  have hWd : 0 ≤ W / value d.toBits := div_nonneg hW hdp.le
  have corner : ∀ p : Float, Finite p.toBits → |value p.toBits| ≤ W →
      Finite (Wasm.IEEE64.div p.toBits d.toBits) ∧
        (∀ up, Finite (F64Outward.neighbor up (Wasm.IEEE64.div p.toBits d.toBits)) ∧
          |value (F64Outward.neighbor up (Wasm.IEEE64.div p.toBits d.toBits))| ≤
            ((1 + u) * (W / value d.toBits) + η) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
    intro p fp bp
    have hq : |value p.toBits / value d.toBits| ≤ W / value d.toBits := by
      rw [abs_div, abs_of_pos hdp]
      exact div_le_div_of_nonneg_right bp hdp.le
    have hW9 : W / value d.toBits < 2 ^ 1022 := by
      have : W / value d.toBits ≤ (1 + u) * (W / value d.toBits) + η := by nlinarith
      linarith [show (2 : ℝ) ^ 900 < 2 ^ 1022 by norm_num]
    obtain ⟨fm, em⟩ := F64DivBounds.div_real_mixed _ _ fp fd hmag (hq.trans_lt hW9)
    have hm : |value (Wasm.IEEE64.div p.toBits d.toBits)| ≤
        (1 + u) * (W / value d.toBits) + η := by
      have := abs_sub_abs_le_abs_sub (value (Wasm.IEEE64.div p.toBits d.toBits))
        (value p.toBits / value d.toBits)
      have := mul_le_mul_of_nonneg_left hq hu
      simp only [u, η] at *
      linarith
    exact ⟨fm, fun up => neighbor_bound up fm hm h⟩
  have c1 := corner X.lo fXl bXl
  have c2 := corner X.hi fXh bXh
  have hpt : point d = ⟨0, d, d⟩ := point_eq_of fd
  have hcore : (divCore X (point d)).status = 0 := by
    rw [divCore_status, hpt]
    refine ⟨sX, rfl, fXl, fXh, fd, fd, hd0, hd0, ?_⟩
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    have t1 := And.intro c1.1 (And.intro (c1.2 false).1 (c1.2 true).1)
    have t2 := And.intro c2.1 (And.intro (c2.2 false).1 (c2.2 true).1)
    exact ⟨⟨t1, t1⟩, ⟨t2, t2⟩⟩
  have hs : (div X (point d)).status = 0 := by
    rw [div_status]
    exact ⟨Or.inl (by rw [hpt]; show 0 < value d.toBits; linarith), hcore⟩
  rw [div_eq_divCore hs]
  obtain ⟨fl, fh, vl, vh⟩ := divCore_values hcore
  refine ⟨hcore, fl, fh, ?_, ?_⟩
  all_goals simp only [hpt] at vl vh ⊢
  · rw [vl]; exact abs_min4 (c1.2 false).2 (c1.2 false).2 (c2.2 false).2 (c2.2 false).2
  · rw [vh]; exact abs_max4 (c1.2 true).2 (c1.2 true).2 (c2.2 true).2 (c2.2 true).2

theorem point_pow2 {x : Float} (fx : Finite x.toBits) {a : ℕ} (h : |value x.toBits| ≤ 2 ^ a) :
    Bounded (point x) (2 ^ a) :=
  (point_bounded fx).mono h

theorem mul_pow2 {X Y : Interval} {a b : ℕ} (hX : Bounded X (2 ^ a)) (hY : Bounded Y (2 ^ b))
    (h : a + b ≤ 890) : Bounded (mul X Y) (2 ^ (a + b + 1)) := by
  have hab : (2 : ℝ) ^ a * 2 ^ b = 2 ^ (a + b) := (pow_add _ _ _).symm
  have h1 : (1 : ℝ) ≤ 2 ^ (a + b) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ (a + b) ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) h
  have key : (1 + u) * (2 ^ a * 2 ^ b) + η < 2 ^ 900 := by
    rw [hab, u_eq, η_eq]
    have : (1 + 1 / 2 ^ 53 : ℝ) * 2 ^ (a + b) ≤ (1 + 1 / 2 ^ 53) * 2 ^ 890 := by gcongr
    have : (1 + 1 / 2 ^ 53 : ℝ) * 2 ^ 890 + 1 / 2 ^ 1075 < 2 ^ 900 := by norm_num
    linarith
  refine (mul_bounded hX hY key).mono ((mulB_le (by positivity)).trans ?_)
  rw [hab, pow_succ 2 (a + b)]
  have := mul_le_mul_of_nonneg_right rho_le (show (0 : ℝ) ≤ 2 ^ (a + b) by positivity)
  have : (1 : ℝ) / 2 ^ 1073 ≤ 1 / 2 ^ 51 := by norm_num
  nlinarith

theorem add_pow2 {X Y : Interval} {a b c : ℕ} (hX : Bounded X (2 ^ a)) (hY : Bounded Y (2 ^ b))
    (ha : a ≤ c) (hb : b ≤ c) (h : c ≤ 890) : Bounded (add X Y) (2 ^ (c + 2)) := by
  have hac : (2 : ℝ) ^ a ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) ha
  have hbc : (2 : ℝ) ^ b ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hb
  have h1 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ c ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) h
  have hu : u = 1 / 2 ^ 53 := u_eq
  have key : (1 + u) * (2 ^ a + 2 ^ b) < 2 ^ 900 := by
    rw [hu]
    have : (1 + 1 / 2 ^ 53 : ℝ) * (2 ^ a + 2 ^ b) ≤ (1 + 1 / 2 ^ 53) * (2 * 2 ^ 890) := by
      gcongr; linarith
    have : (1 + 1 / 2 ^ 53 : ℝ) * (2 * 2 ^ 890) < 2 ^ 900 := by norm_num
    linarith
  refine (add_bounded hX hY key).mono ?_
  rw [hu, _root_.pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have e : (1 + 1 / 2 ^ 53 : ℝ) * (2 ^ a + 2 ^ b) * (1 + 1 / 2 ^ 52) ≤
      (1 + 1 / 2 ^ 53) * (2 * 2 ^ c) * (1 + 1 / 2 ^ 52) := by gcongr; linarith
  have : (1 + 1 / 2 ^ 53 : ℝ) * (2 * 2 ^ c) * (1 + 1 / 2 ^ 52) ≤ 3 * 2 ^ c := by nlinarith
  have : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by norm_num
  linarith

theorem div_pow2 {X : Interval} {a : ℕ} (hX : Bounded X (2 ^ a)) {d : Float}
    (fd : Finite d.toBits) (hd : 1 ≤ value d.toBits) (h : a ≤ 890) :
    Bounded (div X (point d)) (2 ^ (a + 1)) := by
  have h1 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ a ≤ 2 ^ 890 := pow_le_pow_right₀ (by norm_num) h
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hq : (2 : ℝ) ^ a / value d.toBits ≤ 2 ^ a := div_le_self (by positivity) hd
  have hq0 : 0 ≤ (2 : ℝ) ^ a / value d.toBits := div_nonneg (by positivity) (by linarith)
  have key : (1 + u) * (2 ^ a / value d.toBits) + η < 2 ^ 900 := by
    rw [hu, η_eq]
    have : (1 + 1 / 2 ^ 53 : ℝ) * (2 ^ a / value d.toBits) ≤ (1 + 1 / 2 ^ 53) * 2 ^ 890 := by
      gcongr; exact hq.trans h2
    have : (1 + 1 / 2 ^ 53 : ℝ) * 2 ^ 890 + 1 / 2 ^ 1075 < 2 ^ 900 := by norm_num
    linarith
  refine (div_point_bounded hX fd hd key).mono ?_
  rw [hu, η_eq, pow_succ 2 a]
  have : ((1 + 1 / 2 ^ 53 : ℝ) * (2 ^ a / value d.toBits) + 1 / 2 ^ 1075) * (1 + 1 / 2 ^ 52) ≤
      3 / 2 * 2 ^ a := by
    nlinarith
  have : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 := by norm_num
  linarith

/-! ### The mass -/

/-- For `n < 2^50` finite floats of mass at most `2^800`, the mass loop over the `n` floats is
bounded by `(1 + n/2^50)(Σ_(i<n) |xᵢ| + n/2^1072)`. -/
theorem massI_fine (xs : Array Float) (h : xs.size < 2 ^ 50) (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| ≤ 2 ^ 800) :
    Bounded (massI xs) ((1 + (xs.size : ℝ) / 2 ^ 50) *
      (∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| + xs.size / 2 ^ 1072)) := by
  have hS : ∀ k ≤ xs.size, ∑ i ∈ Finset.range k, |value xs[i]!.toBits| ≤ 2 ^ 800 := fun k hk =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk)
      fun _ _ _ => abs_nonneg _).trans hM
  unfold massI
  have key := loop_induction (n := xs.size.toUInt64) (init := point 0.0)
    (f := fun i acc => add acc (point (Float.abs xs[i.toNat]!)))
    (fun k acc => k ≤ xs.size → Bounded acc ((1 + k / 2 ^ 50) *
      (∑ i ∈ Finset.range k, |value xs[i]!.toBits| + k / 2 ^ 1072)))
    (fun _ => by
      have := point_bounded zero_lit_value.1
      rw [zero_lit_value.2, abs_zero] at this
      simpa using this)
    (fun k acc hk ih hk1 => by
      rw [size_word (by omega)] at hk
      have ihk := ih (by omega)
      have fx : Finite xs[k]!.toBits := by
        rw [getElem!_pos xs k hk]; exact hf _ (Array.getElem_mem hk)
      have hp := point_bounded ((abs_finite_iff _).mpr fx)
      rw [abs_value, abs_abs] at hp
      rw [idx (by omega)]
      set S := ∑ i ∈ Finset.range k, |value xs[i]!.toBits|
      set a := |value xs[k]!.toBits|
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have ha0 : 0 ≤ a := abs_nonneg _
      have hSa : S + a ≤ 2 ^ 800 := by
        have := hS (k + 1) (by omega)
        rwa [Finset.sum_range_succ] at this
      have hk50 : (k : ℝ) ≤ 2 ^ 50 := by exact_mod_cast (show k ≤ 2 ^ 50 by omega)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hu : u = 1 / 2 ^ 53 := u_eq
      have hc : (1 + (k : ℝ) / 2 ^ 50) ≤ 2 := by
        have : (k : ℝ) / 2 ^ 50 ≤ 1 := by rw [div_le_one (by positivity)]; exact hk50
        linarith
      have hQ : S + (k : ℝ) / 2 ^ 1072 ≤ 2 ^ 800 + 1 := by
        have : (k : ℝ) / 2 ^ 1072 ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ^ 50 ≤ 2 ^ 1072 by norm_num]
        linarith
      have hB : (1 + (k : ℝ) / 2 ^ 50) * (S + k / 2 ^ 1072) ≤ 2 * (2 ^ 800 + 1) := by
        have : 0 ≤ S + (k : ℝ) / 2 ^ 1072 := by positivity
        nlinarith
      have hcond : (1 + u) * ((1 + (k : ℝ) / 2 ^ 50) * (S + k / 2 ^ 1072) + a) < 2 ^ 900 := by
        rw [hu]
        have : a ≤ 2 ^ 800 := by linarith
        have : (1 + 1 / 2 ^ 53 : ℝ) * ((1 + (k : ℝ) / 2 ^ 50) * (S + k / 2 ^ 1072) + a) ≤
            (1 + 1 / 2 ^ 53) * (2 * (2 ^ 800 + 1) + 2 ^ 800) := by gcongr
        have : (1 + 1 / 2 ^ 53 : ℝ) * (2 * (2 ^ 800 + 1) + 2 ^ 800) < 2 ^ 900 := by norm_num
        linarith
      refine (add_bounded ihk hp hcond).mono ?_
      rw [Finset.sum_range_succ, hu]
      push_cast
      set c := 1 + (k : ℝ) / 2 ^ 50
      set Q := S + (k : ℝ) / 2 ^ 1072
      have hc1 : 1 ≤ c := by
        have : 0 ≤ (k : ℝ) / 2 ^ 50 := by positivity
        show 1 ≤ 1 + (k : ℝ) / 2 ^ 50
        linarith
      have hQ0 : 0 ≤ Q := by positivity
      have hr : (1 + 1 / 2 ^ 53 : ℝ) * (1 + 1 / 2 ^ 52) ≤ 1 + 1 / 2 ^ 51 := by norm_num
      have hcr : (1 + 1 / 2 ^ 51 : ℝ) * c ≤ 1 + ((k : ℝ) + 1) / 2 ^ 50 := by
        have : (k : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 51 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 : ℝ) ^ 101 = 2 ^ 50 * 2 ^ 51 := by norm_num
          rw [this]; nlinarith
        have e : (1 + 1 / 2 ^ 51 : ℝ) * c = 1 + (k : ℝ) / 2 ^ 50 + 1 / 2 ^ 51 + k / 2 ^ 101 := by
          simp only [c]; ring
        rw [e]
        have : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 51 = 1 / 2 ^ 50 := by norm_num
        have : ((k : ℝ) + 1) / 2 ^ 50 = k / 2 ^ 50 + 1 / 2 ^ 50 := by ring
        linarith
      have step1 : (1 + 1 / 2 ^ 53 : ℝ) * (c * Q + a) * (1 + 1 / 2 ^ 52) ≤
          (1 + 1 / 2 ^ 51) * (c * (Q + a)) := by
        have : c * Q + a ≤ c * (Q + a) := by nlinarith
        have h0 : 0 ≤ c * Q + a := by positivity
        calc (1 + 1 / 2 ^ 53 : ℝ) * (c * Q + a) * (1 + 1 / 2 ^ 52)
            = (1 + 1 / 2 ^ 53) * (1 + 1 / 2 ^ 52) * (c * Q + a) := by ring
          _ ≤ (1 + 1 / 2 ^ 51) * (c * Q + a) := by gcongr
          _ ≤ (1 + 1 / 2 ^ 51) * (c * (Q + a)) := by gcongr
      have step2 : (1 + 1 / 2 ^ 51 : ℝ) * (c * (Q + a)) ≤
          (1 + ((k : ℝ) + 1) / 2 ^ 50) * (Q + a) := by
        have : 0 ≤ Q + a := by positivity
        calc (1 + 1 / 2 ^ 51 : ℝ) * (c * (Q + a)) = ((1 + 1 / 2 ^ 51) * c) * (Q + a) := by ring
          _ ≤ _ := by gcongr
      have step3 : (1 + ((k : ℝ) + 1) / 2 ^ 50) * (Q + a) + 1 / 2 ^ 1074 ≤
          (1 + ((k : ℝ) + 1) / 2 ^ 50) * (S + a + ((k : ℝ) + 1) / 2 ^ 1072) := by
        have e : S + a + ((k : ℝ) + 1) / 2 ^ 1072 = Q + a + 1 / 2 ^ 1072 := by
          simp only [Q]; ring
        rw [e]
        have : (1 : ℝ) ≤ 1 + ((k : ℝ) + 1) / 2 ^ 50 := by
          have : 0 ≤ ((k : ℝ) + 1) / 2 ^ 50 := by positivity
          linarith
        have : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1072 := by norm_num
        nlinarith
      linarith)
  rw [size_word (by omega)] at key
  exact key le_rfl

theorem massI_bounded (xs : Array Float) (h : xs.size < 2 ^ 50) (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| ≤ 2 ^ 800) :
    Bounded (massI xs) (2 * ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| + 1) := by
  refine (massI_fine xs h hf hM).mono ?_
  set S := ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hn : (xs.size : ℝ) ≤ 2 ^ 50 := by exact_mod_cast h.le
  have hc : 1 + (xs.size : ℝ) / 2 ^ 50 ≤ 2 := by
    have : (xs.size : ℝ) / 2 ^ 50 ≤ 1 := by rw [div_le_one (by positivity)]; exact hn
    linarith
  have hq : (xs.size : ℝ) / 2 ^ 1072 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (2 : ℝ) ^ 50 * 2 ≤ 2 ^ 1072 by norm_num]
  have h0 : 0 ≤ S + (xs.size : ℝ) / 2 ^ 1072 := by positivity
  calc (1 + (xs.size : ℝ) / 2 ^ 50) * (S + xs.size / 2 ^ 1072) ≤ 2 * (S + xs.size / 2 ^ 1072) :=
        mul_le_mul_of_nonneg_right hc h0
    _ ≤ 2 * S + 1 := by linarith

/-! ### Acceptance -/

/-- The parts of the transform are at most the mass in magnitude. -/
theorem part_le (xs : Array Float) (N k : ℕ) (D : ℝ) :
    |∑ j ∈ Finset.range N, (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / D) +
        value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / D))| ≤
      ∑ j ∈ Finset.range N, (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ∧
    |∑ j ∈ Finset.range N, (value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / D) -
        value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / D))| ≤
      ∑ j ∈ Finset.range N, (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) := by
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := Real.abs_cos_le_one (2 * Real.pi * j * k / D)
    have := Real.abs_sin_le_one (2 * Real.pi * j * k / D)
    nlinarith [abs_nonneg (value xs[2 * j]!.toBits), abs_nonneg (value xs[2 * j + 1]!.toBits)]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := Real.abs_cos_le_one (2 * Real.pi * j * k / D)
    have := Real.abs_sin_le_one (2 * Real.pi * j * k / D)
    nlinarith [abs_nonneg (value xs[2 * j]!.toBits), abs_nonneg (value xs[2 * j + 1]!.toBits)]

/-- `fftCoeffs` accepts valid input of moderate magnitude, on arrays of fewer than `2^30` floats. -/
theorem fftCoeffs_accepts (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (h : xs.size < 2 ^ 30) (hmod : ModerateBridge xs L K M2 eta) :
    (fftCoeffs xs L K M2 eta).status = 0 := by
  obtain ⟨hv, hM, hL, hM2, he⟩ := hmod
  have hok := (bridgeOk_iff (by omega)).mpr hv
  obtain ⟨⟨m, hm⟩, hf, fL, pL, fM, pM, fe, pe, hK⟩ := hv
  have hm28 : m ≤ 28 := by
    by_contra hc
    have : 2 ^ 29 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm28
  have hP : 0 < 2 ^ m := by positivity
  set M := ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpairs : ∑ j ∈ Finset.range (2 ^ m),
      (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) = M := by
    rw [mass_pairs, ← hm]
  obtain ⟨-, hsize, hk⟩ := Library.Numerics.Fourier.Fft.fft_error_of xs m hm hm28 hf
    (by rw [hpairs]; linarith [show (2 : ℝ) ^ 500 ≤ 2 ^ 1000 - 2 ^ 981 by norm_num])
  unfold fftCoeffs fftCoeffsWith
  simp only [hok, ↓reduceIte]
  have hnN := half_toNat (xs := xs) (by omega)
  generalize xs.size.toUInt64 / 2 = n at hnN ⊢
  have hn2 : n.toNat = 2 ^ m := by omega
  have hnE : n = UInt64.ofNat (2 ^ m) :=
    UInt64.toNat_inj.mp (by rw [hn2, Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)])
  have hlev : (levels n).toNat = m := by
    rw [hnE, Library.Numerics.Fourier.Fft.levels_pow m (by omega),
      Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)]
  have hc : (2 * K + 1).toNat = 2 * K.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  generalize hy : fftWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi xs = y
  have hyf : fft xs = y := hy
  rw [hyf] at hsize hk
  obtain ⟨fn, vn⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact n (by omega)
  have vn' : value n.toFloat.toBits = 2 ^ m := by
    have := abs_nonpos_iff.mp vn; rw [hn2] at this; push_cast at this; linarith
  have hn1 : 1 ≤ value n.toFloat.toBits := by rw [vn']; exact one_le_pow₀ (by norm_num)
  have hRe := radiusI_encloses xs (by omega) L M2 eta n (levels n) (by omega) (by omega)
  have hRb : Bounded (radiusI xs L M2 eta n (levels n)) (2 ^ 514) := by
    obtain ⟨fm, vm⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact (levels n) (by omega)
    have vm' : value (levels n).toFloat.toBits = m := by
      have := abs_nonpos_iff.mp vm; rw [hlev] at this; linarith
    have bL : Bounded (point L) (2 ^ 100) := point_pow2 fL (by rw [abs_of_pos pL]; exact hL)
    have bM : Bounded (point M2) (2 ^ 100) :=
      point_pow2 fM (by rw [abs_of_nonneg pM]; exact hM2)
    have be : Bounded (point eta) (2 ^ 100) :=
      point_pow2 fe (by rw [abs_of_nonneg pe]; exact he)
    have bm : Bounded (point (levels n).toFloat) (2 ^ 5) := point_pow2 fm (by
      rw [vm', abs_of_nonneg (Nat.cast_nonneg m)]
      have : (m : ℝ) ≤ 28 := by exact_mod_cast hm28
      linarith [show (28 : ℝ) ≤ 2 ^ 5 by norm_num])
    have br : Bounded (point fftRate) (2 ^ 0) :=
      point_pow2 fftRate_value.1 (by rw [fftRate_value.2]; norm_num)
    have bt : Bounded (point fftTiny) (2 ^ 0) :=
      point_pow2 fftTiny_value.1 (by rw [fftTiny_value.2]; norm_num)
    have bmass : Bounded (massI xs) (2 ^ 502) :=
      (massI_bounded xs (by omega) hf (by linarith [show (2 : ℝ) ^ 500 ≤ 2 ^ 800 by norm_num])).mono
        (by linarith [show (2 : ℝ) * 2 ^ 500 + 1 ≤ 2 ^ 502 by norm_num])
    have h3 := div_pow2 (mul_pow2 (mul_pow2 bL bL (by norm_num)) bM (by norm_num)) three_value.1
      (by rw [three_value.2]; norm_num) (by norm_num)
    have hA := add_pow2 (c := 305) (div_pow2 (div_pow2 h3 fn hn1 (by norm_num)) fn hn1
      (by norm_num)) be (by norm_num) (by norm_num) (by norm_num)
    have hF := add_pow2 (c := 509) (mul_pow2 (mul_pow2 bm br (by norm_num)) bmass (by norm_num))
      bt (by norm_num) (by norm_num) (by norm_num)
    exact add_pow2 (c := 512) hA (div_pow2 hF fn hn1 (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num)
  generalize hR : radiusI xs L M2 eta n (levels n) = R at hRb hRe
  obtain ⟨hRs, -, fRh, -, bRh⟩ := hRb
  have hr0 : 0 ≤ value R.hi.toBits := by
    obtain ⟨-, -, -, -, hle⟩ := hRe hRs
    refine le_trans ?_ hle
    have : 0 ≤ ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| := hM0
    positivity
  have hw : Bounded (around R.hi) (2 ^ 514) := by
    obtain ⟨fneg, vneg⟩ := neg_value fRh
    unfold around
    rw [make_eq_of fneg fRh (by rw [vneg]; linarith)]
    exact ⟨rfl, fneg, fRh, by rw [vneg, abs_neg]; exact bRh, bRh⟩
  have hcond : (y.size.toUInt64 == 2 * n && R.status == 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨UInt64.toNat_inj.mp ?_, hRs⟩
    rw [size_toUInt64 y (by omega), UInt64.toNat_mul, hn2, hsize]
    simp only [UInt64.reduceToNat]
    omega
  simp only [hcond, ↓reduceIte]
  split
  · rfl
  rename_i hl
  refine absurd ((loop_and_iff).mpr fun j hj => ?_) hl
  rw [hc] at hj
  obtain ⟨hi, h2i, h2i1, -⟩ := slot_spec (n := n) (K := K) (j := j) (by omega) (by omega)
    (by omega) hj
  have hj' : (UInt64.ofNat j).toNat = j := Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)
  have hjc : j < (2 * K + 1).toNat := by omega
  simp only [build_get hjc, hj', h2i, h2i1, Bool.and_eq_true, beq_iff_eq]
  set i := (slot n K (UInt64.ofNat j)).toNat
  obtain ⟨⟨f1, e1⟩, ⟨f2, e2⟩⟩ := hk i (by omega)
  obtain ⟨p1, p2⟩ := part_le xs (2 ^ m) i (2 ^ m)
  rw [hpairs] at p1 p2 e1 e2
  have hE : (m : ℝ) * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072 ≤ M + 1 := by
    have : (m : ℝ) ≤ 28 := by exact_mod_cast hm28
    have : (2 : ℝ) ^ m / 2 ^ 1072 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have : (m : ℝ) * (5 / 2 ^ 49) ≤ 1 := by nlinarith
    nlinarith
  have hy : ∀ w : Float, Finite w.toBits → ∀ S : ℝ, |S| ≤ M →
      |value w.toBits - S| ≤ (m : ℝ) * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072 →
      (add (div (point w) (point n.toFloat)) (around R.hi)).status = 0 := by
    intro w fw S hS hwS
    have bw : Bounded (point w) (2 ^ 502) := point_pow2 fw (by
      have := abs_sub_abs_le_abs_sub (value w.toBits) S
      linarith [show (2 : ℝ) * 2 ^ 500 + 1 ≤ 2 ^ 502 by norm_num])
    exact (add_pow2 (c := 514) (div_pow2 bw fn hn1 (by norm_num)) hw (by norm_num) le_rfl
      (by norm_num)).1
  exact ⟨hy _ f1 _ p1 e1, hy _ f2 _ p2 e2⟩

end Library.Numerics.Fourier.Bridge
