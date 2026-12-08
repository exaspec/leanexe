module

public import Library.Numerics.Helmholtz.Checker.Spec
public import Library.Numerics.Poisson.Checker.Residual

@[expose] public section

/-!
The residual of the Helmholtz checker as a polynomial.  `resH a v κ = -v'' - κ² v - a` has the
coefficient `hcoef a v κ k = -((k + 2)(k + 1) v_{k+2} + κ² v_k + a_k)` of `tᵏ`, and it is the sum of
its first `max(a.size, v.size)` terms (`resH_eq_sum`).  The program's interval `helmCoeff` encloses
that coefficient when its interval `K2` encloses `κ²` (`helmCoeff_encloses`), so the built array
encloses every coefficient (`coeffs_encloseH`).  The intervals of the words of `v` enclose the
coefficients of `poly v` (`points_enclose`).  With the Poisson checker's `hornerC_encloses`, the
sums of `eval_sum` and `derivative_eval_sum` give the values of a polynomial and of its derivative.
-/

namespace Library.Numerics.Helmholtz.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Polynomial LeanExe.Dialect
open Library.Numerics.Poisson.Checker (cf cf_word toFloat_value poly_coeff)
open _root_.Polynomial

/-- The residual `-v'' - κ² v - a`. -/
noncomputable def resH (a v : Array Float) (κ : ℝ) : ℝ[X] :=
  -derivative (derivative (poly v)) - C (κ ^ 2) * poly v - poly a

/-- The coefficient of `tᵏ` in the residual: `-((k + 2)(k + 1) v_{k+2} + κ² v_k + a_k)`. -/
noncomputable def hcoef (a v : Array Float) (κ : ℝ) (k : ℕ) : ℝ :=
  -(((k : ℝ) + 2) * ((k : ℝ) + 1) * cf v (k + 2) + κ ^ 2 * cf v k + cf a k)

theorem resH_coeff (a v : Array Float) (κ : ℝ) (k : ℕ) : (resH a v κ).coeff k = hcoef a v κ k := by
  unfold resH hcoef
  rw [coeff_sub, coeff_sub, coeff_neg, coeff_derivative, coeff_derivative, coeff_C_mul, poly_coeff,
    poly_coeff, poly_coeff]
  push_cast
  ring

/-- A polynomial whose coefficients vanish from `m` on is the sum of its first `m` terms. -/
theorem eq_sum_of_coeff {p : ℝ[X]} {c : ℕ → ℝ} {m : ℕ} (hc : ∀ k, p.coeff k = c k)
    (hz : ∀ k, m ≤ k → c k = 0) : p = ∑ k ∈ Finset.range m, C (c k) * X ^ k := by
  ext k
  rw [hc, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hk : k < m
  · simp [hk]
  · simp only [Finset.mem_range, hk, ite_false]
    exact hz k (by omega)

theorem eval_sum (c : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range m, C (c k) * X ^ k).eval t = ∑ k ∈ Finset.range m, c k * t ^ k := by
  rw [eval_finsetSum]
  simp

theorem derivative_eval_sum (c : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    (derivative (∑ k ∈ Finset.range m, C (c k) * X ^ k)).eval t =
      ∑ k ∈ Finset.range m, (k : ℝ) * c k * t ^ (k - 1) := by
  rw [derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- The residual is the sum of its first `m` terms when `m` covers both arrays. -/
theorem resH_eq_sum (a v : Array Float) (κ : ℝ) {m : ℕ} (ha : a.size ≤ m) (hv : v.size ≤ m) :
    resH a v κ = ∑ k ∈ Finset.range m, C (hcoef a v κ k) * X ^ k :=
  eq_sum_of_coeff (resH_coeff a v κ) fun k hk => by
    unfold hcoef cf
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

/-- `poly v` is the sum of its terms. -/
theorem poly_eq_sum (v : Array Float) :
    poly v = ∑ k ∈ Finset.range v.size, C (cf v k) * X ^ k :=
  eq_sum_of_coeff (poly_coeff v) fun k hk => by unfold cf; rw [ite_eq_right (by omega)]

/-! ### The interval coefficients -/

/-- The interval of `helmCoeff a v K2 k` encloses the residual's coefficient of `tᵏ` when `K2`
encloses `κ²`. -/
theorem helmCoeff_encloses (a v : Array Float) (ha : a.size < 2 ^ 63) (hv : v.size < 2 ^ 63)
    {K2 : Interval} {κ : ℝ} (hK : Encloses K2 (κ ^ 2)) {k : ℕ} (hk : k + 2 ≤ 2 ^ 53) :
    Encloses (helmCoeff a v K2 (UInt64.ofNat k)) (hcoef a v κ k) := by
  have hk0 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  have h2 : UInt64.ofNat k + 2 = UInt64.ofNat (k + 2) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hk0, UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)]
    simp only [UInt64.reduceToNat]
    omega
  have h1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hk0, UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)]
    simp only [UInt64.reduceToNat]
    omega
  have e2 : (UInt64.ofNat (k + 2)).toNat = k + 2 :=
    UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  unfold helmCoeff
  dsimp only
  have f2 := toFloat_value (n := k + 2) hk
  have f1 := toFloat_value (n := k + 1) (by omega)
  have p2 : Encloses (point (UInt64.ofNat k + 2).toFloat) ((k : ℝ) + 2) := by
    rw [h2]; have := encloses_point (UInt64.ofNat (k + 2)).toFloat; rw [f2.2] at this
    push_cast at this; exact this
  have p1 : Encloses (point (UInt64.ofNat k + 1).toFloat) ((k : ℝ) + 1) := by
    rw [h1]; have := encloses_point (UInt64.ofNat (k + 1)).toFloat; rw [f1.2] at this
    push_cast at this; exact this
  have pw := cf_word (a := v) (n := UInt64.ofNat k + 2) (k := k + 2) hv (by rw [h2, e2])
  have py := cf_word (a := v) (n := UInt64.ofNat k) (k := k) hv hk0
  have pc := cf_word (a := a) (n := UInt64.ofNat k) (k := k) ha hk0
  exact encloses_neg (encloses_add (encloses_add (encloses_mul (encloses_mul p2 p1) pw)
    (encloses_mul hK py)) pc)

theorem helmSize_toNat {a v : Array Float} (ha : a.size < 2 ^ 63) (hv : v.size < 2 ^ 63) :
    (helmSize a v).toNat = max a.size v.size := by
  have sa : a.size.toUInt64.toNat = a.size := size_toNat (by omega)
  have sv : v.size.toUInt64.toNat = v.size := size_toNat (by omega)
  unfold helmSize
  by_cases h : a.size.toUInt64 < v.size.toUInt64
  · rw [ite_eq_left h, sv]
    have : a.size < v.size := by rw [UInt64.lt_iff_toNat_lt, sa, sv] at h; exact h
    omega
  · rw [ite_eq_right h, sa]
    have : ¬a.size < v.size := by rw [UInt64.lt_iff_toNat_lt, sa, sv] at h; exact h
    omega

/-- The interval `mul (point κ) (point κ)` encloses `κ²`. -/
theorem kappa2_encloses (κ : Float) :
    Encloses (mul (point κ) (point κ)) (value κ.toBits ^ 2) := by
  have := encloses_mul (encloses_point κ) (encloses_point κ)
  rwa [← _root_.sq] at this

/-- The built coefficient array has `max(a.size, v.size)` intervals, each enclosing the residual's
coefficient. -/
theorem coeffs_encloseH {a v : Array Float} (ha : a.size < 2 ^ 52) (hv : v.size < 2 ^ 52)
    (κ : Float) :
    (LeanExe.build (helmSize a v) fun k =>
      helmCoeff a v (mul (point κ) (point κ)) k).size = max a.size v.size ∧
    ∀ i < max a.size v.size, Encloses (LeanExe.build (helmSize a v) fun k =>
      helmCoeff a v (mul (point κ) (point κ)) k)[i]! (hcoef a v (value κ.toBits) i) := by
  have hm := helmSize_toNat (a := a) (v := v) (by omega) (by omega)
  refine ⟨by rw [build_size, hm], fun i hi => ?_⟩
  rw [build_get (by rw [hm]; exact hi)]
  exact helmCoeff_encloses a v (by omega) (by omega) (kappa2_encloses κ) (by omega)

/-- The point intervals of the words of `v` enclose the coefficients of `poly v`. -/
theorem points_enclose {v : Array Float} (hv : v.size < 2 ^ 63) :
    (LeanExe.build v.size.toUInt64 fun k => point v[k.toNat]!).size = v.size ∧
    ∀ i < v.size, Encloses (LeanExe.build v.size.toUInt64 fun k => point v[k.toNat]!)[i]!
      (cf v i) := by
  have hs : v.size.toUInt64.toNat = v.size := size_toNat (by omega)
  refine ⟨by rw [build_size, hs], fun i hi => ?_⟩
  rw [build_get (by rw [hs]; exact hi), UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)]
  unfold cf
  rw [ite_eq_left hi]
  exact encloses_point _

end Library.Numerics.Helmholtz.Checker
