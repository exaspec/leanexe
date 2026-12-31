module

public import Library.Numerics.Fourier.Fft.Pairs

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

/-- One signed sum with a negative-angle phase in cosine, sine order. -/
@[inline] def rotateAdd (u v t : Float × Float) (minus : Bool) : Float × Float :=
  let r := v.1 * t.1 + v.2 * t.2
  let i := v.2 * t.1 - v.1 * t.2
  if minus then (u.1 - r, u.2 - i) else (u.1 + r, u.2 + i)

noncomputable def rotationError (a b ea eb : ℝ) : ℝ :=
  ea + (1 + 22 / 2 ^ 53) * eb + b * (22 / 2 ^ 53) +
    (2 * (a + ea) + 13 * (b + eb)) / 2 ^ 53 + 7 / 2 ^ 1075

theorem rotateAdd_approx {p q t : Float × Float} {x y w : ℂ} {a b ea eb : ℝ}
    (hp : PairApprox p x ea) (hq : PairApprox q y eb)
    (hc : FApprox t.1 w.re (15 / 2 ^ 53)) (hs : FApprox t.2 (-w.im) (15 / 2 ^ 53))
    (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (safe : a + ea + (b + eb) ≤ 2 ^ 1001) (e : ℕ) (he : e < 2) :
    PairApprox (rotateAdd p q t (e != 0)) (x + (-1)^e * w * y)
      (rotationError a b ea eb) := by
  have hd := factor_norm (δ := 22 / 2 ^ 53) hc hs (by norm_num) (by norm_num)
  have h := butterfly_of_norm p.1 p.2 q.1 q.2 t.1 t.2 x y w ea eb a b e he
    hp.1 hp.2.1 hq.1 hq.2.1 (hc.mono (by norm_num)) (hs.mono (by norm_num)) hw
    hp.2.2 hq.2.2 hx hy safe _ hd
  interval_cases e <;> exact h

theorem rotateAdd_half {p q : Float × Float} {x y : ℂ} {a b ea eb : ℝ}
    (hp : PairApprox p x ea) (hq : PairApprox q y eb) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (safe : a + ea + (b + eb) ≤ 2 ^ 1001)
    {m : ℕ} (hm : m + 1 ≤ 28) {k : ℕ} (hk : k < 2 ^ m) (e : ℕ) (he : e < 2) :
    PairApprox (rotateAdd p q (table (m + 1))[k]! (e != 0))
      (x + Exact.twiddle (m + 1) (k + e * 2 ^ m) * y) (rotationError a b ea eb) := by
  have h := table_approx_tight (m+1) k hm (by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]; exact hk)
  have eq : Exact.twiddle (m + 1) (k + e * 2 ^ m) =
      (-1)^e * Exact.twiddle (m + 1) k := by
    have hhalf := Exact.twiddle_half (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hhalf
    rw [← Exact.twiddle_pow, ← Exact.twiddle_pow (m + 1) k, pow_add, Nat.mul_comm e,
      pow_mul, hhalf, mul_comm]
  rw [eq]
  exact rotateAdd_approx hp hq h.1 h.2 (norm_twiddle _ _) hx hy safe e he

#print axioms rotateAdd_half

end Library.Numerics.Fourier.Fft
