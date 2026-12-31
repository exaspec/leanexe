module

public import Library.Numerics.Fourier.Fft.Reflection
public import Library.Numerics.Fourier.Fft.GeneralError

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (Finite)

set_option exponentiation.threshold 4096

open Bluestein (magnitude nonnegative)

private theorem normalization_safe {M E : ℝ} (hM : M ≤ 2 ^ 1000)
    (e : E ≤ M / 8192 + 1 / 2 ^ 1013) : M + E ≤ 2 ^ 1002 := by
  linarith

private theorem entered {ys : Array Float} (h : Reflection.normalize ys ≠ #[]) : ys ≠ #[] := by
  rintro rfl
  exact h rfl

namespace Bluestein

def inverse (xs : Array Float) := Reflection.normalize (transform xs)

noncomputable def bound (n : ℕ) (M : ℝ) := error (Nat.clog 2 (2*n-1)) M

theorem inverse_complete {xs : Array Float} {n : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 27)
    (sz : xs.size = 2*n) (fin : ∀ v ∈ xs, Finite v.toBits) (small : magnitude xs n ≤ 2 ^ 969) :
    Uniform (inverse xs) n (Exact.inverseTransform n (sig xs)) (magnitude xs n / n)
      (normalizationError n (magnitude xs n) (bound n (magnitude xs n))) :=
  Reflection.normalize_result hn hs (normalization_safe (small.trans (by norm_num))
    (coarse (pad hn hs).2.1 (nonnegative xs n))) (complete hn hs sz fin small)

theorem inverse_sound (xs : Array Float) (hs : xs.size < 2 ^ 64) (h : inverse xs ≠ #[]) :
    ∃ n, 0 < n ∧ n ≤ 2 ^ 27 ∧ xs.size = 2*n ∧ (∀ v ∈ xs, Finite v.toBits) ∧
      magnitude xs n ≤ 2 ^ 1000 ∧ Uniform (inverse xs) n (Exact.inverseTransform n (sig xs))
        (magnitude xs n / n) (normalizationError n (magnitude xs n) (bound n (magnitude xs n))) := by
  obtain ⟨n, hn, cap, size, fin, m, spec⟩ := sound xs hs (entered h)
  exact ⟨n, hn, cap, size, fin, m, Reflection.normalize_result hn cap
    (normalization_safe m (coarse (pad hn cap).2.1 (nonnegative xs n))) spec⟩

#print axioms inverse_complete
#print axioms inverse_sound

end Bluestein

namespace Mixed

def inverse (xs : Array Float) (a b : UInt64) := Reflection.normalize (transform xs a b)

private theorem safe_div {a m : ℕ} {M : ℝ} (ha : 0 < a) (cap : a*2^m ≤ 2 ^ 27)
    (p : 0 ≤ M) (hM : M ≤ 2 ^ 1000) : M + error a m M ≤ 2 ^ 1002 :=
  normalization_safe hM (by linarith only [p, coarse ha cap p])

theorem inverse_complete {xs : Array Float} {a m : ℕ} (ha : 0 < a) (hs : a*2^m ≤ 2 ^ 27)
    (sz : xs.size = 2 * (a*2^m)) (fin : ∀ v ∈ xs, Finite v.toBits)
    (small : magnitude xs (a*2^m) ≤ 2 ^ 969) :
    let n := a*2^m
    Uniform (inverse xs (UInt64.ofNat a) (UInt64.ofNat (2^m))) n
      (Exact.inverseTransform n (sig xs)) (magnitude xs n / n)
      (normalizationError n (magnitude xs n) (error a m (magnitude xs n))) :=
  Reflection.normalize_result (by positivity) hs
    (safe_div ha hs (nonnegative xs _) (small.trans (by norm_num))) (complete ha hs sz fin small)

theorem inverse_sound {xs : Array Float} {a b : UInt64} (fit : xs.size < 2 ^ 64)
    (h : inverse xs a b ≠ #[]) :
    ∃ m, b.toNat = 2 ^ m ∧ 0 < a.toNat ∧ a.toNat * 2^m ≤ 2 ^ 27 ∧
      xs.size = 2 * (a.toNat * 2^m) ∧ (∀ v ∈ xs, Finite v.toBits) ∧
      let n := a.toNat * 2^m
      magnitude xs n ≤ 2 ^ 1000 ∧
      Uniform (inverse xs a b) n (Exact.inverseTransform n (sig xs)) (magnitude xs n / n)
        (normalizationError n (magnitude xs n) (error a.toNat m (magnitude xs n))) := by
  obtain ⟨m, b', ha, cap, size, fin, mass, spec⟩ := sound fit (entered h)
  exact ⟨m, b', ha, cap, size, fin, mass, Reflection.normalize_result (by positivity) cap
    (safe_div ha cap (nonnegative xs _) mass) spec⟩

#print axioms inverse_complete
#print axioms inverse_sound

end Mixed

end Library.Numerics.Fourier.Fft
