module

public import Library.Numerics.Fourier.Fft.ArbitraryInverse

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (Finite)
open Finset

set_option exponentiation.threshold 4096

open Bluestein (magnitude nonnegative)

noncomputable def roundError (n : ℕ) (M : ℝ) (err : ℝ → ℝ) :=
  let s := (n : ℝ) * (M + err M)
  normalizationError n s (err s) + err M

theorem Uniform.finite {ys : Array Float} {n : ℕ} {x : ℕ → ℂ} {M E : ℝ}
    (h : Uniform ys n x M E) : ∀ v ∈ ys, Finite v.toBits := by
  apply forall_mem_of_get
  intro i hi
  rw [h.size] at hi
  have u := h.approx (i / 2) (by omega)
  rw [zero_add]
  rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with e | e
  · rw [e]; exact u.re
  · rw [e]; exact u.im

private theorem ready {n : ℕ} {M E : ℝ} (cap : n ≤ 2 ^ 27) (small : n * M ≤ 2 ^ 968)
    (h : E ≤ M / 8192 + 1 / 2 ^ 1013) : n * (M + E) ≤ 2 ^ 969 := by
  have nr : (n : ℝ) ≤ 2 ^ 27 := by exact_mod_cast cap
  linarith only [small, nr, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

private theorem input_small {n : ℕ} {M : ℝ} (hn : 0 < n) (pos : 0 ≤ M)
    (small : n * M ≤ 2 ^ 968) : M ≤ 2 ^ 969 :=
  le_trans (le_mul_of_one_le_left pos (show (1 : ℝ) ≤ n by exact_mod_cast hn))
    (small.trans (by norm_num))

theorem Uniform.roundtrip {xs ys zs : Array Float} {n : ℕ} {err : ℝ → ℝ}
    (mono : Monotone err)
    (f : Uniform ys n (Exact.transform n (sig xs)) (magnitude xs n) (err (magnitude xs n)))
    (b : Uniform zs n (Exact.inverseTransform n (sig ys)) (magnitude ys n / n)
      (normalizationError n (magnitude ys n) (err (magnitude ys n)))) :
    Uniform zs n (sig xs) (magnitude xs n) (roundError n (magnitude xs n) err) := by
  have h : magnitude ys n ≤ n * (magnitude xs n + err (magnitude xs n)) := by
    rw [mul_add]
    exact f.total.computed
  refine ⟨b.size, fun j hj => single_le_sum (f := fun j => ‖sig xs j‖)
    (fun _ _ => norm_nonneg _) (mem_range.mpr hj), fun j hj => ?_⟩
  have delta : ‖Exact.inverseTransform n (sig ys) j - sig xs j‖ ≤ err (magnitude xs n) := by
    refine le_trans (b := (∑ i ∈ range n,
      ‖sig ys i - Exact.transform n (sig xs) i‖) / n) ?_ ?_
    · simpa only [Exact.inverse_forward _ hj] using
        Exact.inverse_diff n (sig ys) (Exact.transform n (sig xs)) j
    · exact (div_le_iff₀ (by exact_mod_cast show 0 < n by omega : (0 : ℝ) < n)).mpr
        (by rw [mul_comm]; exact f.total.error)
  apply ((b.approx _ hj).transfer delta).mono
  unfold roundError normalizationError
  dsimp only
  have e := mono h
  gcongr

namespace Bluestein

theorem bound_mono (n : ℕ) : Monotone (bound n) := by
  intro x y h
  unfold bound error productError convolutionError forwardError spectrumError productError
    forwardError inputError kernelError
  gcongr

theorem roundtrip {xs : Array Float} {n : ℕ} (hn : 0 < n) (hs : n ≤ 2 ^ 27)
    (sz : xs.size = 2*n) (fin : ∀ v ∈ xs, Finite v.toBits) (small : n * magnitude xs n ≤ 2 ^ 968) :
    Uniform (inverse (transform xs)) n (sig xs) (magnitude xs n)
      (roundError n (magnitude xs n) (bound n)) := by
  have p := nonnegative xs n
  have f := complete hn hs sz fin (input_small hn p small)
  apply Uniform.roundtrip (bound_mono _) f
  apply inverse_complete hn hs f.size f.finite
  refine f.total.computed.trans ?_
  rw [← mul_add]
  exact ready hs small (coarse (pad hn hs).2.1 p)

#print axioms roundtrip

end Bluestein

namespace Mixed

theorem error_mono (a m : ℕ) : Monotone (error a m) := by
  intro x y h
  unfold error sumError totalError
  gcongr

theorem roundtrip {xs : Array Float} {a m : ℕ} (ha : 0 < a) (hs : a*2^m ≤ 2 ^ 27)
    (sz : xs.size = 2 * (a*2^m)) (fin : ∀ v ∈ xs, Finite v.toBits)
    (small : ((a*2^m : ℕ) : ℝ) * magnitude xs (a*2^m) ≤ 2 ^ 968) :
    let u := UInt64.ofNat a
    let v := UInt64.ofNat (2^m)
    let n := a*2^m
    Uniform (inverse (transform xs u v) u v) n (sig xs) (magnitude xs n)
      (roundError n (magnitude xs n) (error a m)) := by
  have p := nonnegative xs (a*2^m)
  have f := complete ha hs sz fin (input_small (by positivity) p small)
  apply Uniform.roundtrip (error_mono a m) f
  apply inverse_complete ha hs f.size f.finite
  refine f.total.computed.trans ?_
  rw [← mul_add]
  exact ready hs small (by linarith only [p, coarse ha hs p])

#print axioms roundtrip

end Mixed

end Library.Numerics.Fourier.Fft
