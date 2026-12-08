module

public import Library.Numerics.Fourier.Fft.Error
public import Library.Numerics.Fourier.Fft.Compiled
public import Verified.Master

@[expose] public section

/-!
The master theorem of the radix-2 transform.  A signal of `n = 2 ^ m` complex values
`x_j = a_j + i b_j` is the array `xs` of `2 n` floats `a_0, b_0, a_1, b_1, …`, and
`θ_jk = 2 π j k / 2 ^ m`.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx

set_option exponentiation.threshold 4096

theorem fft_export :
    ({ name := "fft", funcIdx := 25 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_lt {xs : Array Float} (h : (xs.map Float.toBits).size < 536870912) :
    xs.size < 536870912 := by
  simpa using h

/-- The allocation bound of `fft` for an array of `2 · 2 ^ m` floats that `massOk` accepts: the
table of `2 ^ m / 2` pairs and two arrays of `2 · 2 ^ m` floats, each with a header,
`40 · 2 ^ m + 168` bytes for `m ≥ 1` and 200 bytes for `m = 0`. -/
theorem fft_bound (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62)
    (hok : massOk xs 0 xs.size.toUInt64 = true) :
    compiled.fft.bound xs = 8 * (2 ^ m / 2 * 2) + 32 * 2 ^ m + 168 := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have hn : (xs.size.toUInt64 / 2).toNat = 2 ^ m := by rw [half_size xs hs]; omega
  rw [compiled.fft.bound_eq, compiled.fftWith.bound_eq, accepts xs m hsz hm, hok, Bool.true_and,
    ite_eq_left rfl, compiled.coreWith.bound_eq, Verified.blockCost_eq, Verified.blockCost_eq,
    UInt64.toNat_div, hn, UInt64.toNat_mul, hn]
  simp only [UInt64.reduceToNat]
  omega

/-- The allocation bound of `fft` for every other array: one empty array. -/
theorem fft_bound_reject (xs : Array Float) (hs : xs.size < 2 ^ 64)
    (h : (∀ m : ℕ, xs.size ≠ 2 * 2 ^ m) ∨ massOk xs 0 xs.size.toUInt64 = false) :
    compiled.fft.bound xs = 56 := by
  rw [compiled.fft.bound_eq, compiled.fftWith.bound_eq]
  rcases h with h | h
  · rw [rejects xs hs h, Bool.false_and]; rfl
  · rw [h, Bool.and_false]; rfl

/-- The export `fft`, called on any array `xs` of floats from a store with room for
`compiled.fft.bound xs` bytes, which `fft_bound` and `fft_bound_reject` state, returns without a
trap.  A nonempty result comes from `2 · 2 ^ m` finite floats `x_j = a_j + i b_j` with
`M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000`: it holds `2 · 2 ^ m` floats, and the floats `2 k` and
`2 k + 1` are finite and lie within `m (5 / 2 ^ 49) M + 2 ^ m / 2 ^ 1072` of the real and
imaginary parts of `X_k = Σ_j x_j e ^ (-2 π i j k / 2 ^ m)`.  Every other array, one with a NaN or
an infinity, or one of mass above `2 ^ 1000`, gives the empty array, and an array of `2 · 2 ^ m`
finite floats with `M ≤ 2 ^ 1000 - 2 ^ 981` gives a nonempty result. -/
theorem fft_master :
    Verified.Master compiled.module compiled.tables "fft" compiled.fft.bound
      (fun _ : Array Float => True)
      (fun xs (y : Array Float) =>
        (y ≠ #[] → ∃ m : ℕ, xs.size = 2 * 2 ^ m ∧ (∀ v ∈ xs, Finite v.toBits) ∧
          ∑ j ∈ Finset.range (2 ^ m),
            (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤ 2 ^ 1000 ∧
          y.size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
            Finite y[2 * k]!.toBits ∧ Finite y[2 * k + 1]!.toBits ∧
            |value y[2 * k]!.toBits - ∑ j ∈ Finset.range (2 ^ m),
                (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) +
                  value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m))| ≤
              m * (5 / 2 ^ 49) * ∑ j ∈ Finset.range (2 ^ m),
                (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) + 2 ^ m / 2 ^ 1072 ∧
            |value y[2 * k + 1]!.toBits - ∑ j ∈ Finset.range (2 ^ m),
                (value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
                  value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m))| ≤
              m * (5 / 2 ^ 49) * ∑ j ∈ Finset.range (2 ^ m),
                (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) + 2 ^ m / 2 ^ 1072) ∧
        ∀ m : ℕ, xs.size = 2 * 2 ^ m → (∀ v ∈ xs, Finite v.toBits) →
          ∑ j ∈ Finset.range (2 ^ m),
            (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤ 2 ^ 1000 - 2 ^ 981 →
          y ≠ #[]) :=
  .of_trapFree compiled.fft.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    fft_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs ⟨_, _, hxs⟩ _ => by
      have hs := size_lt hxs.values.size_lt_memory32
      refine ⟨fun hne => ?_, fun m hsz hf hM => ?_⟩
      · obtain ⟨m, hsz, hf, hM, hsize, hk⟩ := fft_error xs (by omega) hne
        exact ⟨m, hsz, hf, hM, hsize, fun k hk' =>
          ⟨(hk k hk').1.1, (hk k hk').2.1, (hk k hk').1.2, (hk k hk').2.2⟩⟩
      · have hm : m ≤ 28 := by
          by_contra hm
          have : 2 ^ 29 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        intro h0
        have := (fft_error_of xs m hsz hm hf hM).2.1
        rw [h0] at this
        simp at this

#print axioms fft_master
#print axioms fft_bound
#print axioms fft_bound_reject

end Library.Numerics.Fourier.Fft
