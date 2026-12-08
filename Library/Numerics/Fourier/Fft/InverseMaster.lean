module

public import Library.Numerics.Fourier.Fft.Inverse
public import Library.Numerics.Fourier.Fft.Master

@[expose] public section

/-!
The master theorem of the inverse radix-2 transform.  A signal of `n = 2 ^ m` complex values
`x_j = a_j + i b_j` is the array `xs` of `2 n` floats `a_0, b_0, a_1, b_1, …`, and
`θ_jk = 2 π j k / 2 ^ m`.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx

set_option exponentiation.threshold 4096

theorem ifft_export :
    ({ name := "ifft", funcIdx := 26 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The allocation bound of `ifft` for an array of `2 · 2 ^ m` floats that `massOk` accepts: the
conjugate signal and the allocations of the transform, `56 · 2 ^ m + 224` bytes for `m ≥ 1` and 272
bytes for `m = 0`. -/
theorem ifft_bound (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62)
    (hok : massOk xs 0 xs.size.toUInt64 = true) :
    compiled.ifft.bound xs = 8 * (2 ^ m / 2 * 2) + 48 * 2 ^ m + 224 := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have hn : (xs.size.toUInt64 / 2).toNat = 2 ^ m := by rw [half_size xs hs]; omega
  rw [compiled.ifft.bound_eq, compiled.ifftWith.bound_eq, accepts xs m hsz hm, hok, Bool.true_and,
    ite_eq_left rfl, compiled.coreWith.bound_eq, Verified.blockCost_eq, Verified.blockCost_eq,
    Verified.blockCost_eq, UInt64.toNat_div, hn, UInt64.toNat_mul, hn,
    LeanExe.Dialect.size_toUInt64 xs hs, hsz]
  simp only [UInt64.reduceToNat]
  omega

/-- The allocation bound of `ifft` for every other array: one empty array, since the tests come
before the conjugate signal. -/
theorem ifft_bound_reject (xs : Array Float) (hs : xs.size < 2 ^ 64)
    (h : (∀ m : ℕ, xs.size ≠ 2 * 2 ^ m) ∨ massOk xs 0 xs.size.toUInt64 = false) :
    compiled.ifft.bound xs = 56 := by
  rw [compiled.ifft.bound_eq, compiled.ifftWith.bound_eq]
  rcases h with h | h
  · rw [rejects xs hs h, Bool.false_and]; rfl
  · rw [h, Bool.and_false]; rfl

/-- The export `ifft`, called on any array `xs` of floats from a store with room for
`compiled.ifft.bound xs` bytes, which `ifft_bound` and `ifft_bound_reject` state, returns without a
trap.  A nonempty result comes from `2 · 2 ^ m` finite floats `x_j = a_j + i b_j` with
`M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000`: it holds `2 · 2 ^ m` floats, and the floats `2 k` and
`2 k + 1` are finite and lie within `(m (5 / 2 ^ 49) + 2 ^ -52) M / 2 ^ m + 2 ^ -1071` of the real
and imaginary parts of `(1 / 2 ^ m) Σ_j x_j e ^ (2 π i j k / 2 ^ m)`.  Every other array gives the
empty array, and an array of `2 · 2 ^ m` finite floats with `M ≤ 2 ^ 1000 - 2 ^ 981` gives a
nonempty result. -/
theorem ifft_master :
    Verified.Master compiled.module compiled.tables "ifft" compiled.ifft.bound
      (fun _ : Array Float => True)
      (fun xs (y : Array Float) =>
        (y ≠ #[] → ∃ m : ℕ, xs.size = 2 * 2 ^ m ∧ (∀ v ∈ xs, Finite v.toBits) ∧
          ∑ j ∈ Finset.range (2 ^ m),
            (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤ 2 ^ 1000 ∧
          y.size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
            Finite y[2 * k]!.toBits ∧ Finite y[2 * k + 1]!.toBits ∧
            |value y[2 * k]!.toBits - (∑ j ∈ Finset.range (2 ^ m),
                (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
                  value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m| ≤
              (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (∑ j ∈ Finset.range (2 ^ m),
                (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) / 2 ^ m +
                1 / 2 ^ 1071 ∧
            |value y[2 * k + 1]!.toBits - (∑ j ∈ Finset.range (2 ^ m),
                (value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m) +
                  value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m| ≤
              (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (∑ j ∈ Finset.range (2 ^ m),
                (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) / 2 ^ m +
                1 / 2 ^ 1071) ∧
        ∀ m : ℕ, xs.size = 2 * 2 ^ m → (∀ v ∈ xs, Finite v.toBits) →
          ∑ j ∈ Finset.range (2 ^ m),
            (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤ 2 ^ 1000 - 2 ^ 981 →
          y ≠ #[]) :=
  .of_trapFree compiled.ifft.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    ifft_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs ⟨_, _, hxs⟩ _ => by
      have hs := size_lt hxs.values.size_lt_memory32
      refine ⟨fun hne => ?_, fun m hsz hf hM => ?_⟩
      · obtain ⟨m, hsz, hf, hM, hsize, hk⟩ := ifft_error xs (by omega) hne
        exact ⟨m, hsz, hf, hM, hsize, fun k hk' =>
          ⟨(hk k hk').1.1, (hk k hk').2.1, (hk k hk').1.2, (hk k hk').2.2⟩⟩
      · have hm : m ≤ 28 := by
          by_contra hm
          have : 2 ^ 29 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        intro h0
        have := (ifft_error_of xs m hsz hm hf hM).1
        rw [h0] at this
        simp at this

#print axioms ifft_master
#print axioms ifft_bound
#print axioms ifft_bound_reject

end Library.Numerics.Fourier.Fft
