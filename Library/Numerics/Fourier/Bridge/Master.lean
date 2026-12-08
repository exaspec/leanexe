module

public import Library.Numerics.Fourier.Bridge.Compiled
public import Library.Numerics.Fourier.Bridge.Tight
public import Verified.Master

@[expose] public section

/-!
The master theorem of the bridge: the export `fftCoeffs` of `compiled.module`, called from a ready
store on any array of floats, any `L`, `K`, `M₂`, and `η`, returns without a trap the coefficients
that `BridgeSpec` relates to the coefficients `ẑ_k` of every function of the class `Admissible L M₂`
whose samples lie within `η` of the input.  An array in memory has fewer than `2^29` floats, which
gives the size condition of `fftCoeffs_spec`.  The call raises the allocator's top by at most
`compiled.fftCoeffs.bound`, which `fftCoeffs_bound_invalid` and `fftCoeffs_bound_le` state.
-/

namespace Library.Numerics.Fourier.Bridge

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Fourier.Fft (accepts)
open Library.Numerics.Integration.Fourier (Coefficients)

theorem fftCoeffs_export :
    ({ name := "fftCoeffs", funcIdx := 51 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-! ### Allocation -/

theorem fftWith_bound_le (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62) :
    compiled.fftWith.bound (Library.Numerics.Float64.Trig.invPi,
      Library.Numerics.Float64.Trig.halfPi, xs) ≤ 40 * 2 ^ m + 168 := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have hn : (xs.size.toUInt64 / 2).toNat = 2 ^ m := by
    rw [Library.Numerics.Fourier.Fft.half_size xs hs]; omega
  rw [compiled.fftWith.bound_eq, accepts xs m hsz hm, Bool.true_and]
  split
  · rw [compiled.coreWith.bound_eq]
    simp only [Verified.blockCost_eq, UInt64.toNat_div, UInt64.toNat_mul, hn, UInt64.reduceToNat]
    omega
  · simp only [Verified.blockCost_eq, UInt64.toNat_zero]
    omega

/-- The allocation of `fftCoeffs` on invalid input: the four empty arrays, 224 bytes. -/
theorem fftCoeffs_bound_invalid (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (h : xs.size < 2 ^ 62) (hv : ¬ValidBridge xs L K M2 eta) :
    compiled.fftCoeffs.bound (xs, L, K, M2, eta) = 224 := by
  have hok : bridgeOk xs L K M2 eta = false := by
    cases e : bridgeOk xs L K M2 eta
    · rfl
    · exact absurd ((bridgeOk_iff h).mp e) hv
  rw [compiled.fftCoeffs.bound_eq, compiled.fftCoeffsWith.bound_eq, hok]
  simp only [Bool.false_eq_true, ↓reduceIte, Verified.blockCost_eq, UInt64.toNat_zero]

/-- The allocation of `fftCoeffs`: at most `40 N + 80 (2K + 1) + 504` bytes for `N = xs.size / 2`,
the transform's table and buffers, the intervals of the `2K + 1` entries, and the four arrays of
the result. -/
theorem fftCoeffs_bound_le (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (h : xs.size < 2 ^ 62) :
    compiled.fftCoeffs.bound (xs, L, K, M2, eta) ≤
      40 * (xs.size / 2) + 80 * (2 * K.toNat + 1) + 504 := by
  rw [compiled.fftCoeffs.bound_eq, compiled.fftCoeffsWith.bound_eq]
  split
  · rename_i hok
    obtain ⟨⟨m, hm⟩, -, -, -, -, -, -, -, hK⟩ := (bridgeOk_iff h).mp hok
    have hm62 : m < 62 := by
      by_contra hc
      have : 2 ^ 62 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hf := fftWith_bound_le xs m hm hm62
    have hc : (2 * K + 1).toNat = 2 * K.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    have hN : xs.size / 2 = 2 ^ m := by omega
    simp only [Verified.blockCost_eq, hc, UInt64.toNat_zero]
    split
    · split <;> omega
    · omega
  · simp only [Verified.blockCost_eq, UInt64.toNat_zero]
    omega

/-! ### The master theorem -/

/-- **The export `fftCoeffs`.**  Called from a ready store on any array `xs` of floats, words `L`,
`M₂`, `η`, and a count `K`, it returns without a trap coefficients that satisfy `BridgeSpec`:
status 0, 1, or 3; status 3 exactly when the input is invalid (`xs` not `2N` finite floats with
`N = 2^m`, `L` not finite and positive, `M₂` or `η` not finite and nonnegative, or `2K > N`); empty
arrays unless the status is 0; with status 0, `2K + 1` entries of finite ordered intervals whose
entry `j` contains the real and imaginary parts of `ẑ_(j-K) = (1/L) ∫₀ᴸ z(s) e^(-2πi(j-K)s/L) ds`
for every `z` with `z(0) = z(L)`, `z'(0) = z'(L)`, `|z''| ≤ M₂` on `[0, L]`, and
`|xs_j - z(jL/N)| ≤ η` in the complex modulus at every node; and on valid input with mass
`Σ |xs[i]| ≤ 2^500` and `L`, `M₂`, `η` at most `2^100`, status 0 with every end within
`(r + f)(1 + 2^-16) + M/(2^40 N) + 2^-900` of the part of the exact `X_(j-K)/N`, for the radius
`r`, the transform's error bound `f` over `N`, and the mass `M`. -/
theorem fftCoeffs_master :
    Verified.Master compiled.module compiled.tables "fftCoeffs" compiled.fftCoeffs.bound
      (fun _ : Array Float × Float × UInt64 × Float × Float => True)
      (fun x (r : Coefficients) => BridgeSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 r) :=
  .of_trapFree compiled.fftCoeffs.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    fftCoeffs_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, ⟨_, _, h1⟩, _⟩ _ =>
      fftCoeffs_spec _ _ _ _ _
        (lt_of_lt_of_le (by simpa using h1.values.size_lt_memory32) (by norm_num))

#print axioms fftCoeffs_master
#print axioms fftCoeffs_spec
#print axioms fftCoeffs_sound
#print axioms fftCoeffs_accepts
#print axioms fftCoeffs_tight
#print axioms aliasing_error
#print axioms fftCoeffs_bound_invalid
#print axioms fftCoeffs_bound_le

end Library.Numerics.Fourier.Bridge
