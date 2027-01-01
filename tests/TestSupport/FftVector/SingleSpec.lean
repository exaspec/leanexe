module

public import TestSupport.FftVector.Last

@[expose] public section

/-! The split computation with the public radix-two input and error bounds. -/

namespace FftVector.Single

open Wasm Library.Numerics.Fourier Library.Numerics.Fourier.Fft

def Fits (A : Plan) (x : Array Float) : Prop :=
  x.size = 2 * 2 ^ (A.m + 1) ∧ massOk x 0 x.size.toUInt64 = true

def prepare (back : Bool) (x : Array Float) := if back then Fft.conj x else x

def result (back : Bool) (x : Array Float) := if back then ifft x else fft x

def Accurate (A : Plan) (back : Bool) (x : Array Float) : Prop :=
  ∀ k < 2 ^ (A.m + 1), ApproxAt (result back x) k
    ((if back then Exact.ifft else Exact.fft) (A.m + 1) (sig x) k)
    ((if back then inverseRadius else radius) x (A.m + 1))

theorem full_length (A : Plan) : lengthFloat A.len = (UInt64.ofNat (2 ^ (A.m + 1))).toFloat := by
  have := A.cap
  rw [lengthFloat, Layout.len, nat_u (by omega), pow_succ]
  congr 1
  apply UInt64.toNat_inj.mp
  have size : UInt64.size = 2 ^ 64 := rfl
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]
  change 32 * 2 ^ A.m / 16 = 2 ^ A.m * 2
  omega

variable {A : Plan} {x : Array Float}

theorem Fits.maps (h : Fits A x) {e : Nat} (he : e < 2) :
    Maps A false (parity x A.m e) (parity (Fft.conj x) A.m e) := by
  intro i hi
  have small : x.size < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) A.small
    rw [h.1, pow_succ]
    omega
  rw [parity_sample _ _ hi, parity_sample _ _ hi]
  exact sample_conj h.1 small (by rw [pow_succ]; omega) _

theorem Fits.combines (h : Fits A x) (back : Bool) :
    Combines A back (core (parity (prepare back x) A.m 0) A.m)
      (core (parity (prepare back x) A.m 1) A.m) (result back x) := by
  intro i hi e he
  have hm := A.small
  have ht : i + e * 2 ^ A.m < 2 ^ (A.m + 1) := by
    rw [pow_succ]
    interval_cases e <;> simp <;> omega
  rw [← split_core _ (by omega) hi he]
  cases back
  · exact congrArg (fun z => sample z (i + e * 2 ^ A.m)) (fft_eq_bufs x _ h.1 (by omega) h.2)
  · rw [full_length]
    exact sample_ifft h.1 (by omega) h.2 ht

theorem Fits.accurate (h : Fits A x) (back : Bool) : Accurate A back x := by
  have bound : A.m + 1 ≤ 28 := by have := A.small; omega
  cases back
  · exact fft_radius x _ h.1 bound h.2
  · exact ifft_radius x _ h.1 bound h.2

end FftVector.Single
