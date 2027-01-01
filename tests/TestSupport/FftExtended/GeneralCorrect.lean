module

public import TestSupport.FftExtended.Correct
public import Library.Numerics.Fourier.Fft.Arbitrary
public import TestSupport.FftTiming
public import TestSupport.FftExtended.Dual

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open Bluestein LeanExe.Dialect

theorem fast_eq (xs : Array Float) : fastTransform xs = Bluestein.transform xs := by
  let n := xs.size.toUInt64 / 2
  have body (positive : 0 < n) (cap : n ≤ 134217728) :
      fastRun invPi halfPi xs n (padding n) = Bluestein.run invPi halfPi xs n (padding n) := by
    have hn : 0 < n.toNat := UInt64.lt_iff_toNat_lt.mp positive
    have hs : n.toNat ≤ 2 ^ 27 := UInt64.le_iff_toNat_le.mp cap
    let m := Nat.clog 2 (2*n.toNat - 1)
    obtain ⟨hp, hm, _⟩ := pad hn hs
    rw [show UInt64.ofNat n.toNat = n by simp] at hp
    have hl : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
    let N := UInt64.ofNat (2 ^ m)
    let p := phases invPi halfPi n N
    let y := premultiply n N xs p
    have sy : y.size = 2 * 2 ^ m := length (by omega) _
    have sp : p.size = 2 * 2 ^ m := length (by omega) _
    have sq (u v : Array Float) : (multiply N u v).size = 2 * 2 ^ m := length (by omega) _
    have ge (x : Array Float) (h : x.size < 2 ^ 30) : groupWith invPi halfPi x = fftWith invPi halfPi x :=
      (groups x h).1
    have ie (x : Array Float) (h : x.size < 2 ^ 30) : unGroupWith invPi halfPi x = ifftWith invPi halfPi x :=
      (groups x h).2
    rw [hp]
    change fastRun invPi halfPi xs n N = Bluestein.run invPi halfPi xs n N
    simp only [fastRun, Bluestein.run]
    rw [ge y (by omega), ie p (by omega)]
    have gm (u v : Array Float) := ge (multiply N u v) (by rw [sq]; omega)
    simp only [gm]
    rfl
  unfold fastTransform fastWith Bluestein.transform
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact body h.1.1.2 h.1.2
  · rfl

#print axioms fast_eq

end Library.Numerics.Fourier.Fft.Extended
