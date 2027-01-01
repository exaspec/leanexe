module

public import Library.Numerics.Fourier.Fft.GeneralRound
public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.GeneralCorrect
public import TestSupport.FftExtended.Dual

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open LeanExe.Dialect

theorem fast_mixed_eq (xs : Array Float) (a b : UInt64) (hs : xs.size < 2 ^ 62) :
    fastMixed xs a b = Mixed.transform xs a b := by
  simp only [fastMixed, fastMixedWith, Mixed.transform, Mixed.mixedWith,
    Partition.forward_eq _ _ _ (Rectangle.transpose b a xs)
      (by rw [Rectangle.size (by omega)]; exact hs)]

theorem fast_inverse_eq (xs : Array Float) : fastInverse xs = Bluestein.inverse xs :=
  congrArg Reflection.normalize (fast_eq xs)

theorem fast_inverse_mixed_eq (xs : Array Float) (a b : UInt64) (hs : xs.size < 2 ^ 62) :
    inverseMixed xs a b = Mixed.inverse xs a b :=
  congrArg Reflection.normalize (fast_mixed_eq xs a b hs)

theorem fast_inverse_budget (xs : Array Float) :
    dual.fastInverse.bound xs = dual.fastTransform.bound xs := by
  rw [dual.fastInverse.bound_eq, dual.fastInverseWith.bound_eq, dual.fastTransform.bound_eq]

theorem inverse_mixed_budget (xs : Array Float) (a b : UInt64) :
    dual.inverseMixed.bound (xs,a,b) = dual.fastMixed.bound (xs,a,b) := by
  rw [dual.inverseMixed.bound_eq, dual.inverseMixedWith.bound_eq, dual.fastMixed.bound_eq]

#print axioms fast_inverse_eq
#print axioms fast_inverse_mixed_eq

end Library.Numerics.Fourier.Fft.Extended
