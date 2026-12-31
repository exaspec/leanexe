module

public import TestSupport.FftExtended.AxesProof

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Optimization

namespace Library.Numerics.Fourier.Fft.Extended
open Rectangle

def RectangleInverse (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a b calls : ℕ}, a ≤ 28 → b ≤ 28 → xs.size = 2 * 2^b * 2^a →
    axesBudget a b calls ≤ 65536 * 65535 → (∀ v ∈ xs, CodeLib.IEEE64.Finite v.toBits) →
    let args := [Value.i64 (UInt64.ofNat a), Value.i64 (UInt64.ofNat b)]
    let y := backward (UInt64.ofNat (2^a)) (UInt64.ofNat (2^b)) xs
    Batch.Result bytes "undoRows" [xs.map Float.toBits] args y calls (axesBudget a b calls) ∧
    (volume a b xs ≤ 2^996 ∨ y ≠ #[] →
      y.size = xs.size ∧ ∀ p < 2^a, ∀ q < 2^b,
        ApproxAt (blockOf y (2^b) p) q (Exact.ifft2 a b (fun i => sig (blockOf xs (2^b) i)) p q)
          (backwardBound a b (volume a b xs) 0))

theorem inverseAccurate {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact axes.module dst bytes fmt) : RectangleInverse bytes := by
  intro xs a b calls ha hb sz room fin
  exact ⟨(rectangleRuns file xs ha hb sz room).2.2, Rectangle.inverse_complete ha hb sz fin⟩

#print axioms inverseAccurate

end Library.Numerics.Fourier.Fft.Extended
