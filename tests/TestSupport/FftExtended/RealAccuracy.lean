module

public import TestSupport.FftExtended.RealBudget

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Optimization
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

def RealRound (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {m calls : ℕ}, m < 28 → xs.size = 2 * 2^m →
    realBudget m calls ≤ 65536 * 65535 → invBudget m calls ≤ 65536 * 65535 →
    (∀ v ∈ xs, CodeLib.IEEE64.Finite v.toBits) → 2^m * Packed.sampleMass xs ≤ 2^995 →
    let y := Packed.recover invPi halfPi (fft xs)
    let z := Packed.restore y
    Batch.Result bytes "real" [xs.map Float.toBits] [] y calls (realBudget m calls) ∧
    Batch.Result bytes "inverseReal" [y.map Float.toBits] [] z calls (invBudget m calls) ∧
    y.size = 2 * (2^m+1) ∧ z.size = xs.size ∧ ∀ k < 2^m, ApproxAt z k (sig xs k)
      (Packed.restoreError m ((2^m+1) * Packed.sampleMass xs) (Packed.bound xs m))

theorem realRoundtrip {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact packed.module dst bytes fmt) : RealRound bytes := by
  intro xs m calls hm sz room inv fin small
  obtain ⟨f, spec⟩ := realRuns file xs hm sz room
  have h := Packed.roundtrip hm sz fin small
  have ne : Packed.recover invPi halfPi (fft xs) ≠ #[] := by
    intro bad
    have wrong := h.1
    rw [bad, show Packed.restore #[] = #[] from rfl, Array.size_empty, sz] at wrong
    exact (by positivity : 0 < 2 * 2^m).ne wrong
  have sy := (spec ne).1
  exact ⟨f, (restoreRuns file _ hm sy inv).1, sy, h⟩

#print axioms realRoundtrip

end Library.Numerics.Fourier.Fft.Extended
