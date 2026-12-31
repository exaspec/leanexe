module

public import TestSupport.FftExtended.Session
public import Library.Numerics.Fourier.Fft.RoundRadius

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Optimization

namespace Library.Numerics.Fourier.Fft.Extended

def PlanAccuracy (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) (m timed : ℕ), m < 28 → xs.size = 2 * 2^m →
    budget (2^m) (timed+1) ≤ 65536 * 65535 → massOk xs 0 xs.size.toUInt64 = true →
    let p := prepare (UInt64.ofNat (2^m))
    let args := [p, xs.map Float.toBits]
    let cap := budget (2^m) (timed+1)
    let y := fft xs
    let z := ifft xs
    Batch.Result bytes "planned" args [] y (timed+1) cap ∧
    Batch.Result bytes "unPlanned" args [] z (timed+1) cap ∧
    (∀ k < 2^m, ApproxAt y k (Exact.fft m (sig xs) k) (radius xs m) ∧
      ApproxAt z k (Exact.ifft m (sig xs) k) (inverseRadius xs m)) ∧
    (massOk y 0 y.size.toUInt64 = true →
      Batch.Result bytes "unPlanned" [p, y.map Float.toBits] [] (ifft y) (timed+1) cap ∧
      ∀ k < 2^m, ApproxAt (ifft y) k (sig xs k) ((72*m+4) / 2^53 *
        (∑ j ∈ Finset.range (2^m), ‖sig xs j‖) + 2^m / 2^1070))

theorem accurate {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) : PlanAccuracy bytes := by
  intro xs m t hm sz room ok
  obtain ⟨_, _, _, fw, inv⟩ := runs file xs m t hm sz room
  refine ⟨fw, inv, fun k hk => ⟨fft_radius xs m sz hm.le ok k hk,
    ifft_radius xs m sz hm.le ok k hk⟩, fun accepted => ?_⟩
  have sy : (fft xs).size = 2 * 2^m := fftWith_size _ _ _ m sz (by omega) ok
  exact ⟨(runs file (fft xs) m t hm sy room).2.2.2.2, roundtrip_radius xs m sz hm.le ok accepted⟩

#print axioms accurate

end Library.Numerics.Fourier.Fft.Extended
