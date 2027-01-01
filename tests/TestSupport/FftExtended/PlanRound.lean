module

public import TestSupport.FftExtended.Accuracy

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace Library.Numerics.Fourier.Fft.Held

open Extended (prepare)

def pairLimit (n : ℕ) := 4288 + 112*n + 392

def Pair (m : Module) (env : HostEnv Unit) (init fw inv : ℕ) (n : UInt64) (xs : Array Float)
    (limit : ℕ) : Prop :=
  Runs false env m init m.initialStore [.i64 n] fun store values =>
    ∃ (h : Heap) (p : UInt64), values.reverse = [.i64 p] ∧ h.At store ∧
      h.Owned store p (prepare n) ∧ h.top.toNat ≤ limit ∧
      Batch.Load m env [xs.map Float.toBits] h store fun before input ps =>
        before.Owned input p (prepare n) ∧ before.top.toNat ≤ limit ∧
        Runs false env m fw input (.i64 p :: ps).reverse fun mid spectrum =>
          ∃ (g : Heap) (q : UInt64), spectrum.reverse = [.i64 q] ∧ g.At mid ∧
            g.Owned mid p (prepare n) ∧ g.Owned mid q ((fft xs).map Float.toBits) ∧
            g.top.toNat ≤ limit ∧
            Runs false env m inv mid [.i64 q, .i64 p] fun last output =>
              ∃ l : Heap, l.At last ∧ l.Owned last p (prepare n) ∧
                Represent.owned l last output.reverse (ifft (fft xs)) ∧
                Represent.outside last output.reverse (ifft (fft xs)) (block mid p) ∧
                l.top.toNat ≤ limit

def PlanDirect (bytes : ByteArray) : Prop :=
  ∃ (dst : Module) (init fw inv : ℕ), Encoding.decode bytes = .ok dst ∧
    dst.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0} ∧
    dst.exports.find? (·.name == "prepare") = some {name := "prepare", funcIdx := init} ∧
    dst.exports.find? (·.name == "planned") = some {name := "planned", funcIdx := fw} ∧
    dst.exports.find? (·.name == "unPlanned") = some {name := "unPlanned", funcIdx := inv} ∧
    ∀ (env : HostEnv Unit) (xs : Array Float) {e : ℕ}, e < 28 → xs.size = 2 * 2^e →
      (∀ v ∈ xs, CodeLib.IEEE64.Finite v.toBits) → (∑ j ∈ Finset.range (2^e), ‖sig xs j‖) ≤ 2^970 →
      pairLimit (2^e) ≤ 65536 * 65535 →
      Pair dst env init fw inv (UInt64.ofNat (2^e)) xs (pairLimit (2^e)) ∧
      (ifft (fft xs)).size = xs.size ∧ FftBench.Roundtrip.Close e xs (ifft (fft xs))

theorem planDirect {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact Extended.compiled.module dst bytes fmt) : PlanDirect bytes := by
  have eq := file.equivalent
  have exports : dst.exports = Extended.compiled.module.exports := by rw [← eq.metadata]
  refine ⟨dst, 30, 26, 27, file.decoded, by rw [exports]; rfl, by rw [exports]; rfl,
    by rw [exports]; rfl, by rw [exports]; rfl, ?_⟩
  intro env xs e he sz fin small space
  have ok := (roundtrip_ready _ _ sz he.le fin small).1
  have sy : (fft xs).size = 2 * 2^e := fftWith_size _ _ _ _ sz (by omega) ok
  refine ⟨?_, roundtrip_complete _ _ sz he.le fin small⟩
  have rt : Verified.Runtime Extended.compiled.module := ⟨rfl, rfl, rfl, rfl⟩
  have f := (Extended.groupBounds xs he sz).2.2.1
  have i := (Extended.groupBounds (fft xs) he sy).2.2.2
  unfold pairLimit at space ⊢
  apply (construct eq env he (by omega)).mono
  rintro s vals ⟨h, p, value, ready, held, pages, top⟩
  refine ⟨h, p, value, ready, held, by omega, ?_⟩
  apply input eq rt env _ ready pages.le (by unfold Heap.Within; rw [Array.size_map, pages]; omega)
  intro a loaded growth
  rw [Array.size_map] at growth
  have own := (loaded.ownedKeep _ _ held).1
  have cap := (memoryCap_congr loaded.caps dst 0).trans pages
  refine ⟨own, by omega, (invoke (B := Extended.compiled.planned.bound) (x := xs) eq
    Extended.compiled.planned.trapFree env loaded.at_ own loaded.owned.borrowed cap.le
    (by unfold Heap.Within; rw [cap]; omega)).mono ?_⟩
  rintro mid spectrum ⟨g, next, rise, kept, result, _, caps⟩
  rw [(Extended.plans xs he sz).1] at result
  obtain ⟨q, val, ys⟩ : ∃ q, spectrum.reverse = [.i64 q] ∧
    g.Owned mid q ((fft xs).map Float.toBits) := result
  have cap' := (memoryCap_congr caps dst 0).trans cap
  refine ⟨g, q, val, next, kept, ys, by omega,
    (invoke (B := Extended.compiled.unPlanned.bound) (x := fft xs) eq
      Extended.compiled.unPlanned.trapFree env next kept ys.borrowed cap'.le
      (by unfold Heap.Within; rw [cap']; omega)).mono ?_⟩
  rintro last out ⟨l, done, used, final, output, apart, _⟩
  rw [(Extended.plans (fft xs) he sy).2] at output apart
  exact ⟨l, done, final, output, apart, by omega⟩

#print axioms planDirect

end Library.Numerics.Fourier.Fft.Held
