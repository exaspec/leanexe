module

public import TestSupport.FftExtended.Direct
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

def GroupedDirect (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {m : ℕ}, m < 28 → xs.size = 2 * 2^m →
    (∀ v ∈ xs, CodeLib.IEEE64.Finite v.toBits) → (∑ j ∈ Finset.range (2^m), ‖sig xs j‖) ≤ 2^970 →
    let y := fft xs
    let z := ifft y
    Direct.Result bytes compiled.tables "grouped" "unGrouped" xs [] (96 * 2^m + 392) y z ∧
    z.size = xs.size ∧ FftBench.Roundtrip.Close m xs z

theorem groupedDirect {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact compiled.module dst bytes fmt) : GroupedDirect bytes := by
  intro xs m hm sz fin small
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  have ok := (roundtrip_ready _ _ sz hm.le fin small).1
  have sy : (fft xs).size = 2 * 2^m := fftWith_size _ _ _ _ sz (by omega) ok
  refine ⟨?_, roundtrip_complete _ _ sz hm.le fin small⟩
  refine Direct.result (F := compiled.grouped.bound) (G := compiled.unGrouped.bound)
    file ⟨rfl, rfl, rfl, rfl⟩ rfl compiled.grouped.trapFree compiled.unGrouped.trapFree rfl rfl
    (Ready.initial rfl compiled.initial) (by decide +kernel) (by decide +kernel)
    (tables_at [0, 1] (by decide) rfl) id Batch.doubles
    (groups xs (by omega)).1 (groups (fft xs) (by omega)).2 ?_
  exact (Nat.add_le_add (groupBounds xs hm sz).1 (groupBounds (fft xs) hm sy).2.1).trans (by omega)

#print axioms groupedDirect

end Library.Numerics.Fourier.Fft.Extended
