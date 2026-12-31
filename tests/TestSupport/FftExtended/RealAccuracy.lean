module

public import TestSupport.FftExtended.Direct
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

set_option exponentiation.threshold 1024 in
private theorem bins_size {xs : Array Float} {m : ℕ} (hm : m < 28) (sz : xs.size = 2 * 2^m)
    (fin : ∀ v ∈ xs, CodeLib.IEEE64.Finite v.toBits) (small : 2^m * Packed.sampleMass xs ≤ 2^995) :
    (Packed.recover invPi halfPi (fft xs)).size = 2 * (2^m+1) := by
  have pos : 0 ≤ Packed.sampleMass xs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have cap := (show Packed.sampleMass xs ≤ 2^m * Packed.sampleMass xs from
    le_mul_of_one_le_left pos (one_le_pow₀ (by norm_num))).trans small
  exact Packed.recover_complete hm sz fin (cap.trans (by norm_num))

theorem realRoundtrip {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact packed.module dst bytes fmt) : RealRound bytes := by
  intro xs m calls hm sz room inv fin small
  have sy := bins_size hm sz fin small
  exact ⟨(realRuns file xs hm sz room).1, (restoreRuns file _ hm sy inv).1, sy,
    Packed.roundtrip hm sz fin small⟩

#print axioms realRoundtrip

def RealDirect (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {m : ℕ}, m < 28 → xs.size = 2 * 2^m →
    (∀ v ∈ xs, CodeLib.IEEE64.Finite v.toBits) → 2^m * Packed.sampleMass xs ≤ 2^995 →
    let y := Packed.recover invPi halfPi (fft xs)
    let z := Packed.restore y
    Direct.Result bytes packed.tables "real" "inverseReal" xs [] (128 * 2^m + 520) y z ∧
    y.size = 2 * (2^m+1) ∧ z.size = xs.size ∧ ∀ k < 2^m, ApproxAt z k (sig xs k)
      (Packed.restoreError m ((2^m+1) * Packed.sampleMass xs) (Packed.bound xs m))

theorem realDirect {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact packed.module dst bytes fmt) : RealDirect bytes := by
  intro xs m hm sz fin small
  let y := Packed.recover invPi halfPi (fft xs)
  have sy : y.size = 2 * (2^m+1) := bins_size hm sz fin small
  have hp : 2 ^ m < 2 ^ 28 := Nat.pow_lt_pow_right (by decide) hm
  refine ⟨?_, sy, Packed.roundtrip hm sz fin small⟩
  refine Direct.result (F := packed.real.bound) (G := packed.inverseReal.bound)
    file ⟨rfl, rfl, rfl, rfl⟩ rfl packed.real.trapFree packed.inverseReal.trapFree rfl rfl
    (Ready.initial rfl packed.initial) (by decide +kernel) (by decide +kernel)
    (tables_at [0, 1] (by decide) rfl) id Batch.doubles
    (real_eq xs (by omega)) (inv_eq y (by omega)) ?_
  exact Nat.add_le_add (real_bound xs hm sz) (inv_bound y hm sy) |>.trans (by omega)

#print axioms realDirect

end Library.Numerics.Fourier.Fft.Extended
