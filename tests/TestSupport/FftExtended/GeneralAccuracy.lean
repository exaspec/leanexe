module

public import TestSupport.FftExtended.Direct
public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.GeneralBudget

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open Bluestein (magnitude)
open CodeLib.IEEE64 (Finite)

namespace General

def Answer (bytes : ByteArray) (f g : String) (xs : Array Float) (tail : List Value) (n calls limit : ℕ)
    (err : ℝ → ℝ) : Prop :=
  ∃ y z : Array Float,
    Batch.Result bytes f [xs.map Float.toBits] tail y calls limit ∧
    Batch.Result bytes g [xs.map Float.toBits] tail z calls limit ∧
    Uniform y n (Exact.transform n (sig xs)) (magnitude xs n) (err (magnitude xs n)) ∧
    Uniform z n (Exact.inverseTransform n (sig xs)) (magnitude xs n / n)
      (normalizationError n (magnitude xs n) (err (magnitude xs n)))

def BluesteinAccuracy (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {n calls : ℕ}, 0 < n → n ≤ 2^27 → xs.size = 2*n →
    anyBudget n calls ≤ 65536 * 65535 → (∀ v ∈ xs, Finite v.toBits) → magnitude xs n ≤ 2^969 →
    Answer bytes "fastTransform" "fastInverse" xs [] n calls (anyBudget n calls) (Bluestein.bound n)

theorem blue_accuracy {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : BluesteinAccuracy bytes := by
  intro xs n calls hn cap sz room fin small
  obtain ⟨f,g⟩ := arbitrary file xs hn cap sz room
  exact ⟨_, _, f, g, Bluestein.complete hn cap sz fin small,
    Bluestein.inverse_complete hn cap sz fin small⟩

def MixedAccuracy (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a m calls : ℕ}, 0 < a → a*2^m ≤ 2^27 → xs.size = 2*(a*2^m) →
    mixedBudget a (2^m) calls ≤ 65536 * 65535 → (∀ v ∈ xs, Finite v.toBits) →
    magnitude xs (a*2^m) ≤ 2^969 →
    Answer bytes "fastMixed" "inverseMixed" xs [.i64 (UInt64.ofNat a), .i64 (UInt64.ofNat (2^m))]
      (a*2^m) calls (mixedBudget a (2^m) calls) (Mixed.error a m)

theorem mixed_accuracy {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : MixedAccuracy bytes := by
  intro xs a m calls ha cap sz room fin small
  obtain ⟨f,g⟩ := mixed file xs ha (by positivity) cap sz room
  exact ⟨_, _, f, g, Mixed.complete ha cap sz fin small, Mixed.inverse_complete ha cap sz fin small⟩

def Returns (bytes : ByteArray) (f g : String) (xs : Array Float) (tail : List Value) (n calls limit : ℕ)
    (err : ℝ → ℝ) : Prop :=
  ∃ y z : Array Float,
    Batch.Result bytes f [xs.map Float.toBits] tail y calls limit ∧
    Batch.Result bytes g [y.map Float.toBits] tail z calls limit ∧
    Uniform z n (sig xs) (magnitude xs n) (roundError n (magnitude xs n) err)

def BluesteinRound (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {n calls : ℕ}, 0 < n → n ≤ 2^27 → xs.size = 2*n →
    anyBudget n calls ≤ 65536 * 65535 → (∀ v ∈ xs, Finite v.toBits) → n * magnitude xs n ≤ 2^968 →
    Returns bytes "fastTransform" "fastInverse" xs [] n calls (anyBudget n calls) (Bluestein.bound n)

theorem blue_roundtrip {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : BluesteinRound bytes := by
  intro xs n calls hn cap sz room fin small
  have h := Bluestein.roundtrip hn cap sz fin small
  have size := (Bluestein.complete hn cap sz fin
    (input_small hn (Bluestein.nonnegative xs n) small)).size
  exact ⟨_, _, (arbitrary file xs hn cap sz room).1, (arbitrary file _ hn cap size room).2, h⟩

def MixedRound (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a m calls : ℕ}, 0 < a → a*2^m ≤ 2^27 → xs.size = 2*(a*2^m) →
    mixedBudget a (2^m) calls ≤ 65536 * 65535 → (∀ v ∈ xs, Finite v.toBits) →
    ((a*2^m : ℕ) : ℝ) * magnitude xs (a*2^m) ≤ 2^968 →
    Returns bytes "fastMixed" "inverseMixed" xs [.i64 (UInt64.ofNat a), .i64 (UInt64.ofNat (2^m))]
      (a*2^m) calls (mixedBudget a (2^m) calls) (Mixed.error a m)

theorem mixed_roundtrip {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : MixedRound bytes := by
  intro xs a m calls ha cap sz room fin small
  have h := Mixed.roundtrip ha cap sz fin small
  have size := (Mixed.complete ha cap sz fin
    (input_small (by positivity) (Bluestein.nonnegative xs _) small)).size
  exact ⟨_, _, (mixed file xs ha (by positivity) cap sz room).1,
    (mixed file _ ha (by positivity) cap size room).2, h⟩

#print axioms blue_accuracy
#print axioms mixed_accuracy
#print axioms blue_roundtrip
#print axioms mixed_roundtrip

def BluesteinDirect (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {n : ℕ}, 0 < n → n ≤ 2^27 → xs.size = 2*n →
    (∀ v ∈ xs, Finite v.toBits) → n * magnitude xs n ≤ 2^968 →
    let y := Bluestein.transform xs
    let z := Bluestein.inverse y
    Direct.Result bytes dual.tables "fastTransform" "fastInverse" xs []
      (2 * (184 * 2 ^ Nat.clog 2 (2*n-1) + 16*n + 784)) y z ∧
    Uniform z n (sig xs) (magnitude xs n) (roundError n (magnitude xs n) (Bluestein.bound n))

theorem blue_direct {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : BluesteinDirect bytes := by
  intro xs n hn cap sz fin small
  let y := Bluestein.transform xs
  have sy : y.size = 2*n := (Bluestein.complete hn cap sz fin
    (input_small hn (Bluestein.nonnegative xs n) small)).size
  refine ⟨?_, Bluestein.roundtrip hn cap sz fin small⟩
  refine Direct.result (F := dual.fastTransform.bound) (G := dual.fastInverse.bound)
    file ⟨rfl, rfl, rfl, rfl⟩ rfl dual.fastTransform.trapFree dual.fastInverse.trapFree rfl rfl
    (Ready.initial rfl dual.initial) (by decide +kernel) (by decide +kernel)
    (tables_at [0, 1] (by decide) rfl) id Batch.doubles (fast_eq xs) (fast_inverse_eq y) ?_
  rw [fast_inverse_budget, two_mul]
  exact Nat.add_le_add (any_bound xs n hn cap sz) (any_bound y n hn cap sy)

def MixedDirect (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a m : ℕ}, 0 < a → a*2^m ≤ 2^27 → xs.size = 2*(a*2^m) →
    (∀ v ∈ xs, Finite v.toBits) → ((a*2^m : ℕ) : ℝ) * magnitude xs (a*2^m) ≤ 2^968 →
    let u := UInt64.ofNat a
    let v := UInt64.ofNat (2^m)
    let n := a*2^m
    let y := Mixed.transform xs u v
    let z := Mixed.inverse y u v
    Direct.Result bytes dual.tables "fastMixed" "inverseMixed" xs [.i64 u, .i64 v]
      (2 * (64*n + 40*2^m + 392)) y z ∧
    Uniform z n (sig xs) (magnitude xs n) (roundError n (magnitude xs n) (Mixed.error a m))

theorem mixed_direct {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : MixedDirect bytes := by
  intro xs a m ha cap sz fin small
  let u := UInt64.ofNat a
  let v := UInt64.ofNat (2^m)
  let y := Mixed.transform xs u v
  have sy : y.size = 2*(a*2^m) := (Mixed.complete ha cap sz fin
    (input_small (by positivity) (Bluestein.nonnegative xs _) small)).size
  refine ⟨?_, Mixed.roundtrip ha cap sz fin small⟩
  refine Direct.result (F := dual.fastMixed.bound) (G := dual.inverseMixed.bound)
    file ⟨rfl, rfl, rfl, rfl⟩ rfl dual.fastMixed.trapFree dual.inverseMixed.trapFree rfl rfl
    (Ready.initial rfl dual.initial) (by decide +kernel) (by decide +kernel)
    (tables_at [0, 1] (by decide) rfl) (fun x => (x, u, v))
    (fun x => Batch.cons (Batch.doubles x) rfl (Batch.scalar (u, v)))
    (fast_mixed_eq xs u v (by omega)) (fast_inverse_mixed_eq y u v (by omega)) ?_
  rw [inverse_mixed_budget, two_mul]
  exact Nat.add_le_add (mixed_bound xs _ _ ha (by positivity) cap sz)
    (mixed_bound y _ _ ha (by positivity) cap sy)

#print axioms blue_direct
#print axioms mixed_direct

end General

end Library.Numerics.Fourier.Fft.Extended
