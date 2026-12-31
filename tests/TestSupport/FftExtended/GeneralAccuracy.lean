module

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
  have size : (Bluestein.transform xs).size = 2*n := by
    have e : magnitude xs n ≤ 2^969 := by
      have u := le_mul_of_one_le_left (Bluestein.nonnegative xs n)
        (show (1:ℝ) ≤ n by exact_mod_cast hn)
      exact u.trans (small.trans (pow_le_pow_right₀ (by norm_num) (by decide)))
    exact (Bluestein.complete hn cap sz fin e).size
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
  have e : magnitude xs (a*2^m) ≤ 2^969 := by
    have u := le_mul_of_one_le_left (Bluestein.nonnegative xs (a*2^m))
      (show (1:ℝ) ≤ ((a*2^m : ℕ) : ℝ) by exact_mod_cast (show 0 < a*2^m by positivity))
    exact u.trans (small.trans (pow_le_pow_right₀ (by norm_num) (by decide)))
  have size := (Mixed.complete ha cap sz fin e).size
  exact ⟨_, _, (mixed file xs ha (by positivity) cap sz room).1,
    (mixed file _ ha (by positivity) cap size room).2, h⟩

#print axioms blue_accuracy
#print axioms mixed_accuracy
#print axioms blue_roundtrip
#print axioms mixed_roundtrip

end General

end Library.Numerics.Fourier.Fft.Extended
