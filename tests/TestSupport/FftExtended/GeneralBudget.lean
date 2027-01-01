module

public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.GeneralBounds

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open Bluestein (magnitude)

namespace General

private theorem ready : Ready dual.module dual.tables (initialHeap dual.tables)
    dual.module.initialStore := Ready.initial rfl dual.initial

private theorem runtime : Verified.Runtime dual.module := ⟨rfl, rfl, rfl, rfl⟩

private theorem base : (initialHeap dual.tables).top.toNat = 4288 := by decide +kernel

private theorem pages : (dual.module.initialStore : Store Unit).memoryCap dual.module 0 = 65535 :=
  by decide +kernel

def BluesteinCalls (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {n calls : ℕ}, 0 < n → n ≤ 2^27 → xs.size = 2*n →
    anyBudget n calls ≤ 65536 * 65535 →
    Batch.Result bytes "fastTransform" [xs.map Float.toBits] [] (Bluestein.transform xs)
      calls (anyBudget n calls) ∧
    Batch.Result bytes "fastInverse" [xs.map Float.toBits] [] (Bluestein.inverse xs)
      calls (anyBudget n calls)

theorem arbitrary {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : BluesteinCalls bytes := by
  intro xs n calls hn cap sz room
  have charge : (initialHeap dual.tables).top.toNat +
      calls * (Batch.charge [xs.map Float.toBits] + dual.fastTransform.bound xs) ≤ anyBudget n calls := by
    simp only [base, anyBudget, Batch.charge, Array.size_map]
    have := any_bound xs n hn cap sz
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  rw [← fast_eq, ← fast_inverse_eq]
  constructor
  · exact Batch.tableResult (B := dual.fastTransform.bound) file runtime rfl
      dual.fastTransform.trapFree rfl ready (tables_at [0,1] (by decide) rfl)
      (Batch.doubles xs) charge (by rw [pages]; exact room)
  · exact Batch.tableResult (B := dual.fastInverse.bound) file runtime rfl
      dual.fastInverse.trapFree rfl ready (tables_at [0,1] (by decide) rfl)
      (Batch.doubles xs) (by rw [fast_inverse_budget]; exact charge) (by rw [pages]; exact room)

def MixedCalls (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a b calls : ℕ}, 0 < a → 0 < b → a*b ≤ 2 ^ 27 → xs.size = 2*(a*b) →
    mixedBudget a b calls ≤ 65536 * 65535 →
    let u := UInt64.ofNat a
    let v := UInt64.ofNat b
    Batch.Result bytes "fastMixed" [xs.map Float.toBits] [.i64 u, .i64 v]
      (Mixed.transform xs u v) calls (mixedBudget a b calls) ∧
    Batch.Result bytes "inverseMixed" [xs.map Float.toBits] [.i64 u, .i64 v]
      (Mixed.inverse xs u v) calls (mixedBudget a b calls)

theorem mixed {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact dual.module dst bytes fmt) : MixedCalls bytes := by
  intro xs a b calls ha hb cap sz room
  have fit : xs.size < 2^62 := by omega
  let args := Batch.cons (Batch.doubles xs) rfl (Batch.scalar (UInt64.ofNat a, UInt64.ofNat b))
  have charge : (initialHeap dual.tables).top.toNat + calls * (Batch.charge [xs.map Float.toBits]
      + dual.fastMixed.bound (xs,UInt64.ofNat a,UInt64.ofNat b)) ≤ mixedBudget a b calls := by
    simp only [base, mixedBudget, Batch.charge, Array.size_map]
    have := mixed_bound xs a b ha hb cap sz
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  dsimp only
  rw [← fast_mixed_eq _ _ _ fit, ← fast_inverse_mixed_eq _ _ _ fit]
  constructor
  · exact Batch.tableResult (B := dual.fastMixed.bound) file runtime rfl
      dual.fastMixed.trapFree rfl ready (tables_at [0,1] (by decide) rfl)
      args charge (by rw [pages]; exact room)
  · exact Batch.tableResult (B := dual.inverseMixed.bound) file runtime rfl
      dual.inverseMixed.trapFree rfl ready (tables_at [0,1] (by decide) rfl)
      args (by rw [inverse_mixed_budget]; exact charge) (by rw [pages]; exact room)

#print axioms arbitrary
#print axioms mixed

end General

end Library.Numerics.Fourier.Fft.Extended
