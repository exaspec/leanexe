module

public import Library.Numerics.Fourier.Fft.RoundAxes
public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.AxesBound

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open LeanExe.Dialect

def axesBudget (a b calls : ℕ) := 4288 + calls * (80 * 2^(a+b) + 40 * (2^a + 2^b) + 616)

theorem forward_cost (inv half : Array UInt64) (n : UInt64) (xs : Array Float) :
    axes.forward.bound (inv, half, n, xs) = axes.fftBatchWith.bound (inv, half, n, xs) := by
  rw [axes.forward.bound_eq, axes.fftBatchWith.bound_eq]

theorem inverse_cost (inv half : Array UInt64) (n : UInt64) (xs : Array Float) :
    axes.inverse.bound (inv, half, n, xs) = axes.fftBatchWith.bound (inv, half, n, xs) := by
  rw [axes.inverse.bound_eq, axes.fftBatchWith.bound_eq]

theorem rectangleBounds (xs : Array Float) {a b : ℕ} (ha : a ≤ 28) (hb : b ≤ 28)
    (sz : xs.size = 2 * 2 ^ b * 2 ^ a) :
    let args := (xs, UInt64.ofNat a, UInt64.ofNat b)
    let limit := 32 * xs.size + 40 * (2^a + 2^b) + 560
    axes.rectangle.bound args ≤ limit ∧ axes.rowsCols.bound args ≤ limit ∧
      axes.undoRows.bound args ≤ limit := by
  have hs := Rectangle.fits ha hb sz
  simp only [axes.rectangle.bound_eq, axes.rowsCols.bound_eq, axes.undoRows.bound_eq,
    axes.rectangleWith.bound_eq, axes.rowsColsWith.bound_eq, axes.undoRowsWith.bound_eq,
    one_shiftLeft a (by omega), one_shiftLeft b (by omega), axis_shape xs ha hb sz, ite_true,
    forward_cost, inverse_cost]
  refine ⟨all_cost xs hs ha hb fftBatch fftBatch_le, ?_, ?_⟩
  · exact all_cost xs hs ha hb (Partition.forward invPi halfPi) (by
      intro x hx m hm
      rw [Partition.forward_eq _ _ _ _ hx]
      exact fftBatch_le x hx hm)
  · exact all_cost xs hs ha hb (Partition.inverse invPi halfPi) (by
      intro x hx m hm
      rw [Partition.inverse_eq _ _ _ _ hx]
      exact ifftBatch_le x hx hm)

def RectangleCalls (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a b calls : ℕ}, a ≤ 28 → b ≤ 28 → xs.size = 2 * 2 ^ b * 2 ^ a →
    axesBudget a b calls ≤ 65536 * 65535 →
    let y := Rectangle.both (UInt64.ofNat (2^a)) (UInt64.ofNat (2^b)) xs
    let z := Rectangle.backward (UInt64.ofNat (2^a)) (UInt64.ofNat (2^b)) xs
    let args : List Value := [.i64 (UInt64.ofNat a), .i64 (UInt64.ofNat b)]
    Batch.Result bytes "rectangle" [xs.map Float.toBits] args y calls (axesBudget a b calls) ∧
    Batch.Result bytes "rowsCols" [xs.map Float.toBits] args y calls (axesBudget a b calls) ∧
    Batch.Result bytes "undoRows" [xs.map Float.toBits] args z calls (axesBudget a b calls)

theorem rectangleRuns {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact axes.module dst bytes fmt) : RectangleCalls bytes := by
  intro xs a b calls ha hb sz room
  have initial : Ready axes.module axes.tables (initialHeap axes.tables)
      axes.module.initialStore := Ready.initial rfl axes.initial
  have rt : Verified.Runtime axes.module := ⟨rfl, rfl, rfl, rfl⟩
  have base : (initialHeap axes.tables).top.toNat = 4288 := by decide +kernel
  have pages : (axes.module.initialStore : Store Unit).memoryCap axes.module 0 = 65535 :=
    by decide +kernel
  have arg := Batch.cons (Batch.doubles xs) rfl (Batch.scalar (UInt64.ofNat a, UInt64.ofNat b))
  have charge : ∀ cost ≤ 32 * xs.size + 40 * (2^a + 2^b) + 560,
      (initialHeap axes.tables).top.toNat + calls * (Batch.charge [xs.map Float.toBits] + cost) ≤
      axesBudget a b calls := by
    intro cost le
    have size : xs.size = 2 * 2 ^ (a+b) := by rw [sz, pow_add, mul_comm (2^a), mul_assoc]
    simp only [base, Batch.charge, axesBudget, Array.size_map]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  obtain ⟨r, f, i⟩ := rectangleBounds xs ha hb sz
  obtain ⟨er, ef, ei⟩ := axis_eq xs ha hb sz
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← er]
    exact Batch.tableResult (B := axes.rectangle.bound) file rt rfl axes.rectangle.trapFree
      rfl initial (tables_at [0, 1] (by decide) rfl) arg (charge _ r) (by rw [pages]; exact room)
  · rw [← ef]
    exact Batch.tableResult (B := axes.rowsCols.bound) file rt rfl axes.rowsCols.trapFree
      rfl initial (tables_at [0, 1] (by decide) rfl) arg (charge _ f) (by rw [pages]; exact room)
  · rw [← ei]
    exact Batch.tableResult (B := axes.undoRows.bound) file rt rfl axes.undoRows.trapFree
      rfl initial (tables_at [0, 1] (by decide) rfl) arg (charge _ i) (by rw [pages]; exact room)

#print axioms rectangleRuns

end Library.Numerics.Fourier.Fft.Extended
