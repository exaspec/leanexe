module

public import TestSupport.FftExtended.Direct
public import Library.Numerics.Fourier.Fft.RoundAxes
public import TestSupport.FftExtended.Correct
public import TestSupport.FftTiming
public import TestSupport.FftExtended.AxesBudget

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime
open Library.Numerics.Float64.Trig (invPi halfPi)

namespace Library.Numerics.Fourier.Fft.Extended

open LeanExe.Dialect

open Rectangle

def RectangleAccuracy (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a b calls : ℕ}, a ≤ 28 → b ≤ 28 → xs.size = 2 * 2 ^ b * 2 ^ a →
    axesBudget a b calls ≤ 65536 * 65535 → (∀ y ∈ xs, CodeLib.IEEE64.Finite y.toBits) →
    2 ^ (a+b) * volume a b xs ≤ 2 ^ 993 →
    let args : List Value := [.i64 (UInt64.ofNat a), .i64 (UInt64.ofNat b)]
    let budget := axesBudget a b calls
    ∃ y z : Array Float,
      Batch.Result bytes "rectangle" [xs.map Float.toBits] args y calls budget ∧
      Batch.Result bytes "rowsCols" [xs.map Float.toBits] args y calls budget ∧
      Batch.Result bytes "undoRows" [y.map Float.toBits] args z calls budget ∧
      y.size = xs.size ∧ z.size = xs.size ∧ ∀ p < 2 ^ a, ∀ q < 2 ^ b,
        ApproxAt (blockOf y (2 ^ b) p) q
          (Exact.fft2 a b (fun i => sig (blockOf xs (2 ^ b) i)) p q)
          (rectangleRadius a b (blockOf xs (2 ^ b))) ∧
        ApproxAt (blockOf z (2 ^ b) p) q (sig (blockOf xs (2 ^ b) p) q) (roundBound a b xs)

theorem rectangleCorrect {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact axes.module dst bytes fmt) : RectangleAccuracy bytes := by
  intro xs a b calls ha hb sz room fin small
  let y := both (UInt64.ofNat (2^a)) (UInt64.ofNat (2^b)) xs
  have sy : y.size = xs.size := Rectangle.complete xs ha hb sz fin (round_safe ha hb small).1
  have ne : y ≠ #[] := by
    intro bad
    rw [bad, Array.size_empty, sz] at sy
    exact (by positivity : 0 < 2 * 2 ^ b * 2 ^ a).ne sy
  have h := Rectangle.pass xs ha hb sz ne
  have r := Rectangle.roundtrip ha hb sz fin small
  have f := rectangleRuns file xs ha hb sz room
  have i := rectangleRuns file y ha hb (sy.trans sz) room
  exact ⟨y, _, f.1, f.2.1, i.2.2, sy, r.1, fun p hp q hq => ⟨h.2 p hp q hq, r.2 p hp q hq⟩⟩

#print axioms rectangleCorrect

def RectangleDirect (bytes : ByteArray) : Prop :=
  ∀ (xs : Array Float) {a b : ℕ}, a ≤ 28 → b ≤ 28 → xs.size = 2 * 2^b * 2^a →
    (∀ v ∈ xs, CodeLib.IEEE64.Finite v.toBits) → 2^(a+b) * volume a b xs ≤ 2^993 →
    let tail := [Value.i64 (UInt64.ofNat a), Value.i64 (UInt64.ofNat b)]
    let h := UInt64.ofNat (2^a)
    let w := UInt64.ofNat (2^b)
    let y := both h w xs
    let z := backward h w y
    let limit := 2 * (32 * xs.size + 40 * (2^a + 2^b) + 560)
    Direct.Result bytes axes.tables "rectangle" "undoRows" xs tail limit y z ∧
    Direct.Result bytes axes.tables "rowsCols" "undoRows" xs tail limit y z ∧
    y.size = xs.size ∧ z.size = xs.size ∧ ∀ i < 2^a, ∀ j < 2^b,
      ApproxAt (blockOf z (2^b) i) j (sig (blockOf xs (2^b) i) j) (roundBound a b xs)

theorem rectangleDirect {dst : Module} {bytes : ByteArray} {fmt : OutputFormat}
    (file : Artifact axes.module dst bytes fmt) : RectangleDirect bytes := by
  intro xs a b ha hb sz fin small
  let u := UInt64.ofNat a
  let v := UInt64.ofNat b
  let y := both (UInt64.ofNat (2^a)) (UInt64.ofNat (2^b)) xs
  have sy : y.size = xs.size := Rectangle.complete xs ha hb sz fin (round_safe ha hb small).1
  obtain ⟨er, ef, _⟩ := axis_eq xs ha hb sz
  have ei := (axis_eq y ha hb (sy.trans sz)).2.2
  obtain ⟨r, f, _⟩ := rectangleBounds xs ha hb sz
  have i := (rectangleBounds y ha hb (sy.trans sz)).2.2
  rw [sy] at i
  have args := fun x => Batch.cons (Batch.doubles x) rfl (Batch.scalar (u, v))
  refine ⟨?_, ?_, sy, Rectangle.roundtrip ha hb sz fin small⟩
  · refine Direct.result (F := axes.rectangle.bound) (G := axes.undoRows.bound)
      file ⟨rfl, rfl, rfl, rfl⟩ rfl axes.rectangle.trapFree axes.undoRows.trapFree rfl rfl
      (Ready.initial rfl axes.initial) (by decide +kernel) (by decide +kernel)
      (tables_at [0, 1] (by decide) rfl) (fun x => (x, u, v)) args er ei ?_
    rw [two_mul]
    exact Nat.add_le_add r i
  · refine Direct.result (F := axes.rowsCols.bound) (G := axes.undoRows.bound)
      file ⟨rfl, rfl, rfl, rfl⟩ rfl axes.rowsCols.trapFree axes.undoRows.trapFree rfl rfl
      (Ready.initial rfl axes.initial) (by decide +kernel) (by decide +kernel)
      (tables_at [0, 1] (by decide) rfl) (fun x => (x, u, v)) args ef ei ?_
    rw [two_mul]
    exact Nat.add_le_add f i

#print axioms rectangleDirect

end Library.Numerics.Fourier.Fft.Extended
