module

public import TestSupport.Batch
public import Library.Numerics.Reductions.Word.Compiled
public import Examples.SumArray.Compiled
public import Verified.Examples.Fold

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization

namespace Translation.Bench

def heapLimit (words timed : Nat) := 4096 + (timed + 1) * (8 * words + 56)

structure Sample where
  words : Nat
  timed : Nat
  fits : heapLimit words timed ≤ 65536 * 65535

def short : Sample := ⟨4096, 256, by decide +kernel⟩
def long : Sample := ⟨131072, 32, by decide +kernel⟩
def extra : Sample := ⟨131072, 16, by decide +kernel⟩

def Sample.check (sample : Sample) (bytes : ByteArray) (name : String)
    (xs : Array UInt64) (tail : List Value) (y : UInt64) :=
  Batch.Result bytes name [xs] tail y (sample.timed + 1) (heapLimit sample.words sample.timed)

structure Start (m : Module) : Prop where
  runtime : Verified.Runtime m
  alloc : m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0}
  ready : Ready m [] (initialHeap []) m.initialStore
  cap : (m.initialStore : Store Unit).memoryCap m 0 = 65535

variable {m dst : Module} {bytes : ByteArray} {fmt : OutputFormat}

theorem wordBatch {α : Type} [Represent α] (file : Artifact m dst bytes fmt) (start : Start m)
    {name : String} {idx : Nat} {f : α → UInt64} {B : α → Nat} {x : α}
    (call : ImplementsA false m idx f (fun _ _ _ => True)
      (fun a h _ h' _ => h'.top.toNat ≤ h.top.toNat + B a))
    (index : m.exports.find? (·.name == name) = some {name, funcIdx := idx})
    (zero : B x = 0) {xs : Array UInt64} {tail : List Value} (args : Batch.Args x [xs] tail)
    {sample : Sample} (size : xs.size ≤ sample.words) :
    sample.check bytes name xs tail (f x) := by
  refine Batch.result (B := B) file start.runtime start.alloc
    (file.equivalent.heapEntry call) index start.ready args (fun _ _ _ => trivial) ?_ ?_
  · rw [zero, Nat.add_zero]
    change 4096 + (sample.timed + 1) * (8 * xs.size + 56 + 0) ≤ heapLimit _ _
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rw [start.cap]
    exact sample.fits

open Library.Numerics.Reductions.Word

def Reductions (data : ByteArray) : Prop :=
  ∀ (s : Sample) (xs : Array UInt64), xs.size ≤ s.words →
    s.check data "sumArray" xs [] (sumArray xs) ∧
    s.check data "productArray" xs [] (productArray xs) ∧
    s.check data "xorArray" xs [] (xorArray xs)

theorem reductions (file : Artifact compiled.module dst bytes fmt) : Reductions bytes := by
  have start : Start compiled.module :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, Ready.initial rfl compiled.initial, by decide +kernel⟩
  intro s xs size
  exact ⟨wordBatch file start compiled.sumArray.trapFree rfl
      (compiled.sumArray.bound_eq xs) (Batch.words xs) size,
    wordBatch file start compiled.productArray.trapFree rfl
      (compiled.productArray.bound_eq xs) (Batch.words xs) size,
    wordBatch file start compiled.xorArray.trapFree rfl
      (compiled.xorArray.bound_eq xs) (Batch.words xs) size⟩

open Examples.SumArray

def Folds (data : ByteArray) : Prop :=
  ∀ (s : Sample) (xs : Array UInt64), xs.size ≤ s.words →
    s.check data "productArray" xs [] (productArray xs) ∧
    s.check data "xorArray" xs [] (xorArray xs)

theorem folds (file : Artifact compiledFolds.module dst bytes fmt) : Folds bytes := by
  have start : Start compiledFolds.module :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, Ready.initial rfl compiledFolds.initial, by decide +kernel⟩
  intro s xs size
  exact ⟨wordBatch file start compiledFolds.productArray.trapFree rfl
      (compiledFolds.productArray.bound_eq xs) (Batch.words xs) size,
    wordBatch file start compiledFolds.xorArray.trapFree rfl
      (compiledFolds.xorArray.bound_eq xs) (Batch.words xs) size⟩

open Verified.Examples

def FoldRuns (data : ByteArray) : Prop :=
  ∀ (s : Sample) (xs : Array UInt64) (seed : UInt64), xs.size ≤ s.words →
    s.check data "words" xs [.i64 seed] (Fold.words xs seed) ∧
    s.check data "calls" xs [] (Fold.calls xs)

theorem foldRuns (file : Artifact Fold.compiled.module dst bytes fmt) : FoldRuns bytes := by
  have start : Start Fold.compiled.module :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, Ready.initial rfl Fold.compiled.initial, by decide +kernel⟩
  intro s xs seed size
  exact ⟨wordBatch file start Fold.compiled.words.trapFree rfl
      (Fold.compiled.words.bound_eq xs seed) (Batch.cons (Batch.words xs) rfl (Batch.scalar seed)) size,
    wordBatch file start Fold.compiled.calls.trapFree rfl
      (Fold.compiled.calls.bound_eq xs) (Batch.words xs) size⟩

#print axioms short
#print axioms long
#print axioms extra
#print axioms wordBatch
#print axioms reductions
#print axioms folds
#print axioms foldRuns

end Translation.Bench
