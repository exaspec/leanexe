module

public import TestSupport.Numerical.Replacement
public import TestSupport.Batch

@[expose] public section

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization

namespace Performance.Numerical

def words (x : Array Float32) := x.map fun f => f.toBits.toUInt64

def inputs (x y b : Array Float32) := [words x, words y, words b]

def limit (x y b : Array Float32) (width count : Nat) :=
  4096 + count * (8 * (x.size + y.size + b.size + width) + 224)

def Batches (file : ByteArray) : Prop :=
  (∀ (x g b : Array Float32) (d : UInt64) (nf : Float32) (count : Nat),
    limit x g b d.toNat count ≤ 65536 * 65535 →
    Batch.Result file "layerNorm32" (inputs x g b) [.i64 d, .f32 nf.toBits]
      (Demos.Gpt32.layerNorm32 x g b d nf) count (limit x g b d.toNat count)) ∧
  (∀ (x w b : Array Float32) (k m : UInt64) (count : Nat),
    limit x w b m.toNat count ≤ 65536 * 65535 →
    Batch.Result file "linear32" (inputs x w b) [.i64 k, .i64 m]
      (Demos.Gpt32.linear32 x w b k m) count (limit x w b m.toNat count))

theorem args {α : Type} [Scalar α] (x y b : Array Float32) (tail : α) :
    Batch.Args (x, y, b, tail) (inputs x y b) (Scalar.values tail) :=
  Batch.cons (Batch.floats x) rfl (Batch.cons (Batch.floats y) rfl
    (Batch.cons (Batch.floats b) rfl (Batch.scalar tail)))

theorem within (x y b : Array Float32) (width count : Nat) :
    4096 + count * (Batch.charge (inputs x y b) + (8 * width + 56)) ≤ limit x y b width count := by
  unfold limit
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simp only [inputs, words, Batch.charge, Array.size_map]
  omega

structure Start (m : Module) : Prop where
  runtime : Verified.Runtime m
  alloc : m.exports.find? (·.name == "alloc") = some {name := "alloc", funcIdx := 0}
  norm : m.exports.find? (·.name == "layerNorm32") = some {name := "layerNorm32", funcIdx := 4}
  linear : m.exports.find? (·.name == "linear32") = some {name := "linear32", funcIdx := 5}
  ready : Ready m [] (initialHeap []) m.initialStore
  cap : (m.initialStore : Store Unit).memoryCap m 0 = 65535

theorem batches {src m : Module} {bytes : ByteArray} (file : Artifact src m bytes)
    (start : Start src) (entries : Entries m) : Batches bytes := by
  constructor
  · intro x g b d nf count fits
    exact Batch.result (B := costNorm) file start.runtime start.alloc entries.norm.trapFree
      start.norm start.ready (args x g b (d, nf)) (fun _ _ h => h) (within x g b d.toNat count)
      (by rw [start.cap]; exact fits)
  · intro x w b k m count fits
    exact Batch.result (B := costLinear) file start.runtime start.alloc entries.linear.trapFree
      start.linear start.ready (args x w b (k, m)) (fun _ _ h => h) (within x w b m.toNat count)
      (by rw [start.cap]; exact fits)

theorem originalStart : Start source :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    Ready.initial rfl Demos.Gpt32.Verified.compiled.initial, by decide +kernel⟩

theorem sharedStart : Start compiled.module :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    Ready.initial rfl compiled.initial, by decide +kernel⟩

theorem originalBatches {m : Module} {bytes : ByteArray} (file : Artifact source m bytes) :
    Batches bytes :=
  batches file originalStart (baseline file)

theorem sharedBatches {m : Module} {bytes : ByteArray} (file : Artifact compiled.module m bytes) :
    Batches bytes :=
  batches file sharedStart (candidate file)

#print axioms originalBatches
#print axioms sharedBatches

end Performance.Numerical
