# Heap growth for an optimized array call

The [insertion sort theorem](../../Library/Sorting/Insertion/Compiled.lean) applies when the input array is already in memory.  Starting with the initial store also requires a call to `alloc` and the host's writes of the array length and its words.

For an input of `n` words in a fresh instance, placing the array raises the heap pointer by exactly `8n + 56` bytes.  Sorting raises it by at most another `80n + 72`.  The total bound of `88n + 128` bytes fits the declared memory limit for every array of at most 48,805,653 words.  On the 4,096-word [benchmark input](counts.md) the bound is 360,576 bytes, including 32,824 for placement.  This bound concerns the allocator's heap pointer.  The engine also needs memory for its own data and code.

The proof checks both export indices in the decoded file.  [Module equivalence](../../Verified/Memory/Transfer.lean) carries the [allocator proof](../../LeanExe/Pipeline/RuntimeSpec.lean) to the optimized module.  The [host model](../../Verified/Examples/HostArrays.lean) supplies the writes and layout.  With the transferred sorting theorem, these proofs establish that both calls return without a trap, the result equals Lean's merge sort, and the caller can still read the input.  The [Wasmtime host](../../hosts/wasmtime-host.c) implements the writes outside the model.

## Checked example

After `make build` and `make file-opt-libsort OPT=runtime`, the command `tests/axioms.sh build/optimized/Oruntime/Run.lean` checks the following example saved as `Run.lean` beside `libsort.wasm`.  The first part applies to any such call with a borrowed array of words and a represented result.  The size restriction appears only in the proof from the initial store.  The transferred `CallSpec` keeps its original premises for a call from any ready store.

```lean
import Verified.Memory.Optimized
import Verified.Examples.HostArrays
import Library.Sorting.Insertion.Compiled

open Wasm Verified Verified.Memory LeanExe.Pipeline LeanExe.Optimization
open Verified.Examples.HostArrays LeanExe.Runtime

namespace ArrayEntry

theorem initial {m n : Module} (eq : Equivalent m n) {σ : Type} [Inhabited σ] :
    (m.initialStore : Store σ) = n.initialStore := by
  have size : n.funcs.length = m.funcs.length := by
    simpa only [List.length_map] using congrArg List.length eq.frames
  rw [← eq.metadata]
  unfold Wasm.Module.initialStore
  dsimp only
  rw [size]

def Result {β : Type} [Represent β] (m : Module) (tables : List (Array UInt64))
    (e : Nat) (result : β) (bound : Nat) (env : HostEnv Unit) (xs : Array UInt64) : Prop :=
  let heap := initialHeap tables
  let store : Store Unit := m.initialStore
  let a := place heap store xs
  Runs false env m 0 store [.i64 (arrayBytes xs.size)] (fun final out =>
    final = heap.allocateStore store (allocSize (arrayBytes xs.size)) 1 ∧
      out = [.i64 a.ptr] ∧ writeArray final a.ptr xs = a.store) ∧
  a.ptr.toNat = heap.top.toNat + 48 ∧
  a.heap.top.toNat = heap.top.toNat + 8 * xs.size + 56 ∧
  Ready m tables a.heap a.store ∧ a.heap.Within a.store m bound ∧
  Runs false env m e a.store [.i64 a.ptr] fun final out =>
    ∃ heap' : Heap, Represent.owned heap' final out.reverse result ∧
      Ready m tables heap' final ∧
      heap'.Borrowed final a.ptr xs ∧
      (∀ p ws, a.heap.Borrowed a.store p ws → heap'.Borrowed final p ws) ∧
      (∀ r, a.heap.Region r → 0 < r.2 →
        (∀ i, r.1 ≤ i → i < r.1 + r.2 → final.mem.bytes i = a.store.mem.bytes i) ∧
          heap'.Region r) ∧
      (∀ r, a.heap.Region r → 0 < r.2 → Represent.outside final out.reverse result r) ∧
      heap'.top.toNat ≤ a.heap.top.toNat + bound ∧
      heap'.top.toNat ≤ heap.top.toNat + (8 * xs.size + 56 + bound)

theorem run {β : Type} [Represent β] {m n : Module} (eq : Equivalent m n)
    (rt : Verified.Runtime m) {tables : List (Array UInt64)} {e : Nat}
    {f : Array UInt64 → β} {B : Array UInt64 → Nat}
    (spec : CallSpec n tables e f B)
    (hR : Ready m tables (initialHeap tables) m.initialStore)
    (env : HostEnv Unit) (xs : Array UInt64)
    (room : (initialHeap tables).Within (m.initialStore : Store Unit) m
      (8 * xs.size + 56 + B xs)) :
    Result n tables e (f xs) (B xs) env xs := by
  unfold Result
  rw [← initial eq]
  intro heap store a
  have ready : Ready m tables heap store := hR
  have cap := ready.2.1
  have h : heap.top.toNat + (8 * xs.size + 56 + B xs) ≤ 65536 * store.memoryCap m 0 := room
  have hs : xs.size < 536870912 := by omega
  have need : (allocSize (arrayBytes xs.size)).toNat = 8 * (xs.size + 1) := by
    rw [allocSize_arrayBytes hs, arrayBytes_toNat hs]
  have fits : heap.Fits (allocSize (arrayBytes xs.size)) := fits_of_room (by rw [need]; omega)
  have new := place_newArray (ws := xs) ready.1 fits hs
  have layout := place_bump (heap := heap) (store := store) (ws := xs) rfl (by omega)
  have top : a.heap.top.toNat = heap.top.toNat + 8 * xs.size + 56 := layout.2.1
  have next : Ready n tables a.heap a.store := by
    rw [← eq.metadata] at cap
    exact ⟨new.at_, memoryCap_le_of_caps new.caps cap,
      fun i hi => new.borrowed _ _ (ready.2.2 i hi)⟩
  have hc : a.heap.Within a.store n (B xs) := by
    rw [← eq.within]
    unfold Heap.Within
    rw [memoryCap_congr new.caps m 0]
    omega
  refine ⟨?_, layout.1, top, next, hc, ?_⟩
  · apply eq.transfer
    refine (alloc_spec_runs false rt.memory32 rt.imports rt.alloc env heap store
      (arrayBytes xs.size) ready.1 (by rw [arrayBytes_toNat hs]; omega) cap
      fun _ => Heap.Within.room (by unfold Heap.Within; rw [need]; omega) cap).mono ?_
    rintro final out ⟨-, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · have input : Represent.borrowed a.heap a.store [.i64 a.ptr] xs :=
      ⟨a.ptr, rfl, new.owned.borrowed⟩
    refine (spec env a.heap a.store [.i64 a.ptr] xs next input rfl hc).mono ?_
    rintro final out ⟨last, val, ready', kept, region, apart, bound⟩
    exact ⟨last, val, ready', kept _ _ new.owned.borrowed, kept, region, apart, bound, by omega⟩

#print axioms initial
#print axioms run

end ArrayEntry

open Library.Sorting.Insertion

namespace SortFile

theorem sortBound (xs : Array UInt64) :
    compiled.sortInsert.bound xs ≤ 72 + 80 * xs.size := by
  rw [compiled.sortInsert.bound_eq, loopCost_const]
  simp only [LeanExe.build, Array.size_ofFn, blockCost_eq, creditCost, paidGrowCost_eq,
    UInt64.toNat_zero, Nat.toUInt64, UInt64.toNat_ofNat']
  have := Nat.mod_le xs.size (2 ^ 64)
  omega

#print axioms sortBound

optimized_file out Library.Sorting.Insertion.compiled.module runtime "libsort.wasm"

theorem file : ∃ m, Wasm.Encoding.decode out.bytes = .ok m ∧
    m.exports.find? (·.name == "alloc") = some { name := "alloc", funcIdx := 0 } ∧
    m.exports.find? (·.name == "sortInsert") = some { name := "sortInsert", funcIdx := 2 } ∧
    CallSpec m compiled.tables 2 expected compiled.sortInsert.bound ∧
    ∀ (env : HostEnv Unit) (xs : Array UInt64), xs.size ≤ 48805653 →
      ArrayEntry.Result m compiled.tables 2 (xs.toList.mergeSort (· ≤ ·)).toArray
        (compiled.sortInsert.bound xs) env xs ∧
      8 * xs.size + 56 + compiled.sortInsert.bound xs ≤ 88 * xs.size + 128 := by
  have exports : out.module.exports = compiled.module.exports := by
    rw [← out.equivalent.metadata]
  refine ⟨out.module, out.file.decoded, by rw [exports]; rfl, by rw [exports]; rfl,
    out.sortInsert_callSpec, ?_⟩
  intro env xs hxs
  have grow := sortBound xs
  have room : (initialHeap compiled.tables).Within
      (compiled.module.initialStore : Store Unit) compiled.module 4294897664 := by decide +kernel
  have rt : Verified.Runtime compiled.module := ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨ArrayEntry.run out.equivalent rt out.sortInsert_callSpec
    (Ready.initial rfl compiled.initial) env xs (room.mono (by omega)), by omega⟩

#print axioms file

end SortFile
```
