module

public import Verified.Call
public import Verified.RuntimeFacts
public import Verified.Heap
public import Verified.Exports
public import LeanExe.ProofKit.ArrayPrefix
public import LeanExe.ProofKit.F64Bits
public meta import Verified.Call
public meta import Verified.RuntimeFacts
public meta import Verified.Heap
public meta import Verified.Exports
public meta import LeanExe.ProofKit.ArrayPrefix

@[expose] public section

/-!
# Arguments that a host places for an entry over three float arrays and a word

An entry over `(P, lo, up, k) : Array Float × Array Float × Array Float × UInt64` takes the
addresses of three borrowed arrays and a word.  A host places an array of `n` words by calling the
export `alloc` on `8 * (n + 1)` bytes and writing, little-endian, the length at the returned
address and the words after it, before its next call of `alloc`.  `place` is one such placement in
the model: the final store and the result of `LeanExe.Pipeline.alloc_spec_runs`, followed by the
writes of `writeArray`.  `hostCall` places the bit patterns of `P`, `lo`, and `up` in that order and
lists the three addresses and `k` as the entry's parameters.

`hostCall_ready` states that, from every ready store with room within its cap for the three
blocks, the placement leaves a ready store in which the parameters represent `(P, lo, up, k)` as
borrowed arguments that move no object.  The memory caps stay the same, `top` rises by at most the
blocks, the three blocks are pairwise disjoint, and every region, borrowed array, owned array, and
table of the first store is kept.  `hostCall_layout` gives the addresses and the new `top` exactly
when the free list is empty.  `hostCall_initial` instantiates both at a store whose `top` is 4288,
with no free block and a cap of 65,535 pages, for arrays of at most 1177, 257, and 257 elements,
and `hostCall_initial_ready`, `hostCall_initial_top`, `hostCall_initial_cap`, and
`hostCall_initial_within` state its parts.

`hostCall_allocCalls` states the three calls of function 0 from the stores that the earlier
writes leave, and `hostCall_eq` unfolds `hostCall` to the placements of those calls.
`compileWith_alloc_export` and `selectExports_alloc_export` make function 0 the first export named
`alloc` of every module of `Verified.compileWith`, with and without `Verified.selectExports`, and
`selectExports_runtime` gives such a module the runtime.  `hostCall_allocCalls_initial` states the
three calls of the export `alloc` of a module `Verified.selectExports names (Verified.compileWith
…)`, as `verified_compile` with the option `exports` builds it, from a store that meets the premises
of `hostCall_initial`, with the addresses that they return.  `hostCall_runs` and
`hostCall_runs_initial` apply any `Verified.CallSpec` of an entry over this argument type to the
placed arguments.

The theorems describe the model's stores, and a host that uses them must do the following, which
lies outside them.
- Start from a store that meets the premises of the theorem it uses.  The store in which a fresh
  instance of a module starts has a heap without free blocks and meets the premises of
  `hostCall_initial` when the module's tables and literal pool end at 4288, as they do for
  `testModule`.
- For `P`, then `lo`, then `up`, call the export `alloc` on `8 * (n + 1)` for an array of `n`
  words, as an `i64`, then write the length and the `n` words, little-endian and contiguous, from
  the returned address.  Between the first call of `alloc` and the entry's call, make no other call
  of an export, no other write to memory, no write to the exported globals `allocCount` and
  `freeCount`, and no growth of the exported memory.  Each of these gives a store other than the
  one that `hostCall` computes, and `LeanExe.Pipeline.Heap.At` ties those globals to the
  allocator's counters.
- Write as the words of each array the bit patterns of Lean floats, which `floatWords_iff`
  characterizes: every NaN among them is the canonical NaN `0x7FF8000000000000`.
  `floatWords_ofBits` gives the array of floats that such words represent.
- Keep the sizes within the premises of the theorem, such as 1177, 257, and 257 for
  `hostCall_initial`.
- Call the entry's export with the `i64` arguments `P`'s address, `lo`'s address, `up`'s address,
  and `k`, in that order, which `hostCall` lists as its parameters, passing the addresses that
  `alloc` returned unchanged.

`testModule`, the module of a program without functions and with one table of 23 words, starts in a
store that meets the premises of `hostCall_initial`, as `test_conditions` states, and the `#guard`
checks evaluate `hostCall` on that store.
-/

namespace Verified.Examples.HostArrays

open Wasm LeanExe.Pipeline LeanExe.Runtime LeanExe.ProofKit

/-! ## The host's writes -/

/-- The bytes that the host passes to `alloc` for an array of `n` words: its length word and its
words. -/
def arrayBytes (n : Nat) : UInt64 := (UInt64.ofNat n + 1) * 8

theorem arrayBytes_toNat {n : Nat} (h : n < 536870912) : (arrayBytes n).toNat = 8 * (n + 1) :=
  (allocSize_words h).1

theorem allocSize_arrayBytes {n : Nat} (h : n < 536870912) :
    allocSize (arrayBytes n) = arrayBytes n :=
  (allocSize_words h).2

/-- The host's writes into the block at `p`: the length of `ws` at `p`, then word `i` of `ws` at
`p + 8 * (i + 1)` for `i` from 0 up, each a little-endian `Mem.write64`. -/
def writeArray (store : Store Unit) (p : UInt64) (ws : Array UInt64) : Store Unit :=
  (List.range ws.size).foldl (fun s i => UInt64Array.writeElement s p i ws[i]!)
    { store with mem := store.mem.write64 p.toUInt32 (UInt64.ofNat ws.size) }

/-- The first `n` element writes extend a prefix of `ws` from its length word. -/
theorem writes_prefix {s : Store Unit} {p : UInt64} {ws : Array UInt64}
    (h : UInt64Array.PrefixAt s p ws 0) : ∀ n, n ≤ ws.size →
      UInt64Array.PrefixAt
        ((List.range n).foldl (fun s i => UInt64Array.writeElement s p i ws[i]!) s) p ws n
  | 0, _ => h
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      getElem!_pos ws n (by omega)]
    exact (writes_prefix h n (by omega)).write_next (by omega)

/-- The element writes change only the bytes of the array. -/
theorem writes_range {s : Store Unit} {p : UInt64} {ws : Array UInt64}
    (hFit : p.toNat + 8 * (ws.size + 1) ≤ 4294967296) : ∀ n, n ≤ ws.size →
      Memory.WritesRange s
        ((List.range n).foldl (fun s i => UInt64Array.writeElement s p i ws[i]!) s)
        p.toNat (p.toNat + 8 * (ws.size + 1))
  | 0, _ => Memory.WritesRange.refl _ _ _
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (writes_range hFit n (by omega)).trans
      (UInt64Array.writeElement_frame _ p ws.size n _ hFit (by omega))

/-- `writeArray` lays out `ws` at `p` and changes only the bytes of the array. -/
theorem writeArray_at {s : Store Unit} {p : UInt64} {ws : Array UInt64}
    (hFit : p.toNat + 8 * (ws.size + 1) ≤ 4294967296)
    (hMem : p.toNat + 8 * (ws.size + 1) ≤ s.mem.pages * 65536) :
    UInt64Array.At (writeArray s p ws) p ws ∧
      Memory.WritesRange s (writeArray s p ws) p.toNat (p.toNat + 8 * (ws.size + 1)) := by
  have hLength : Memory.WritesRange s
      { s with mem := s.mem.write64 p.toUInt32 (UInt64.ofNat ws.size) }
      p.toNat (p.toNat + 8 * (ws.size + 1)) := writeLength_frame s p ws.size ws.size hFit
  have hEmpty : UInt64Array.PrefixAt
      { s with mem := s.mem.write64 p.toUInt32 (UInt64.ofNat ws.size) } p ws 0 :=
    UInt64Array.PrefixAt.empty _ p ws hFit (by rw [hLength.2.1]; exact hMem)
      (Memory.read64_write64 ..)
  exact ⟨(writes_prefix hEmpty ws.size (Nat.le_refl _)).complete,
    hLength.trans (writes_range hFit ws.size (Nat.le_refl _))⟩

theorem writesWithin_of_range {s s' : Store Unit} {start size : Nat}
    (h : Memory.WritesRange s s' start (start + size)) : WritesWithin s s' start size :=
  ⟨by have h' := congrArg Store.globals h.1; exact h', h.2.1, fun a ha => h.2.2 a ha⟩

theorem memoryCap_congr {s s' : Store Unit} (h : s'.memoryCaps = s.memoryCaps) (m : Module)
    (i : Nat) : s'.memoryCap m i = s.memoryCap m i := by
  unfold Store.memoryCap
  rw [h]

/-! ## Placements -/

/-- A heap, its store, and the address of the array that the last placement wrote. -/
structure Placed where
  heap : Heap
  store : Store Unit
  ptr : UInt64

/-- The model's state after the host calls `alloc` on `arrayBytes ws.size` and writes `ws` into
the returned block: the call's final store and result, as `LeanExe.Pipeline.alloc_spec_runs`
states them, and then `writeArray`. -/
def place (heap : Heap) (store : Store Unit) (ws : Array UInt64) : Placed :=
  let need := allocSize (arrayBytes ws.size)
  let p := FixedArrayAllocate.root heap.top need heap.free
  ⟨heap.allocate need, writeArray (heap.allocateStore store need 1) p ws, p⟩

/-- The heap, the store, and the parameters of the entry's call. -/
structure HostCall where
  heap : Heap
  store : Store Unit
  params : List Value

/-- The placements of the bit patterns of `P`, `lo`, and `up`, in that order, and the parameters
of the call: the three addresses and `k`. -/
def hostCall (heap : Heap) (store : Store Unit) (P lo up : Array Float) (k : UInt64) :
    HostCall :=
  let a := place heap store (P.map Float.toBits)
  let b := place a.heap a.store (lo.map Float.toBits)
  let c := place b.heap b.store (up.map Float.toBits)
  ⟨c.heap, c.store, [.i64 a.ptr, .i64 b.ptr, .i64 c.ptr, .i64 k]⟩

/-- `hostCall` is the third placement's heap and store, with the three placements' addresses and
`k` as the parameters. -/
theorem hostCall_eq (heap : Heap) (store : Store Unit) (P lo up : Array Float) (k : UInt64) :
    let a := place heap store (P.map Float.toBits)
    let b := place a.heap a.store (lo.map Float.toBits)
    let c := place b.heap b.store (up.map Float.toBits)
    hostCall heap store P lo up k = ⟨c.heap, c.store, [.i64 a.ptr, .i64 b.ptr, .i64 c.ptr, .i64 k]⟩ :=
  rfl

theorem fits_of_room {heap : Heap} {need : UInt64}
    (h : heap.top.toNat + 48 + need.toNat ≤ 4294901760) : heap.Fits need := fun _ => h

/-- A placement in a heap with room for its block leaves a new array that holds `ws`. -/
theorem place_newArray {heap : Heap} {store : Store Unit} {ws : Array UInt64}
    (hAt : heap.At store) (hFits : heap.Fits (allocSize (arrayBytes ws.size)))
    (hsize : ws.size < 536870912) :
    heap.NewArray store (place heap store ws).heap (place heap store ws).store
      (place heap store ws).ptr ws := by
  have hNeed : (allocSize (arrayBytes ws.size)).toNat = 8 * (ws.size + 1) := by
    rw [allocSize_arrayBytes hsize, arrayBytes_toNat hsize]
  have hBlock := hAt.allocate_block 1 hFits
  have hCap := allocated_capacity (allocSize (arrayBytes ws.size)) heap.free
  have hAddr := hBlock.address
  have hMemory := hBlock.memory
  obtain ⟨hValues, hRange⟩ :=
    writeArray_at (s := heap.allocateStore store (allocSize (arrayBytes ws.size)) 1)
      (p := FixedArrayAllocate.root heap.top (allocSize (arrayBytes ws.size)) heap.free)
      (ws := ws) (by omega) (by omega)
  exact Heap.newArray_of_writes hAt hFits
    (writesWithin_of_range (hRange.mono (Nat.le_refl _) (by omega))) hValues (by omega)
    ((congrArg Store.memoryCaps hRange.1).trans (Heap.allocateStore_memoryCaps _ _ _ _))

/-- A placement raises `top` by at most its block. -/
theorem place_top {heap : Heap} {store : Store Unit} {ws : Array UInt64}
    (hFits : heap.Fits (allocSize (arrayBytes ws.size))) (hsize : ws.size < 536870912) :
    (place heap store ws).heap.top.toNat ≤ heap.top.toNat + 8 * ws.size + 56 := by
  have hNeed : (allocSize (arrayBytes ws.size)).toNat = 8 * (ws.size + 1) := by
    rw [allocSize_arrayBytes hsize, arrayBytes_toNat hsize]
  have h := Heap.allocate_top hFits
  simp only [allocCost, hNeed] at h
  show (heap.allocate (allocSize (arrayBytes ws.size))).top.toNat ≤ _
  omega

/-- A placement in a heap without free blocks puts the block at `top`: the array at `top + 48`,
and the new `top` after the array's words. -/
theorem place_bump {heap : Heap} {store : Store Unit} {ws : Array UInt64}
    (hfree : heap.free = []) (hroom : heap.top.toNat + 8 * ws.size + 56 ≤ 4294967296) :
    (place heap store ws).ptr.toNat = heap.top.toNat + 48 ∧
      (place heap store ws).heap.top.toNat = heap.top.toNat + 8 * ws.size + 56 ∧
      (place heap store ws).heap.free = [] := by
  have hsize : ws.size < 536870912 := by omega
  have hNeed : (allocSize (arrayBytes ws.size)).toNat = 8 * (ws.size + 1) := by
    rw [allocSize_arrayBytes hsize, arrayBytes_toNat hsize]
  have h48 : (48 : UInt64).toNat = 48 := rfl
  simp only [place, Heap.allocate, FixedArrayAllocate.root, allocatedTop, allocatedNodes, hfree,
    takeFirstFitFrom, and_true]
  refine ⟨?_, ?_⟩
  · simp only [UInt64.toNat_add, h48, Nat.reducePow]
    omega
  · simp only [UInt64.toNat_add, h48, hNeed, Nat.reducePow]
    omega

/-! ## The three placements -/

/-- The three placements of `hostCall` from a heap with room for their blocks: each leaves a new
array, and `top` rises by at most the blocks. -/
theorem hostCall_steps {heap : Heap} {store : Store Unit} (hAt : heap.At store)
    (P lo up : Array Float)
    (hroom : heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ≤ 4294901760) :
    let a := place heap store (P.map Float.toBits)
    let b := place a.heap a.store (lo.map Float.toBits)
    let c := place b.heap b.store (up.map Float.toBits)
    heap.NewArray store a.heap a.store a.ptr (P.map Float.toBits) ∧
      a.heap.NewArray a.store b.heap b.store b.ptr (lo.map Float.toBits) ∧
      b.heap.NewArray b.store c.heap c.store c.ptr (up.map Float.toBits) ∧
      c.heap.top.toNat ≤ heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 := by
  intro a b c
  have hP : (P.map Float.toBits).size = P.size := Array.size_map ..
  have hL : (lo.map Float.toBits).size = lo.size := Array.size_map ..
  have hU : (up.map Float.toBits).size = up.size := Array.size_map ..
  have hNeed : ∀ n, n < 536870912 → (allocSize (arrayBytes n)).toNat = 8 * (n + 1) :=
    fun n h => by rw [allocSize_arrayBytes h, arrayBytes_toNat h]
  have hFa : heap.Fits (allocSize (arrayBytes (P.map Float.toBits).size)) :=
    fits_of_room (by rw [hP, hNeed _ (by omega)]; omega)
  have hA : heap.NewArray store a.heap a.store a.ptr (P.map Float.toBits) :=
    place_newArray hAt hFa (by rw [hP]; omega)
  have hTa : a.heap.top.toNat ≤ heap.top.toNat + 8 * P.size + 56 := by
    have h := place_top (store := store) hFa (by rw [hP]; omega)
    rw [hP] at h
    exact h
  have hFb : a.heap.Fits (allocSize (arrayBytes (lo.map Float.toBits).size)) :=
    fits_of_room (by rw [hL, hNeed _ (by omega)]; omega)
  have hB : a.heap.NewArray a.store b.heap b.store b.ptr (lo.map Float.toBits) :=
    place_newArray hA.at_ hFb (by rw [hL]; omega)
  have hTb : b.heap.top.toNat ≤ a.heap.top.toNat + 8 * lo.size + 56 := by
    have h := place_top (store := a.store) hFb (by rw [hL]; omega)
    rw [hL] at h
    exact h
  have hFc : b.heap.Fits (allocSize (arrayBytes (up.map Float.toBits).size)) :=
    fits_of_room (by rw [hU, hNeed _ (by omega)]; omega)
  have hC : b.heap.NewArray b.store c.heap c.store c.ptr (up.map Float.toBits) :=
    place_newArray hB.at_ hFc (by rw [hU]; omega)
  have hTc : c.heap.top.toNat ≤ b.heap.top.toNat + 8 * up.size + 56 := by
    have h := place_top (store := b.store) hFc (by rw [hU]; omega)
    rw [hU] at h
    exact h
  exact ⟨hA, hB, hC, by omega⟩

/-- The three placements keep every region of the first heap, apart from their blocks. -/
theorem hostCall_keeps {heap : Heap} {store : Store Unit} (hAt : heap.At store)
    (P lo up : Array Float)
    (hroom : heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ≤ 4294901760) :
    let a := place heap store (P.map Float.toBits)
    let b := place a.heap a.store (lo.map Float.toBits)
    let c := place b.heap b.store (up.map Float.toBits)
    heap.Keeps store [] c.heap c.store
      [block c.store a.ptr, block c.store b.ptr, block c.store c.ptr] := by
  intro a b c
  obtain ⟨hA, hB, hC, -⟩ := hostCall_steps hAt P lo up hroom
  have hK := (hA.keeps.transBoth hB.keeps (fun _ _ _ _ hb => nomatch hb)).transBoth hC.keeps
    (fun _ _ _ _ hb => nomatch hb)
  have hOwnedA := hB.ownedKeep _ _ hA.owned
  have hbA : block c.store a.ptr = block a.store a.ptr :=
    block_eq ((hC.ownedKeep _ _ hOwnedA.1).2.trans hOwnedA.2)
  have hbB : block c.store b.ptr = block b.store b.ptr :=
    block_eq (hC.ownedKeep _ _ hB.owned).2
  intro r hr hpos hgone
  obtain ⟨hBytes, hRegion, hFresh⟩ := hK r hr hpos hgone
  refine ⟨hBytes, hRegion, fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [hbA]
    exact hFresh _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · rw [hbB]
    exact hFresh _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · exact hFresh _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- The blocks of the three placements are pairwise disjoint. -/
theorem hostCall_apart {heap : Heap} {store : Store Unit} (hAt : heap.At store)
    (P lo up : Array Float)
    (hroom : heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ≤ 4294901760) :
    let a := place heap store (P.map Float.toBits)
    let b := place a.heap a.store (lo.map Float.toBits)
    let c := place b.heap b.store (up.map Float.toBits)
    regionsDisjoint (block c.store a.ptr) (block c.store b.ptr) ∧
      regionsDisjoint (block c.store a.ptr) (block c.store c.ptr) ∧
      regionsDisjoint (block c.store b.ptr) (block c.store c.ptr) := by
  intro a b c
  obtain ⟨hA, hB, hC, -⟩ := hostCall_steps hAt P lo up hroom
  have hOwnedA := hB.ownedKeep _ _ hA.owned
  have hbA : block c.store a.ptr = block a.store a.ptr :=
    block_eq ((hC.ownedKeep _ _ hOwnedA.1).2.trans hOwnedA.2)
  have hbA' : block c.store a.ptr = block b.store a.ptr := block_eq (hC.ownedKeep _ _ hOwnedA.1).2
  have hbB : block c.store b.ptr = block b.store b.ptr := block_eq (hC.ownedKeep _ _ hB.owned).2
  refine ⟨?_, ?_, ?_⟩
  · rw [hbA, hbB]
    exact hB.ownedApart _ _ hA.owned
  · rw [hbA']
    exact hC.ownedApart _ _ hOwnedA.1
  · rw [hbB]
    exact hC.ownedApart _ _ hB.owned

/-! ## The store construction -/

/-- From a ready store with room within its cap for the three blocks, `hostCall` leaves a ready
store in which the parameters represent `(P, lo, up, k)` as borrowed arguments that move no object.
The memory caps stay the same, `top` rises by at most the blocks, every region of the first heap
keeps its bytes, stays a region, and lies apart from the three blocks, the three blocks are
pairwise disjoint, and every array borrowed or owned in the first store stays borrowed or owned. -/
theorem hostCall_ready {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hR : Ready m tables heap store) (P lo up : Array Float) (k : UInt64)
    (hroom : heap.Within store m (8 * (P.size + lo.size + up.size) + 168)) :
    let a := place heap store (P.map Float.toBits)
    let b := place a.heap a.store (lo.map Float.toBits)
    let c := place b.heap b.store (up.map Float.toBits)
    let h := hostCall heap store P lo up k
    Ready m tables h.heap h.store ∧
      Represent.borrowed h.heap h.store h.params (P, lo, up, k) ∧
      Represent.moves h.store h.params (P, lo, up, k) = [] ∧
      h.store.memoryCaps = store.memoryCaps ∧
      h.heap.top.toNat ≤ heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ∧
      heap.Keeps store [] h.heap h.store
        [block h.store a.ptr, block h.store b.ptr, block h.store c.ptr] ∧
      (regionsDisjoint (block h.store a.ptr) (block h.store b.ptr) ∧
        regionsDisjoint (block h.store a.ptr) (block h.store c.ptr) ∧
        regionsDisjoint (block h.store b.ptr) (block h.store c.ptr)) ∧
      (∀ p ws, heap.Borrowed store p ws → h.heap.Borrowed h.store p ws) ∧
      (∀ p ws, heap.Owned store p ws → h.heap.Owned h.store p ws) := by
  intro a b c h
  obtain ⟨hAt, hCap, hTab⟩ := hR
  have hWithin := hroom
  unfold Heap.Within at hWithin
  have hroom' : heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ≤ 4294901760 := by
    omega
  obtain ⟨hA, hB, hC, hTop⟩ := hostCall_steps hAt P lo up hroom'
  have hBorrowed : ∀ p ws, heap.Borrowed store p ws → c.heap.Borrowed c.store p ws :=
    fun p ws hp => hC.borrowed p ws (hB.borrowed p ws (hA.borrowed p ws hp))
  have hOwnedA := hC.ownedKeep _ _ (hB.ownedKeep _ _ hA.owned).1
  have hOwnedB := hC.ownedKeep _ _ hB.owned
  have hCaps : c.store.memoryCaps = store.memoryCaps := hC.caps.trans (hB.caps.trans hA.caps)
  exact ⟨⟨hC.at_, memoryCap_le_of_caps hCaps hCap, fun i hi => hBorrowed _ _ (hTab i hi)⟩,
    ⟨[.i64 a.ptr], [.i64 b.ptr, .i64 c.ptr, .i64 k], rfl, ⟨a.ptr, rfl, hOwnedA.1.borrowed⟩,
      [.i64 b.ptr], [.i64 c.ptr, .i64 k], rfl, ⟨b.ptr, rfl, hOwnedB.1.borrowed⟩,
      [.i64 c.ptr], [.i64 k], rfl, ⟨c.ptr, rfl, hC.owned.borrowed⟩, rfl⟩,
    rfl, hCaps, hTop, hostCall_keeps hAt P lo up hroom', hostCall_apart hAt P lo up hroom',
    hBorrowed,
    fun p ws hp => (hC.ownedKeep _ _ (hB.ownedKeep _ _ (hA.ownedKeep _ _ hp).1).1).1⟩

/-- In a heap without free blocks, the placements lie one after the other from `top`: `P` at
`top + 48`, `lo` after the block of `P`, `up` after the block of `lo`, and the new `top` after the
block of `up`.  The three blocks fill `[top, top + 8 * (|P| + |lo| + |up|) + 168)`, which lies
apart from every region of the first heap, and every such region keeps its bytes. -/
theorem hostCall_layout {heap : Heap} {store : Store Unit} (hAt : heap.At store)
    (hfree : heap.free = []) (P lo up : Array Float) (k : UInt64)
    (hroom : heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ≤ 4294901760) :
    let h := hostCall heap store P lo up k
    h.params = [.i64 (UInt64.ofNat (heap.top.toNat + 48)),
        .i64 (UInt64.ofNat (heap.top.toNat + 8 * P.size + 104)),
        .i64 (UInt64.ofNat (heap.top.toNat + 8 * (P.size + lo.size) + 160)), .i64 k] ∧
      h.heap.top.toNat = heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ∧
      h.heap.free = [] ∧
      heap.Keeps store [] h.heap h.store
        [(heap.top.toNat, 8 * (P.size + lo.size + up.size) + 168)] := by
  intro h
  have hP : (P.map Float.toBits).size = P.size := Array.size_map ..
  have hL : (lo.map Float.toBits).size = lo.size := Array.size_map ..
  have hU : (up.map Float.toBits).size = up.size := Array.size_map ..
  have hOf : ∀ (x : UInt64) (n : Nat), x.toNat = n → x = UInt64.ofNat n :=
    fun x n hx => by rw [← hx, UInt64.ofNat_toNat]
  obtain ⟨hpa, hta, hfa⟩ := place_bump (store := store) (ws := P.map Float.toBits) hfree
    (by rw [hP]; omega)
  obtain ⟨hpb, htb, hfb⟩ := place_bump (store := (place heap store (P.map Float.toBits)).store)
    (ws := lo.map Float.toBits) hfa (by rw [hL, hta, hP]; omega)
  obtain ⟨hpc, htc, hfc⟩ := place_bump
    (store := (place (place heap store (P.map Float.toBits)).heap
      (place heap store (P.map Float.toBits)).store (lo.map Float.toBits)).store)
    (ws := up.map Float.toBits) hfb (by rw [hU, htb, hL, hta, hP]; omega)
  rw [hP] at hta
  rw [hL, hta] at htb
  rw [hU, htb] at htc
  rw [hta] at hpb
  rw [htb] at hpc
  have hpb' : (place (place heap store (P.map Float.toBits)).heap
      (place heap store (P.map Float.toBits)).store (lo.map Float.toBits)).ptr.toNat =
      heap.top.toNat + 8 * P.size + 104 := by omega
  have hpc' : (place (place (place heap store (P.map Float.toBits)).heap
        (place heap store (P.map Float.toBits)).store (lo.map Float.toBits)).heap
      (place (place heap store (P.map Float.toBits)).heap
        (place heap store (P.map Float.toBits)).store (lo.map Float.toBits)).store
      (up.map Float.toBits)).ptr.toNat =
      heap.top.toNat + 8 * (P.size + lo.size) + 160 := by omega
  refine ⟨?_, ?_, hfc, fun r hr hpos hgone => ?_⟩
  · show [Value.i64 (place heap store (P.map Float.toBits)).ptr,
      .i64 (place (place heap store (P.map Float.toBits)).heap
        (place heap store (P.map Float.toBits)).store (lo.map Float.toBits)).ptr,
      .i64 (place (place (place heap store (P.map Float.toBits)).heap
        (place heap store (P.map Float.toBits)).store (lo.map Float.toBits)).heap
        (place (place heap store (P.map Float.toBits)).heap
          (place heap store (P.map Float.toBits)).store (lo.map Float.toBits)).store
        (up.map Float.toBits)).ptr, .i64 k] = _
    rw [hOf _ _ hpa, hOf _ _ hpb', hOf _ _ hpc']
  · rw [show h.heap.top.toNat = _ from htc]
    omega
  · obtain ⟨hBytes, hRegion, -⟩ := hostCall_keeps hAt P lo up hroom r hr hpos hgone
    refine ⟨hBytes, hRegion, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    exact Or.inl hr.below

/-- The room in bytes of `hostCall_runs_initial`: 65,535 pages of 65,536 bytes less the largest
`top` that `hostCall_initial` gives. -/
theorem room_eq : 65535 * 65536 - 17984 = 4294883776 := rfl

/-- The placement from a ready store whose `top` is 4288, with no free block and a cap of 65,535
pages, for arrays of at most 1177, 257, and 257 elements: the facts of `hostCall_ready` and
`hostCall_layout` at these numbers.  `P` lies at 4336, `lo` at `4392 + 8 * |P|`, and `up` at
`4448 + 8 * (|P| + |lo|)`, the new `top` is `4456 + 8 * (|P| + |lo| + |up|)`, at most 17,984, and
`top` can rise by `65535 * 65536 - 17984` bytes within the cap. -/
theorem hostCall_initial {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hR : Ready m tables heap store) (htop : heap.top.toNat = 4288)
    (hfree : heap.free = []) (hcap : store.memoryCap m 0 = 65535) (P lo up : Array Float)
    (k : UInt64) (hP : P.size ≤ 1177) (hlo : lo.size ≤ 257) (hup : up.size ≤ 257) :
    let h := hostCall heap store P lo up k
    Ready m tables h.heap h.store ∧
      Represent.borrowed h.heap h.store h.params (P, lo, up, k) ∧
      Represent.moves h.store h.params (P, lo, up, k) = [] ∧
      h.store.memoryCap m 0 = 65535 ∧
      h.params = [.i64 4336, .i64 (UInt64.ofNat (4392 + 8 * P.size)),
        .i64 (UInt64.ofNat (4448 + 8 * (P.size + lo.size))), .i64 k] ∧
      h.heap.top.toNat = 4456 + 8 * (P.size + lo.size + up.size) ∧
      h.heap.top.toNat ≤ 17984 ∧ h.heap.top.toNat ≤ 3 * 2 ^ 30 ∧
      h.heap.Within h.store m (65535 * 65536 - 17984) ∧
      heap.Keeps store [] h.heap h.store [(4288, 8 * (P.size + lo.size + up.size) + 168)] ∧
      (∀ p ws, heap.Borrowed store p ws → h.heap.Borrowed h.store p ws) ∧
      (∀ p ws, heap.Owned store p ws → h.heap.Owned h.store p ws) ∧
      h.heap.free = [] ∧ h.store.memoryCaps = store.memoryCaps := by
  dsimp only
  have hroom : heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ≤ 4294901760 := by omega
  have hWithin : heap.Within store m (8 * (P.size + lo.size + up.size) + 168) := by
    unfold Heap.Within
    rw [hcap]
    omega
  obtain ⟨hReady, hArgs, hMoves, hCaps, -, -, -, hBorrowed, hOwned⟩ :=
    hostCall_ready hR P lo up k hWithin
  obtain ⟨hParams, hTop, hFree, hKeeps⟩ := hostCall_layout hR.1 hfree P lo up k hroom
  have hCap : (hostCall heap store P lo up k).store.memoryCap m 0 = 65535 :=
    (memoryCap_congr hCaps m 0).trans hcap
  rw [htop] at hParams hTop hKeeps
  refine ⟨hReady, hArgs, hMoves, hCap, ?_, by omega, by omega, by omega, ?_, hKeeps, hBorrowed,
    hOwned, hFree, hCaps⟩
  · rw [hParams, show 4288 + 8 * P.size + 104 = 4392 + 8 * P.size by omega,
      show 4288 + 8 * (P.size + lo.size) + 160 = 4448 + 8 * (P.size + lo.size) by omega]
    rfl
  · unfold Heap.Within
    rw [hCap]
    omega

/-- The store of `hostCall_initial` is ready. -/
theorem hostCall_initial_ready {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hR : Ready m tables heap store) (htop : heap.top.toNat = 4288)
    (hfree : heap.free = []) (hcap : store.memoryCap m 0 = 65535) (P lo up : Array Float)
    (k : UInt64) (hP : P.size ≤ 1177) (hlo : lo.size ≤ 257) (hup : up.size ≤ 257) :
    Ready m tables (hostCall heap store P lo up k).heap (hostCall heap store P lo up k).store :=
  (hostCall_initial hR htop hfree hcap P lo up k hP hlo hup).1

/-- The `top` of `hostCall_initial`: `4456 + 8 * (|P| + |lo| + |up|)`, at most 17,984. -/
theorem hostCall_initial_top {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hR : Ready m tables heap store) (htop : heap.top.toNat = 4288)
    (hfree : heap.free = []) (hcap : store.memoryCap m 0 = 65535) (P lo up : Array Float)
    (k : UInt64) (hP : P.size ≤ 1177) (hlo : lo.size ≤ 257) (hup : up.size ≤ 257) :
    (hostCall heap store P lo up k).heap.top.toNat = 4456 + 8 * (P.size + lo.size + up.size) ∧
      (hostCall heap store P lo up k).heap.top.toNat ≤ 17984 :=
  let h := hostCall_initial hR htop hfree hcap P lo up k hP hlo hup
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- The cap of `hostCall_initial`: 65,535 pages. -/
theorem hostCall_initial_cap {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hR : Ready m tables heap store) (htop : heap.top.toNat = 4288)
    (hfree : heap.free = []) (hcap : store.memoryCap m 0 = 65535) (P lo up : Array Float)
    (k : UInt64) (hP : P.size ≤ 1177) (hlo : lo.size ≤ 257) (hup : up.size ≤ 257) :
    (hostCall heap store P lo up k).store.memoryCap m 0 = 65535 :=
  (hostCall_initial hR htop hfree hcap P lo up k hP hlo hup).2.2.2.1

/-- The room of `hostCall_initial`: `top` can rise by `65535 * 65536 - 17984` bytes within the
cap. -/
theorem hostCall_initial_within {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hR : Ready m tables heap store) (htop : heap.top.toNat = 4288)
    (hfree : heap.free = []) (hcap : store.memoryCap m 0 = 65535) (P lo up : Array Float)
    (k : UInt64) (hP : P.size ≤ 1177) (hlo : lo.size ≤ 257) (hup : up.size ≤ 257) :
    (hostCall heap store P lo up k).heap.Within (hostCall heap store P lo up k).store m
      (65535 * 65536 - 17984) :=
  (hostCall_initial hR htop hfree hcap P lo up k hP hlo hup).2.2.2.2.2.2.2.2.1

/-! ## The calls of `alloc` -/

/-- Function 0 is the first export named `alloc` of every module of `Verified.compileWith`. -/
theorem compileWith_alloc_export {S : List Sig} (prog : Prog S) (tables : List (Array UInt64))
    (wrappers : List (Wrapper S tables.length)) (pool : Bytes.LiteralPool) (minPages : Nat) :
    (compileWith prog tables wrappers pool minPages).exports.find? (·.name == "alloc") =
      some { name := "alloc", funcIdx := 0 } ∧
    ({ name := "alloc", funcIdx := 0 } : Export) ∈
      (compileWith prog tables wrappers pool minPages).exports := by
  simp [compileWith]

/-- Function 0 is the first export named `alloc` of a module of `Verified.compileWith` under
`Verified.selectExports`, as `verified_compile` with the option `exports` builds it. -/
theorem selectExports_alloc_export {S : List Sig} (prog : Prog S)
    (tables : List (Array UInt64)) (wrappers : List (Wrapper S tables.length))
    (pool : Bytes.LiteralPool) (minPages : Nat) (names : List String) :
    (selectExports names (compileWith prog tables wrappers pool minPages)).exports.find?
        (·.name == "alloc") = some { name := "alloc", funcIdx := 0 } ∧
    ({ name := "alloc", funcIdx := 0 } : Export) ∈
      (selectExports names (compileWith prog tables wrappers pool minPages)).exports := by
  simp [selectExports, compileWith]

/-- `Verified.selectExports` keeps the runtime's functions. -/
theorem runtime_selectExports {m : Module} (names : List String) (h : Verified.Runtime m) :
    Verified.Runtime (selectExports names m) :=
  ⟨h.imports, h.memory32, h.alloc, h.release⟩

/-- A module of `Verified.compileWith` under `Verified.selectExports` has the runtime. -/
theorem selectExports_runtime {S : List Sig} (prog : Prog S) (tables : List (Array UInt64))
    (wrappers : List (Wrapper S tables.length)) (pool : Bytes.LiteralPool) (minPages : Nat)
    (names : List String) :
    Verified.Runtime (selectExports names (compileWith prog tables wrappers pool minPages)) :=
  runtime_selectExports names (compileWith_runtime prog tables wrappers pool (minPages := minPages))

/-- The host's three calls of function 0, the export `alloc`, from a ready store with room for
the three blocks within the cap.  Each call starts from the store that the earlier writes leave,
returns without a trap the address of its placement, and leaves the store into which the host's
writes of the array give the placement's store. -/
theorem hostCall_allocCalls {m : Module} {tables : List (Array UInt64)} {heap : Heap}
    {store : Store Unit} (hm : Verified.Runtime m) (env : HostEnv Unit)
    (hR : Ready m tables heap store) (P lo up : Array Float)
    (hroom : heap.Within store m (8 * (P.size + lo.size + up.size) + 168)) :
    let a := place heap store (P.map Float.toBits)
    let b := place a.heap a.store (lo.map Float.toBits)
    let c := place b.heap b.store (up.map Float.toBits)
    Runs false env m 0 store [.i64 (arrayBytes P.size)] (fun final out =>
        final = heap.allocateStore store (allocSize (arrayBytes P.size)) 1 ∧
          out = [.i64 a.ptr] ∧ writeArray final a.ptr (P.map Float.toBits) = a.store) ∧
      Runs false env m 0 a.store [.i64 (arrayBytes lo.size)] (fun final out =>
        final = a.heap.allocateStore a.store (allocSize (arrayBytes lo.size)) 1 ∧
          out = [.i64 b.ptr] ∧ writeArray final b.ptr (lo.map Float.toBits) = b.store) ∧
      Runs false env m 0 b.store [.i64 (arrayBytes up.size)] (fun final out =>
        final = b.heap.allocateStore b.store (allocSize (arrayBytes up.size)) 1 ∧
          out = [.i64 c.ptr] ∧ writeArray final c.ptr (up.map Float.toBits) = c.store) := by
  intro a b c
  obtain ⟨hAt, hCap, -⟩ := hR
  have hWithin := hroom
  unfold Heap.Within at hWithin
  have hroom' : heap.top.toNat + 8 * (P.size + lo.size + up.size) + 168 ≤ 4294901760 := by
    omega
  obtain ⟨hA, hB, -, -⟩ := hostCall_steps hAt P lo up hroom'
  have hP : (P.map Float.toBits).size = P.size := Array.size_map ..
  have hL : (lo.map Float.toBits).size = lo.size := Array.size_map ..
  have hU : (up.map Float.toBits).size = up.size := Array.size_map ..
  have hNeed : ∀ n, n < 536870912 → (allocSize (arrayBytes n)).toNat = 8 * (n + 1) :=
    fun n h => by rw [allocSize_arrayBytes h, arrayBytes_toNat h]
  have hFa : heap.Fits (allocSize (arrayBytes (P.map Float.toBits).size)) :=
    fits_of_room (by rw [hP, hNeed _ (by omega)]; omega)
  have hTa : a.heap.top.toNat ≤ heap.top.toNat + 8 * P.size + 56 := by
    have h := place_top (store := store) hFa (by rw [hP]; omega)
    rw [hP] at h
    exact h
  have hFb : a.heap.Fits (allocSize (arrayBytes (lo.map Float.toBits).size)) :=
    fits_of_room (by rw [hL, hNeed _ (by omega)]; omega)
  have hTb : b.heap.top.toNat ≤ a.heap.top.toNat + 8 * lo.size + 56 := by
    have h := place_top (store := a.store) hFb (by rw [hL]; omega)
    rw [hL] at h
    exact h
  have hCapA : a.store.memoryCap m 0 = store.memoryCap m 0 := memoryCap_congr hA.caps m 0
  have hCapB : b.store.memoryCap m 0 = store.memoryCap m 0 :=
    (memoryCap_congr hB.caps m 0).trans hCapA
  have call : ∀ (heap : Heap) (store : Store Unit) (ws : Array UInt64) (n : Nat),
      ws.size = n → n < 536870912 → heap.At store → store.memoryCap m 0 ≤ 65535 →
      heap.top.toNat + 56 + 8 * n ≤ 65536 * store.memoryCap m 0 →
      Runs false env m 0 store [.i64 (arrayBytes n)] (fun final out =>
        final = heap.allocateStore store (allocSize (arrayBytes n)) 1 ∧
          out = [.i64 (place heap store ws).ptr] ∧
          writeArray final (place heap store ws).ptr ws = (place heap store ws).store) := by
    intro heap store ws n hn hsize hAt hCap hRoom
    subst hn
    refine (alloc_spec_runs false hm.memory32 hm.imports hm.alloc env heap store
      (arrayBytes ws.size) hAt (by rw [arrayBytes_toNat hsize]; omega) hCap
      fun _ => Heap.Within.room (by unfold Heap.Within; rw [hNeed _ hsize]; omega) hCap).mono ?_
    rintro final out ⟨-, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨call heap store _ _ hP (by omega) hAt hCap (by omega),
    call a.heap a.store _ _ hL (by omega) hA.at_ (by rw [hCapA]; exact hCap)
      (by rw [hCapA]; omega),
    call b.heap b.store _ _ hU (by omega) hB.at_ (by rw [hCapB]; exact hCap)
      (by rw [hCapB]; omega)⟩

/-- The three calls of the export `alloc` of a module of `Verified.compileWith` under
`Verified.selectExports`, as `verified_compile` with the option `exports` builds it, from a store
that meets the premises of `hostCall_initial`: function 0 is the module's first export named
`alloc`, and the calls return 4336, `4392 + 8 * |P|`, and `4448 + 8 * (|P| + |lo|)`.  Each call
starts from the store that the earlier writes leave, and the host's writes of the array from the
returned address give the placement's store. -/
theorem hostCall_allocCalls_initial {S : List Sig} {prog : Prog S}
    {tables : List (Array UInt64)} {wrappers : List (Wrapper S tables.length)}
    {pool : Bytes.LiteralPool} {minPages : Nat} {names : List String} (env : HostEnv Unit)
    {heap : Heap} {store : Store Unit}
    (hR : Ready (selectExports names (compileWith prog tables wrappers pool minPages)) tables heap
      store)
    (htop : heap.top.toNat = 4288) (hfree : heap.free = [])
    (hcap : store.memoryCap (selectExports names (compileWith prog tables wrappers pool minPages))
      0 = 65535)
    (P lo up : Array Float) (hP : P.size ≤ 1177) (hlo : lo.size ≤ 257) (hup : up.size ≤ 257) :
    let m := selectExports names (compileWith prog tables wrappers pool minPages)
    let a := place heap store (P.map Float.toBits)
    let b := place a.heap a.store (lo.map Float.toBits)
    let c := place b.heap b.store (up.map Float.toBits)
    m.exports.find? (·.name == "alloc") = some { name := "alloc", funcIdx := 0 } ∧
      Runs false env m 0 store [.i64 (arrayBytes P.size)] (fun final out =>
        final = heap.allocateStore store (allocSize (arrayBytes P.size)) 1 ∧
          out = [.i64 4336] ∧ writeArray final 4336 (P.map Float.toBits) = a.store) ∧
      Runs false env m 0 a.store [.i64 (arrayBytes lo.size)] (fun final out =>
        final = a.heap.allocateStore a.store (allocSize (arrayBytes lo.size)) 1 ∧
          out = [.i64 (UInt64.ofNat (4392 + 8 * P.size))] ∧
          writeArray final (UInt64.ofNat (4392 + 8 * P.size)) (lo.map Float.toBits) = b.store) ∧
      Runs false env m 0 b.store [.i64 (arrayBytes up.size)] (fun final out =>
        final = b.heap.allocateStore b.store (allocSize (arrayBytes up.size)) 1 ∧
          out = [.i64 (UInt64.ofNat (4448 + 8 * (P.size + lo.size)))] ∧
          writeArray final (UInt64.ofNat (4448 + 8 * (P.size + lo.size))) (up.map Float.toBits) =
            c.store) := by
  intro m a b c
  have hParams := (hostCall_initial hR htop hfree hcap P lo up 0 hP hlo hup).2.2.2.2.1
  have hPtrs : [Value.i64 a.ptr, .i64 b.ptr, .i64 c.ptr, .i64 0] =
      [.i64 4336, .i64 (UInt64.ofNat (4392 + 8 * P.size)),
        .i64 (UInt64.ofNat (4448 + 8 * (P.size + lo.size))), .i64 0] := hParams
  simp only [List.cons.injEq, Value.i64.injEq, and_true] at hPtrs
  obtain ⟨ha, hb, hc⟩ := hPtrs
  have hWithin : heap.Within store m (8 * (P.size + lo.size + up.size) + 168) := by
    unfold Heap.Within
    rw [hcap, htop]
    omega
  obtain ⟨h1, h2, h3⟩ := hostCall_allocCalls (selectExports_runtime prog tables wrappers pool
    minPages names) env hR P lo up hWithin
  refine ⟨(selectExports_alloc_export prog tables wrappers pool minPages names).1, ?_, ?_, ?_⟩
  · refine h1.mono ?_
    rintro final out ⟨hf, ho, hw⟩
    exact ⟨hf, ho.trans (by rw [ha]), by rw [← ha]; exact hw⟩
  · refine h2.mono ?_
    rintro final out ⟨hf, ho, hw⟩
    exact ⟨hf, ho.trans (by rw [hb]), by rw [← hb]; exact hw⟩
  · refine h3.mono ?_
    rintro final out ⟨hf, ho, hw⟩
    exact ⟨hf, ho.trans (by rw [hc]), by rw [← hc]; exact hw⟩

/-! ## The call of the entry -/

/-- Any `Verified.CallSpec` of an entry over `(P, lo, up, k)` applies to the arguments that
`hostCall` places in a ready store with room for the three blocks and the entry's bound: the call
returns `f (P, lo, up, k)` without a trap, with the postcondition of `Verified.CallSpec` at the
placed heap and store. -/
theorem hostCall_runs {β : Type} [Represent β] {m : Module} {tables : List (Array UInt64)}
    {e : Nat} {f : Array Float × Array Float × Array Float × UInt64 → β}
    {B : Array Float × Array Float × Array Float × UInt64 → Nat}
    (hspec : CallSpec m tables e f B) (env : HostEnv Unit) {heap : Heap} {store : Store Unit}
    (hR : Ready m tables heap store) (P lo up : Array Float) (k : UInt64)
    (hroom : heap.Within store m (8 * (P.size + lo.size + up.size) + 168 + B (P, lo, up, k))) :
    let h := hostCall heap store P lo up k
    Runs false env m e h.store h.params.reverse fun final values =>
      ∃ heap' : Heap, Represent.owned heap' final values.reverse (f (P, lo, up, k)) ∧
        Ready m tables heap' final ∧
        (∀ p ws, h.heap.Borrowed h.store p ws → heap'.Borrowed final p ws) ∧
        (∀ r, h.heap.Region r → 0 < r.2 →
          (∀ a, r.1 ≤ a → a < r.1 + r.2 → final.mem.bytes a = h.store.mem.bytes a) ∧
            heap'.Region r) ∧
        (∀ r, h.heap.Region r → 0 < r.2 →
          Represent.outside final values.reverse (f (P, lo, up, k)) r) ∧
        heap'.top.toNat ≤ h.heap.top.toNat + B (P, lo, up, k) := by
  dsimp only
  have hWithin := hroom
  unfold Heap.Within at hWithin
  obtain ⟨hReady, hArgs, hMoves, hCaps, hTop, -⟩ :=
    hostCall_ready hR P lo up k (hroom.mono (Nat.le_add_right _ _))
  refine hspec env (hostCall heap store P lo up k).heap (hostCall heap store P lo up k).store
    (hostCall heap store P lo up k).params (P, lo, up, k) hReady hArgs hMoves ?_
  simp only [Heap.Within]
  rw [memoryCap_congr hCaps m 0]
  omega

/-- `hostCall_runs` at the store of `hostCall_initial`, for an entry whose bound is at most
`65535 * 65536 - 17984` bytes: the call returns `f (P, lo, up, k)` without a trap, and the final
`top` is at most `4456 + 8 * (|P| + |lo| + |up|)` plus the bound. -/
theorem hostCall_runs_initial {β : Type} [Represent β] {m : Module}
    {tables : List (Array UInt64)} {e : Nat}
    {f : Array Float × Array Float × Array Float × UInt64 → β}
    {B : Array Float × Array Float × Array Float × UInt64 → Nat}
    (hspec : CallSpec m tables e f B) (env : HostEnv Unit) {heap : Heap} {store : Store Unit}
    (hR : Ready m tables heap store) (htop : heap.top.toNat = 4288) (hfree : heap.free = [])
    (hcap : store.memoryCap m 0 = 65535) (P lo up : Array Float) (k : UInt64)
    (hP : P.size ≤ 1177) (hlo : lo.size ≤ 257) (hup : up.size ≤ 257)
    (hB : B (P, lo, up, k) ≤ 65535 * 65536 - 17984) :
    let h := hostCall heap store P lo up k
    Runs false env m e h.store h.params.reverse fun final values =>
      ∃ heap' : Heap, Represent.owned heap' final values.reverse (f (P, lo, up, k)) ∧
        Ready m tables heap' final ∧
        (∀ p ws, h.heap.Borrowed h.store p ws → heap'.Borrowed final p ws) ∧
        (∀ r, h.heap.Region r → 0 < r.2 →
          (∀ a, r.1 ≤ a → a < r.1 + r.2 → final.mem.bytes a = h.store.mem.bytes a) ∧
            heap'.Region r) ∧
        (∀ r, h.heap.Region r → 0 < r.2 →
          Represent.outside final values.reverse (f (P, lo, up, k)) r) ∧
        heap'.top.toNat ≤ 4456 + 8 * (P.size + lo.size + up.size) + B (P, lo, up, k) := by
  dsimp only
  have hTop := (hostCall_initial_top hR htop hfree hcap P lo up k hP hlo hup).1
  refine (hostCall_runs hspec env hR P lo up k ?_).mono ?_
  · unfold Heap.Within
    rw [hcap, htop]
    omega
  · rintro final values ⟨heap', h1, h2, h3, h4, h5, h6⟩
    exact ⟨heap', h1, h2, h3, h4, h5, by omega⟩

/-! ## The host's words -/

/-- Words in which every NaN is the canonical NaN `0x7FF8000000000000` are the bit patterns of
the floats `ws.map Float.ofBits`. -/
theorem floatWords_ofBits (ws : Array UInt64)
    (h : ∀ w ∈ ws, IEEE64.isNaN w = true → w = IEEE64.canonicalNaN) :
    (ws.map Float.ofBits).map Float.toBits = ws := by
  refine Array.ext (by simp) fun i h1 h2 => ?_
  simp only [Array.getElem_map, F64Bits.toBits_ofBits]
  split
  · exact (h _ (Array.getElem_mem h2) ‹_›).symm
  · rfl

/-- The words of a host's array are the bit patterns of an array of floats exactly when every NaN
among them is the canonical NaN `0x7FF8000000000000`, as `floatWords_ofBits` states with the
array `ws.map Float.ofBits`. -/
theorem floatWords_iff (ws : Array UInt64) :
    (∃ P : Array Float, P.map Float.toBits = ws) ↔
      ∀ w ∈ ws, IEEE64.isNaN w = true → w = IEEE64.canonicalNaN := by
  constructor
  · rintro ⟨P, rfl⟩ w hw hnan
    obtain ⟨x, -, rfl⟩ := Array.mem_map.mp hw
    have h := F64Bits.toBits_ofBits x.toBits
    simp only [F64Bits.ofBits_toBits, hnan, ↓reduceIte] at h
    exact h
  · exact fun h => ⟨ws.map Float.ofBits, floatWords_ofBits ws h⟩

/-! ## Tests -/

/-- One table of 23 words, which ends at 4288. -/
def testTables : List (Array UInt64) := [Array.replicate 23 0]

/-- The module of a program without functions and with the table `testTables`. -/
def testModule : Module := compileWith Prog.nil testTables []

def testHeap : Heap := initialHeap testTables

def testStore : Store Unit := testModule.initialStore

/-- The store in which `testModule` starts meets the premises of `hostCall_initial`. -/
theorem test_conditions : Ready testModule testTables testHeap testStore ∧
    testHeap.top.toNat = 4288 ∧ testHeap.free = [] ∧
    testStore.memoryCap testModule 0 = 65535 :=
  ⟨Ready.initial rfl (compileWith_initialStore Prog.nil testTables [] (by decide) rfl),
    by decide, rfl, by decide⟩

/-- The premises of `hostCall_initial` hold together. -/
theorem initial_nonvacuous : ∃ (m : Module) (tables : List (Array UInt64)) (heap : Heap)
    (store : Store Unit), Ready m tables heap store ∧ heap.top.toNat = 4288 ∧ heap.free = [] ∧
      store.memoryCap m 0 = 65535 :=
  ⟨testModule, testTables, testHeap, testStore, test_conditions⟩

/-- `hostCall_initial` applies at arrays of the largest sizes, where `top` reaches its bound
17,984 and the store is ready. -/
example (k : UInt64) :
    (hostCall testHeap testStore (Array.replicate 1177 0.0) (Array.replicate 257 0.0)
        (Array.replicate 257 0.0) k).heap.top.toNat = 17984 ∧
      Ready testModule testTables
        (hostCall testHeap testStore (Array.replicate 1177 0.0) (Array.replicate 257 0.0)
          (Array.replicate 257 0.0) k).heap
        (hostCall testHeap testStore (Array.replicate 1177 0.0) (Array.replicate 257 0.0)
          (Array.replicate 257 0.0) k).store := by
  obtain ⟨hR, htop, hfree, hcap⟩ := test_conditions
  have h := hostCall_initial hR htop hfree hcap (Array.replicate 1177 0.0)
    (Array.replicate 257 0.0) (Array.replicate 257 0.0) k (by simp) (by simp) (by simp)
  refine ⟨?_, h.1⟩
  rw [h.2.2.2.2.2.1]
  simp

/-- `hostCall_allocCalls_initial` applies at `testModule` under `Verified.selectExports`, with
arrays of the largest sizes: its first call of `alloc` returns 4336. -/
example (env : HostEnv Unit) (names : List String) :
    Runs false env (selectExports names testModule) 0 testStore [.i64 (arrayBytes 1177)]
      fun _ out => out = [.i64 4336] := by
  obtain ⟨hR, htop, hfree, hcap⟩ := test_conditions
  have hR' : Ready (selectExports names testModule) testTables testHeap testStore := hR
  have h := (hostCall_allocCalls_initial (prog := Prog.nil) (wrappers := [])
    (pool := Prog.nil.literalPool (tablesEnd testTables)) (minPages := 16) (names := names) env
    hR' htop hfree hcap (Array.replicate 1177 0.0) (Array.replicate 257 0.0)
    (Array.replicate 257 0.0) (by simp) (by simp) (by simp)).2.1
  rw [Array.size_replicate] at h
  exact h.mono fun _ _ hq => hq.2.1

/-- The placement of `#[1.5, -2.0]`, `#[0.25]`, and `#[]` with the word 7 in the store in which
`testModule` starts. -/
def testCall : HostCall := hostCall testHeap testStore #[1.5, -2.0] #[0.25] #[] 7

#guard testCall.params == [.i64 4336, .i64 4408, .i64 4472, .i64 7]
#guard testCall.heap.top == 4480
#guard testCall.heap.free.isEmpty
#guard testCall.store.mem.read64 4336 == 2
#guard testCall.store.mem.read64 4344 == (1.5 : Float).toBits
#guard testCall.store.mem.read64 4352 == (-2.0 : Float).toBits
#guard testCall.store.mem.read64 4408 == 1
#guard testCall.store.mem.read64 4416 == (0.25 : Float).toBits
#guard testCall.store.mem.read64 4472 == 0
#guard testCall.store.mem.read64 4288 == objectMagic
#guard testCall.store.mem.read64 4304 == 24
#guard testCall.store.mem.read64 4360 == objectMagic
#guard testCall.store.mem.read64 4376 == 16
#guard testCall.store.mem.read64 4424 == objectMagic
#guard testCall.store.mem.read64 4440 == 8
#guard testCall.store.mem.read64 4096 == 23
#guard testModule.exports.find? (·.name == "alloc") == some { name := "alloc", funcIdx := 0 }

#print axioms writeArray_at
#print axioms place_newArray
#print axioms place_bump
#print axioms hostCall_steps
#print axioms hostCall_keeps
#print axioms hostCall_apart
#print axioms hostCall_eq
#print axioms hostCall_ready
#print axioms hostCall_layout
#print axioms room_eq
#print axioms hostCall_initial
#print axioms hostCall_initial_ready
#print axioms hostCall_initial_top
#print axioms hostCall_initial_cap
#print axioms hostCall_initial_within
#print axioms compileWith_alloc_export
#print axioms selectExports_alloc_export
#print axioms runtime_selectExports
#print axioms selectExports_runtime
#print axioms hostCall_allocCalls
#print axioms hostCall_allocCalls_initial
#print axioms hostCall_runs
#print axioms hostCall_runs_initial
#print axioms floatWords_ofBits
#print axioms floatWords_iff
#print axioms test_conditions
#print axioms initial_nonvacuous

end Verified.Examples.HostArrays
