module

public import DirectX86.FixedBasic

@[expose] public section

namespace LeanExe.X86.Execution.Sim.Fixed
open Wasm Verified

open LeanExe.Runtime

variable {S : List Sig} {Γ : List Ty} {t : Ty} {p : Program}

@[x86_code] theorem wordsIn (ty : ValueType) : Code (ofWordCode ty) := by
  cases ty <;> exact ⟨1,rfl⟩

@[x86_code] theorem wordsOut (ty : ValueType) : Code (toWordCode ty) := by
  cases ty <;> exact ⟨1,rfl⟩

@[x86_code] theorem loadWords (ptr w flag j : Nat) (ts : List ValueType) :
    Code (loadWordsCode ptr w flag j ts) := by
  induction ts generalizing j <;> simp only [loadWordsCode, wordAddrCode, x86_code, *]

@[x86_code] theorem storeWords (h ptr w j src : Nat) (ts : List ValueType) :
    Code (storeWordsCode h ptr w j src ts) := by
  induction ts generalizing j src <;> simp only [storeWordsCode, wordAddrCode, x86_code, *]

@[x86_code] theorem loadFields (h ptr : Nat) (ts : List ValueType) (ws cs i : Nat)
    (fs : List Bool) : Code (treeLoadFields h ptr ts ws cs i fs) := by
  induction fs generalizing ts ws cs i with
  | nil => exact nil
  | cons f _ ih => cases f <;> simp only [treeLoadFields, ih, x86_code]

@[x86_code] theorem storeFields (h ptr : Nat) (ts : List ValueType) (ws cs i : Nat)
    (fs : List Bool) : Code (treeStoreFields h ptr ts ws cs i fs) := by
  induction fs generalizing ts ws cs i with
  | nil => exact nil
  | cons f _ ih => cases f <;> simp only [treeStoreFields, ih, x86_code]

@[x86_code] theorem loadHeaps (ptr : Nat) (fs : List TreeField) (a b n : Nat) :
    Code (treeLoadHeaps ptr fs a b n) := by
  induction fs generalizing a b n with
  | nil => exact nil
  | cons f _ ih => cases f <;> simp only [treeLoadHeaps, ih, x86_code]

@[x86_code] theorem storeHeaps (ptr : Nat) (fs : List TreeField) (a b n : Nat) :
    Code (treeStoreHeaps ptr fs a b n) := by
  induction fs generalizing a b n with
  | nil => exact nil
  | cons f _ ih => cases f <;> simp only [treeStoreHeaps, ih, x86_code]

@[x86_code] theorem allocate (len ptr : Nat) : Code (allocBlockCode len ptr) := ⟨2,rfl⟩

@[x86_code] theorem arrayAlloc (count ptr : Nat) : Code (allocArrayCode count ptr) := ⟨2,rfl⟩

@[x86_code] theorem arrayMove (src dst count index : Nat) :
    Code (copyIntoCode src dst count index) := ⟨4,rfl⟩

@[x86_code] theorem shiftUp (ptr lo index k : Nat) : Code (shiftUpCode ptr lo index k) :=
  ⟨3,rfl⟩

@[x86_code] theorem request (total cap : Nat) : Code (requestCode total cap) := ⟨3,rfl⟩

@[x86_code] theorem byteCopy (src len base : Nat) : Code (Bytes.copyOwnedCode src len base) :=
  ⟨5,rfl⟩

@[x86_code] theorem byteGet (src len index : Nat) : Code (Bytes.getCode src len index) := ⟨3,rfl⟩

@[x86_code] theorem byteNormalize (src len : Nat) : Code (Bytes.normalizeCode src len) := ⟨3,rfl⟩

@[x86_code] theorem literal (src : UInt64) (bs : List UInt8) (base : Nat) :
    Code (Bytes.literalCode src bs base) := ⟨5,rfl⟩

@[x86_code] theorem byteBuild (count dst index : Nat) :
    Code (Bytes.buildCode count dst index p) ↔ Code p := by
  simp only [Bytes.buildCode, Bytes.buildLoopCode, x86_code]

@[x86_code] theorem header (ptr : Nat) (offset : UInt64) :
    Code (headerStore ptr offset p) ↔ Code p := by
  simp only [headerStore, x86_code]

@[x86_code] theorem select (tag : Program) (pairs : List (UInt64 × UInt64)) (valid : Code tag) :
    Code (selectChain tag pairs) := by
  induction pairs with
  | nil => exact ⟨1,rfl⟩
  | cons pair rest ih =>
    cases rest with
    | nil => exact ⟨1,rfl⟩
    | cons => simp only [selectChain, x86_code, valid, ih]

@[x86_code] theorem tag (ptr : Nat) : Code (treeTagCode ptr) := ⟨1,rfl⟩

@[x86_code] theorem tree (shape : TreeShape) (src base : Nat) :
    Code (treeCopyCode shape src base) := by
  simp only [treeCopyCode, treeCopyAllocate, treeCopyBegin, treeCopyBody, treeCopyWidth,
    treeCopySlot, treeCopyFinish, treeCopyRead, treeCopyAdvance, treeCopyArray,
    restoreRecordCode, treeCopyTest, treeCopyArrayTest, treeCopyBufferTest, treeCopyBuffer,
    TreeShape.selectCode, copyArrayCode, headerLoad, treeSlotAddress, x86_code]

@[x86_code] theorem copy (h : Nat) (t : Ty) (src base : Nat) : Code (copyCode h t src base) := by
  induction t generalizing src <;>
    simp only [copyCode, copyArrayCode, treeHeaderCopyCode, x86_code, *]

#print axioms tree
#print axioms copy

end LeanExe.X86.Execution.Sim.Fixed
