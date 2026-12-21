module

public import DirectX86.HeapBytes
public import LeanExe.ProofKit.Memory

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Wasm
variable {X : Setting} {v : MachineView} {base cap : Nat} {mem : Mem} {p : UInt32}

theorem read64_eq (mem : Mem) (p : UInt32) :
    Bits.toBytes (mem.read64 p).toBitVec = raw (mem.readBytes p.toNat 8) := by
  apply bytes_eq_of_value_eq
  · rw [raw_length]
    rfl
  rw [Encode.valueOf_toBytes (by decide)]
  change (mem.read64 p).toNat = (mem.bytes p.toNat).toNat +
    256 * ((mem.bytes (p.toNat+1)).toNat +
    256 * ((mem.bytes (p.toNat+2)).toNat +
    256 * ((mem.bytes (p.toNat+3)).toNat +
    256 * ((mem.bytes (p.toNat+4)).toNat +
    256 * ((mem.bytes (p.toNat+5)).toNat +
    256 * ((mem.bytes (p.toNat+6)).toNat +
    256 * ((mem.bytes (p.toNat+7)).toNat +
    256 * (0))))))))
  rw [Verified.Wasi.toNat_read64]
  omega

theorem byte_eq (n : UInt8) : Bits.toBytes n.toBitVec = [n.toBitVec] := by
  apply bytes_eq_of_value_eq rfl
  rw [Encode.valueOf_toBytes (by decide)]

theorem Heap.read64 (h : Heap X v base cap mem) (limit : p.toNat+8 ≤ cap) :
    mapped X v (base+p.toNat) (Bits.toBytes (mem.read64 p).toBitVec) := by
  rw [read64_eq]
  exact h.read limit

theorem Heap.write64 (h : Heap X v base cap mem) (apart : v.kernel.space.Apart)
    (limit : p.toNat+8 ≤ cap) (val : UInt64) :
    Heap X (putBytes v (base+p.toNat) (Bits.toBytes val.toBitVec)) base cap (mem.write64 p val) := by
  have hit := h.write (bs := (mem.write64 p val).readBytes p.toNat 8) apart limit
  have eq : mem.write64 p val =
      mem.writeBytes p.toNat ((mem.write64 p val).readBytes p.toNat 8) :=
    writeBytes_eq rfl fun _ sep => ProofKit.Memory.write64_bytes_outside mem p val sep
  rwa [← eq,← read64_eq,ProofKit.Memory.read64_write64] at hit

theorem Heap.write8 (h : Heap X v base cap mem) (apart : v.kernel.space.Apart)
    (limit : p.toNat+1 ≤ cap) (val : UInt8) :
    Heap X (putBytes v (base+p.toNat) (Bits.toBytes val.toBitVec)) base cap (mem.write8 p val) := by
  have hit := h.write (bs := (mem.write8 p val).readBytes p.toNat 1) apart limit
  have eq : mem.write8 p val =
      mem.writeBytes p.toNat ((mem.write8 p val).readBytes p.toNat 1) := by
    refine writeBytes_eq rfl ?_
    intro i sep
    simp [Mem.write8,show i ≠ p.toNat by omega]
  rw [← eq] at hit
  simpa [byte_eq,raw,Mem.readBytes,Mem.write8] using hit

#print axioms Heap.write64
#print axioms Heap.write8

end LeanExe.X86.Execution
