module

public import DirectX86.MappedStore
public import Verified.Wasi.Scratch
public import Verified.Wasi.SysWords

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Execution
open Dispatch Wasm

abbrev raw (bytes : List UInt8) := bytes.map UInt8.toBitVec
abbrev bytes32 (n : UInt32) := Bits.toBytes n.toBitVec

theorem raw_length (bs : List UInt8) : (raw bs).length = bs.length := List.length_map _

theorem read32_eq (mem : Mem) (p : UInt32) :
    bytes32 (mem.read32 p) = raw (mem.readBytes p.toNat 4) := by
  apply bytes_eq_of_value_eq
  · rw [raw_length]
    rfl
  rw [bytes32, Encode.valueOf_toBytes (by decide)]
  change (mem.read32 p).toNat = (mem.bytes p.toNat).toNat +
    256 * ((mem.bytes (p.toNat+1)).toNat + 256 * ((mem.bytes (p.toNat+2)).toNat +
      256 * ((mem.bytes (p.toNat+3)).toNat + 256 * 0)))
  rw [Verified.Wasi.toNat_read32]
  omega

theorem writeBytes_eq {mem next : Mem} {start size : Nat} (pages : next.pages = mem.pages)
    (outside : ∀ i, i < start ∨ start+size ≤ i → next.bytes i = mem.bytes i) :
    next = mem.writeBytes start (next.readBytes start size) := by
  have eq : next.bytes = (mem.writeBytes start (next.readBytes start size)).bytes := by
    funext i
    simp only [Mem.writeBytes]
    by_cases interval : start ≤ i ∧ i < start + size
    · rw [dite_eq_left (by simpa [Mem.readBytes] using interval)]
      simp only [Mem.readBytes, List.getElem_map, List.getElem_range, Nat.add_sub_of_le interval.1]
    · rw [dite_eq_right (by simpa [Mem.readBytes] using interval)]
      exact outside _ (by omega)
  exact congrArg₂ Mem.mk pages eq

theorem write32_eq (mem : Mem) (p n : UInt32) :
    mem.write32 p n = mem.writeBytes p.toNat ((mem.write32 p n).readBytes p.toNat 4) :=
  writeBytes_eq rfl (fun _ h => Verified.Wasi.write32_bytes_outside _ _ _ (by omega))

theorem written32 (mem : Mem) (p n : UInt32) :
    raw ((mem.write32 p n).readBytes p.toNat 4) = bytes32 n := by
  rw [← read32_eq, Verified.Wasi.read32_write32]

def Heap (X : Setting) (v : MachineView) (base cap : Nat) (mem : Mem) : Prop :=
  ∀ i, i < cap → mapped X v (base+i) [(mem.bytes i).toBitVec]

variable {X : Setting} {v : MachineView} {base cap off n : Nat} {mem : Mem} {p : UInt32}

theorem Heap.read (h : Heap X v base cap mem) (limit : off+n ≤ cap) :
    mapped X v (base+off) (raw (mem.readBytes off n)) := by
  apply mapped.of_bytes
  intro i b found
  have lt := (List.getElem?_eq_some_iff.mp found).1
  simp only [raw, Mem.readBytes, List.length_map, List.length_range] at lt
  rw [raw, List.getElem?_map, Mem.readBytes_getElem? _ _ _ i lt] at found
  cases found
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem Heap.read32 (h : Heap X v base cap mem) (limit : p.toNat+4 ≤ cap) :
    mapped X v (base+p.toNat) (bytes32 (mem.read32 p)) := by
  rw [read32_eq]
  exact h.read limit

theorem Heap.write (h : Heap X v base cap mem) (apart : v.kernel.space.Apart)
    {bs : List UInt8} (limit : off+bs.length ≤ cap) :
    Heap X (putBytes v (base+off) (raw bs)) base cap (mem.writeBytes off bs) := by
  have full := h.read limit
  have held := mapped.put (ys := raw bs) full apart
    (by simp [raw, Mem.readBytes])
  intro i lt
  simp only [Mem.writeBytes]
  split
  next inside =>
    have eq : (raw bs)[i-off]? = some (bs[i-off]'(by omega)).toBitVec := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [show base+i = base+off+(i-off) by omega]
    exact held.atByte eq
  next outside =>
    refine mapped.keep (h i lt) apart ?_
    rw [raw_length]
    change base+i+1 ≤ base+off ∨ _
    omega

theorem Heap.write32 (h : Heap X v base cap mem) (apart : v.kernel.space.Apart)
    (limit : p.toNat+4 ≤ cap) (val : UInt32) :
    Heap X (putBytes v (base+p.toNat) (bytes32 val)) base cap (mem.write32 p val) := by
  have hit := h.write (bs := (mem.write32 p val).readBytes p.toNat 4) apart limit
  rw [written32, ← write32_eq] at hit
  exact hit

#print axioms Heap.read32
#print axioms Heap.write32

end LeanExe.X86.Execution
