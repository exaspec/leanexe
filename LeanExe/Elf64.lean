module

public import LeanExe.FileNat

@[expose] public section

/-! Little-endian ELF64 fields and bytes at a linked symbol. -/

namespace LeanExe.Elf64
open LeanExe.FileNat

structure Disk where
  number : Nat
  size : Nat

def Disk.read (f : Disk) (off width : Nat) : Nat :=
  f.number / 256 ^ off % 256 ^ width

theorem read_byte (f : Disk) {i width : Nat} (lt : i < width) (off : Nat) :
    byteAt (f.read off width) i = byteAt f.number (off+i) := by
  unfold Disk.read byteAt
  have d : 256 ∣ 256 ^ (width - i) := by
    simpa using (Nat.pow_dvd_pow 256 (show 1 ≤ width-i by omega))
  have eq : 256 ^ width = 256 ^ i * 256 ^ (width-i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  rw [eq, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d,
    Nat.div_div_eq_div_mul, Nat.pow_add]

def Disk.section (f : Disk) (i : Nat) := f.read 40 8 + i*64
def Disk.program (f : Disk) (i : Nat) := f.read 32 8 + i*56
def Disk.offset (f : Disk) (i : Nat) := f.read (f.section i + 24) 8
def Disk.length (f : Disk) (i : Nat) := f.read (f.section i + 32) 8

def Disk.headerFor (f : Disk) (machine : Nat) : Bool :=
  f.size ≥ 64 && f.read 0 7 == 0x010102464c457f && f.read 18 2 == machine &&
  f.read 58 2 == 64 && f.section (f.read 60 2) ≤ f.size

/-- Find a defined symbol with the given binding and type byte, name, and size.
Include the terminating NUL so a longer name cannot match. -/
def Disk.symbol (e : Disk) (name : String) (kind len : Nat) : Option Nat := do
  let width := name.toUTF8.size + 1
  let value := natOfBytes name.toUTF8.data.toList
  let t ← (List.range (e.read 60 2)).find? fun i => e.read (e.section i + 4) 4 == 2
  let names := e.read (e.section t + 40) 4
  guard (names < e.read 60 2 && e.read (e.section names + 4) 4 == 3)
  guard (e.read (e.section t + 56) 8 == 24 && e.offset t + e.length t ≤ e.size)
  guard (e.offset names + e.length names ≤ e.size)
  let sym ← (List.range (e.length t / 24)).find? fun i =>
    let p := e.offset t + 24*i
    let key := e.read p 4
    e.read (p+4) 1 == kind && e.read (p+6) 2 != 0 && e.read (p+16) 8 == len &&
    key+width ≤ e.length names && e.read (e.offset names + key) width == value
  return e.read (e.offset t + sym*24 + 8) 8

/-- Translate a symbol's virtual address to an offset in the file, requiring
the entire range to belong to a segment with the given permissions. -/
def Disk.mapped (e : Disk) (addr len flags : Nat) : Option Nat := do
  guard (e.read 54 2 == 56 && e.program (e.read 56 2) ≤ e.size)
  let i ← (List.range (e.read 56 2)).find? fun j =>
    let p := e.program j
    let va := e.read (p+16) 8
    let bytes := e.read (p+32) 8
    e.read p 4 == 1 && e.read (p+4) 4 == flags && va ≤ addr &&
      addr + len ≤ va + bytes && e.read (p+8) 8 + bytes ≤ e.size && bytes ≤ e.read (p+40) 8
  let p := e.program i
  return e.read (p+8) 8 + (addr - e.read (p+16) 8)

theorem Disk.mapped_load {e : Disk} {addr len flags off : Nat}
    (found : e.mapped addr len flags = some off) :
    ∃ j ∈ List.range (e.read 56 2),
      let p := e.program j
      let va := e.read (p+16) 8
      let start := e.read (p+8) 8
      let bytes := e.read (p+32) 8
      e.read p 4 = 1 ∧ e.read (p+4) 4 = flags ∧ va ≤ addr ∧ addr + len ≤ va + bytes ∧
        bytes ≤ e.read (p+40) 8 ∧ start + bytes ≤ e.size ∧ off = start + (addr - va) := by
  unfold mapped at found
  simp only [bind, Option.bind, pure] at found
  split at found
  · contradiction
  split at found
  · contradiction
  next j hit =>
    have info := List.find?_some hit
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at info
    obtain ⟨⟨⟨⟨⟨load, kind⟩, low⟩, high⟩, fits⟩, within⟩ := info
    exact ⟨j, List.mem_of_find?_eq_some hit, load, kind, low, high, within, fits,
      (Option.some.inj found).symm⟩

theorem Disk.mapped_bounds {e : Disk} {addr len flags off : Nat}
    (found : e.mapped addr len flags = some off) : off + len ≤ e.size := by
  obtain ⟨_, _, _, _, low, high, _, fits, pos⟩ := mapped_load found
  omega

def Disk.bytes (f : Disk) (off len : Nat) : List UInt8 :=
  (List.range len).map fun i => byteAt f.number (off + i)

def Disk.agrees (f : Disk) (off len : Nat) (b : ByteArray) : Bool :=
  b.size == len && natOfBytesPaired b.data.toList == f.read off len

theorem Disk.agrees_bytes {f : Disk} {off len : Nat} {b : ByteArray}
    (ok : f.agrees off len b = true) : b.data.toList = f.bytes off len := by
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, natOfBytesPaired_eq] at ok
  apply List.ext_getElem
  · simp [bytes, ok.1]
  intro i hi hj
  have lt : i < len := by simpa [bytes] using hj
  simp only [bytes, List.getElem_map, List.getElem_range, ← read_byte f lt off, ← ok.2]
  exact (byteAt_natOfBytes _ _ hi).symm

/-- A global function of the requested length in a readable, executable load segment. -/
structure FunctionAt (e : Disk) (machine : Nat) (name : String)
    (addr pos len : Nat) (code : ByteArray) : Prop where
  header : e.headerFor machine = true
  executable : e.read 16 2 = 2 ∨ e.read 16 2 = 3
  symbol : e.symbol name 0x12 len = some addr
  mapped : e.mapped addr len 5 = some pos
  inFile : pos + len ≤ e.size
  bytes : (e.bytes pos len).toByteArray = code

theorem functionAt {e : Disk} {machine addr pos len : Nat} {name : String} {code : ByteArray}
    (header : e.headerFor machine = true) (executable : e.read 16 2 = 2 ∨ e.read 16 2 = 3)
    (symbol : e.symbol name 0x12 len = some addr) (mapped : e.mapped addr len 5 = some pos)
    (bytes : e.agrees pos len code = true) :
    FunctionAt e machine name addr pos len code := by
  refine ⟨header, executable, symbol, mapped, Disk.mapped_bounds mapped, ?_⟩
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray, Disk.agrees_bytes bytes]

theorem FunctionAt.transfer {e : Disk} {machine addr pos len : Nat} {name : String}
    {code : ByteArray} (h : FunctionAt e machine name addr pos len code)
    {P : ByteArray → Prop} (proof : P code) : P (e.bytes pos len).toByteArray :=
  h.bytes.symm ▸ proof

#print axioms Disk.mapped_load
#print axioms Disk.mapped_bounds
#print axioms functionAt
#print axioms FunctionAt.transfer

end LeanExe.Elf64
