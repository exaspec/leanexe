module

public import LeanExe.FileNat

@[expose] public section

/-! Link-time preservation of the actual object payloads. Read ELF64 section
and program headers in little-endian order. The comparison is made at the
address of each named symbol in the file-backed part of a LOAD segment. -/

namespace LeanExe.X86.Link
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

def Disk.header (f : Disk) : Bool :=
  f.size ≥ 64 && f.read 0 7 == 0x010102464c457f && f.read 18 2 == 62 &&
  f.read 58 2 == 64 && f.section (f.read 60 2) ≤ f.size

/-- Find a defined global symbol of the requested type, name and exact size.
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

inductive Payload | code | info

def Payload.index : Payload → Nat | .code => 1 | .info => 2

def locate (o e : Disk) (part : Payload) : Option Nat := do
  let i := part.index
  let n := o.length i
  guard (o.header && o.read 16 2 == 1 && i < o.read 60 2 && o.read (o.section i + 4) 4 == 1)
  guard (o.read (o.section i + 8) 8 == (match part with | .code => 6 | .info => 2))
  guard (0 < n && o.offset i + n ≤ o.size && e.header && (e.read 16 2 == 2 || e.read 16 2 == 3))
  let (name, kind, flags) := match part with
    | .code => ("lx_code", 0x12, 5)
    | .info => ("lx_info", 0x11, 4)
  let addr ← e.symbol name kind n
  e.mapped addr n flags

def check (o e : Disk) (part : Payload) : Bool :=
  match locate o e part with
  | none => false
  | some off => o.read (o.offset part.index) (o.length part.index) == e.read off (o.length part.index)

def Preserved (o e : Disk) (part : Payload) : Prop :=
  ∃ off, locate o e part = some off ∧
    ∀ i, i < o.length part.index →
      byteAt o.number (o.offset part.index + i) = byteAt e.number (off + i)

theorem preserved {o e : Disk} {part : Payload} (h : check o e part = true) :
    Preserved o e part := by
  unfold check at h
  split at h
  · contradiction
  next off loc =>
    refine ⟨off, loc, fun i lt => ?_⟩
    rw [← read_byte o lt, ← read_byte e lt, beq_iff_eq.mp h]

#print axioms preserved

end LeanExe.X86.Link
