module

public import LeanExe.Elf64

@[expose] public section

/-! Link-time preservation of the actual object payloads. Read ELF64 section
and program headers in little-endian order. The comparison is made at the
address of each named symbol in the file-backed part of a LOAD segment. -/

namespace LeanExe.X86.Link
open LeanExe.FileNat

abbrev Disk := Elf64.Disk

export LeanExe.Elf64 (read_byte)

def Disk.header (f : Disk) : Bool := f.headerFor 62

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
