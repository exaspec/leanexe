module

public import DirectX86.StackCall
public import DirectX86.StackArtifact

/-! A single mapping of all the linked bytes discharges the separate
instruction-fetch requirements for entry, copies, body and return. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Copy

def Disk.codeSlice (exe : Disk) (pos len : Nat) := (exe.bytes pos len).map UInt8.toBitVec

theorem Disk.codeSliceLength (exe : Disk) (pos len : Nat) :
    (exe.codeSlice pos len).length = len := by simp [codeSlice, bytes]

theorem Disk.cells {X : Setting} {v : MachineView} {start pos len n : Nat}
    {sp : U64} {ws : Words} {exe : Disk}
    (cells : Cells X start (exe.codeSlice pos len) sp n ws v) (off size : Nat)
    (fit : off + size ≤ len) :
    Cells X (start + off) (exe.codeSlice (pos + off) size) sp n ws v := by
  have bound := cells.before
  rw [codeSliceLength] at bound
  have code := cells.text.drop off
  unfold codeSlice at code
  rw [show len = off + (size + (len - (off + size))) by omega, exe.split pos off,
    List.map_append, List.drop_left' (by simp [Disk.bytes]),
    exe.split _ size, List.map_append] at code
  exact ⟨cells.apart, by rw [codeSliceLength]; omega, cells.aligned, cells.room, code.left, cells.data⟩

/-- The source of all executable bytes is one disk slice. All data
regions must be below 2^47, aligned and independently mapped. -/
structure MappedCall (exe : Disk) (pos len size n : Nat) (X : Setting) (a : IntRegs)
    (v : MachineView) (start m : Nat) (sp base p q balance : U64)
    (caller args scratch : Words) : Prop where
  rip : a.rip = pc start 0
  rsp : a.gpr.get .rsp = sp + 16
  valid : (caller 2).toBitVec.toNat < 2^47
  instanceLow : (a.gpr.get .rdi).toNat + 40 ≤ 2^47
  field : a.gpr.get .rdi + 32 = p
  pointer : a.gpr.get .rsi = q
  alloc : sp - Bits.ofNat 64 size = base
  funds : Budget.Field X v p balance
  saves : Cells X start (exe.codeSlice pos len) sp 3 caller v
  frame : Cells X start (exe.codeSlice pos len) base n scratch v
  vector : Cells X start (exe.codeSlice pos len) q m args v
  codeField : start + len ≤ p.toNat
  stack : base.toNat + 8*n ≤ sp.toNat
  fieldStack : p.toNat + 8 ≤ base.toNat ∨ sp.toNat + 24 ≤ p.toNat
  vectorField : q.toNat + 8*m ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat
  vectorStack : q.toNat + 8*m ≤ base.toNat ∨ sp.toNat + 24 ≤ q.toNat

def exitAt (k : Nat) (body : List UInt8) := 38 + exitOffset k body

theorem MappedCall.layout {exe : Disk} {pos size n start k r m : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView} {sp base p q balance : U64}
    {caller args scratch : Words} {body : List UInt8}
    (h : MappedCall exe pos (exitAt k body + 21) size n X a v start m sp base p q balance
      caller args scratch)
    (matchCode : exe.codeSlice (pos+38) (window k body r).length = window k body r) :
    Layout X a v start k n m size sp base p q balance caller args scratch
      (exe.bytes pos 17) (exe.bytes (pos+17) 21) body (exe.bytes (pos + exitAt k body) 21) r := by
  have frame := h.frame.before
  have vector := h.vector.before
  rw [Disk.codeSliceLength] at frame vector
  have sizeOK : 38 + (window k body r).length ≤ exitAt k body + 21 := by
    rw [windowLength, exitAt, exitOffset]
    omega
  have offset : stop start k body = start + exitAt k body := by simp [stop, exitAt, Nat.add_assoc]
  have stack := h.stack
  have sep := h.fieldStack
  have limit := h.codeField
  have bank := Disk.cells h.frame 38 _ sizeOK
  have slots := Disk.cells h.vector 38 _ sizeOK
  rw [matchCode] at bank slots
  refine ⟨⟨h.rip, h.rsp, h.instanceLow, h.field, by omega, by omega, by decide,
    (Disk.cells h.saves 0 17 (by omega)).text, Disk.cells h.saves 17 21 (by omega), h.funds⟩,
    h.valid, h.pointer, h.alloc, bank, slots, ?_, by omega, by omega, by omega,
    stack, by omega, h.vectorField, h.vectorStack⟩
  rw [offset]
  exact (Disk.cells h.saves (exitAt k body) 21 (Nat.le_refl _)).text

#print axioms MappedCall.layout

end LeanExe.X86.Link
