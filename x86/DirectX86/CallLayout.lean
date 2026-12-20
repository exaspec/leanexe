module

public import DirectX86.CallMemory

/-! Machine preconditions for a stack function with a short argument
vector. The caller may place the instance and vector on either side
of the stack, as long as they do not alias live slots. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot
open LeanExe.X86.FrameEntry LeanExe.X86.Budget LeanExe.X86.Native.FrameContract

def stop (start k : Nat) (body : List UInt8) := (start + 38) + exitOffset k body

structure Layout (X : Setting) (a : IntRegs) (v : MachineView) (start k n m size : Nat)
    (sp base p q balance : U64) (caller args scratch : Words)
    (guardBytes reserve body restore : List UInt8) (r : Nat := k) : Prop where
  entry : Entry X v a start 3 sp p balance caller guardBytes reserve
  valid : (caller 2).toBitVec.toNat < 2^47
  pointer : a.gpr.get .rsi = q
  alloc : sp - Bits.ofNat 64 size = base
  frame : Cells X (start+38) (window k body r) base n scratch v
  vector : Cells X (start+38) (window k body r) q m args v
  exitCode : PointsTo v.kernel.space X.footprint v.mem .execute (stop start k body)
    (restore.map UInt8.toBitVec)
  codeField : stop start k body + 21 ≤ p.toNat
  codeFrame : stop start k body + 21 ≤ base.toNat
  codeVector : stop start k body + 21 ≤ q.toNat
  stack : base.toNat + 8*n ≤ sp.toNat
  fieldFrame : base.toNat + 8*n ≤ p.toNat ∨ p.toNat + 8 ≤ base.toNat
  vectorField : q.toNat + 8*m ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat
  vectorStack : q.toNat + 8*m ≤ base.toNat ∨ sp.toNat + 24 ≤ q.toNat

variable {X : Setting} {a : IntRegs} {v : MachineView} {start k n m size charge : Nat}
    {sp base p q balance : U64} {caller args scratch : Words}
    {guardBytes reserve body restore : List UInt8}

theorem windowLength (k : Nat) (body : List UInt8) {r : Nat} :
    (window k body r).length = 15*k + body.length + 19 := by
  simp only [window, List.length_append, List.length_map, argLength]
  rw [← Nat.add_assoc]
  rfl

theorem Layout.mapped {r : Nat} (l : Layout X a v start k n m size sp base p q balance caller args scratch
    guardBytes reserve body restore r) (len : (restore.map UInt8.toBitVec).length = 21)
    (charge : Nat) :
    let w := activeView v a sp p balance charge
    Cells X (start+38) (window k body r) base n scratch w ∧
    Cells X (start+38) (window k body r) q m args w ∧
    PointsTo w.kernel.space X.footprint w.mem .execute (stop start k body)
      (restore.map UInt8.toBitVec) := by
  have room := l.entry.cells.room
  have limit := l.codeField
  have fit := l.codeFrame
  have stack := l.stack
  have sep := l.vectorStack
  have short : start + 38 + (window k body r).length ≤ stop start k body := by
    rw [windowLength, stop, exitOffset]
    omega
  have apart := l.frame.apart
  have paid := Outside.budget (X := X) (p := p) apart (balance - Bits.ofNat 64 charge)
  have savedRegs := Outside.saves (X := X) (sp := sp) a
    (v := rewritten v p (balance - Bits.ofNat 64 charge)) apart room
  refine ⟨Outside.entryCells l.frame room (by omega) (by omega) l.fieldFrame (.inl stack),
    Outside.entryCells l.vector room (by omega) (by omega) l.vectorField (by omega), ?_⟩
  exact savedRegs.keep (paid.keep l.exitCode (.inl (by omega))) (.inl (by omega))

#print axioms Layout.mapped

end LeanExe.X86.Copy
