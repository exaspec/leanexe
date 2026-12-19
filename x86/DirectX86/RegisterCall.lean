module

public import DirectX86.RegisterInterval
public import DirectX86.CallFile

/-! Execute the register path of a mapped module function, including
the parameter and result transfers and both frame transitions. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot
open LeanExe.X86.Runtime LeanExe.X86.Register

/-- The extra words charged by the register backend are immediately
below the frame. They start with arbitrary data. -/
structure Temporaries (exe : Disk) (pos len extra : Nat) (X : Setting) (v : MachineView)
    (start m : Nat) (sp base p q low : U64) (tmp : Words) : Prop where
  cells : Cells X start (exe.codeSlice pos len) low extra tmp v
  adjacent : low.toNat + 8*extra = base.toNat
  field : p.toNat + 8 ≤ low.toNat ∨ sp.toNat + 24 ≤ p.toNat
  vector : q.toNat + 8*m ≤ low.toNat ∨ sp.toNat + 24 ≤ q.toNat

variable {k : Nat}

def registerSteps (t : Tree k) (words : Words) : Nat :=
  4 + (1 + steps (args k words) t + k) + 2*k + 14

theorem register_call {fn : Wasm.Function} {t : Tree k} {exe : Disk} {pos size charge n : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView} {start m : Nat}
    {sp base p q balance low : U64} {caller words scratch tmp : Words}
    (frame : FrameContract fn (peak t) size charge (exe.bytes pos 17) (exe.bytes (pos+17) 21)
      (exe.bytes (pos + exitAt k (body t)) 21))
    (matchCode : exe.codeSlice (pos+38) (Copy.window k (body t)).length = Copy.window k (body t))
    (checks : Copy.Checks k) (small : k ≤ 3) (room : k < n)
    (layout : MappedCall exe pos (exitAt k (body t)+21) size n X a v start m sp base p q
      balance caller words scratch)
    (temp : Temporaries exe pos (exitAt k (body t)+21) (peak t) X v start m sp base p q low tmp)
    (policy : Budget.restartSafe X.config) (enough : charge ≤ balance.toNat)
    (params : k ≤ m) (space : 0 < m) :
    Reaches X (Copy.Success X a v (caller 2).toBitVec p q balance low sp m words
      (t.close (args k words)).eval.toUInt64) (registerSteps t words) a v := by
  have fit : 38 + (Copy.window k (body t)).length ≤ exitAt k (body t)+21 := by
    rw [Copy.windowLength, exitAt, Copy.exitOffset]
    omega
  have region := Disk.cells temp.cells 38 _ fit
  rw [matchCode] at region
  have limit := temp.cells.before
  rw [Disk.codeSliceLength] at limit
  have field := temp.field
  have stack := layout.stack
  have same : args k (Copy.placed scratch words k) = args k words := by
    funext i
    simp [args, Copy.placed, i.isLt]
  have op := @Register.interval k n t small room (Copy.placed scratch words k)
  dsimp only at op
  rw [same] at op
  have run := Copy.invokeBody frame policy enough (layout.layout matchCode) checks params space room
    region temp.adjacent (by simp only [Copy.stop, exitAt, Nat.add_assoc] at limit ⊢; exact limit)
    (by omega) temp.vector op
  rw [put, ite_eq_left (Eq.refl k)] at run
  exact run

#print axioms register_call

end LeanExe.X86.Link
