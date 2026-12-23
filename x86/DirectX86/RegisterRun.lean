module

public import DirectX86.RegisterTree

/-! Whole register trees in their actual machine layout. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Runtime

variable {bytes : List Byte} {i j start n arity : Nat} {a : IntRegs} {v : MachineView}
    {sp : U64} {ws : Words} {X : Setting} {args : Fin arity → UInt64}

theorem run (t : Tree arity) (inputs : ∀ i, a.gpr.get (reg i) = (args i).toBitVec)
    (enc : Span bytes i j t.code) (cells : Cells X start bytes sp n ws v)
    (rip : a.rip = pc start i) (rsp : a.gpr.get .rsp = addr sp n) (room : Native.peak t ≤ n) :
    Reaches X (fun b w => b.rip = pc start j ∧ Kept a.gpr b.gpr ∧
      b.gpr.get .rsp = a.gpr.get .rsp ∧ b.gpr.get .rax = (t.close args).eval.toBitVec ∧
      b.flags.df = a.flags.df ∧ Outside X sp n v w) (steps args t) a v := by
  have cur : Cursor X start bytes sp n v a.flags.df i a.gpr ws a v := ⟨rip, rfl, cells, .refl, rfl⟩
  rw [← Nat.zero_add (steps args t)]
  refine cur.tree t inputs enc (.refl _) rsp (Nat.le_refl _) room fun b w r us h kept top y _ => ?_
  rw [Reaches]
  exact ⟨h.rip, h.regs.symm ▸ kept, by rw [h.regs, top, rsp], by rw [h.regs, y],
    h.direction, h.outside⟩

#print axioms run

end LeanExe.X86.Register
