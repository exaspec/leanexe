module

public import DirectX86.RegisterStore
public import DirectX86.BodyInterval

/-! From live parameter slots to the result slot, across loads, the
register tree and its temporary pushes, and the long-displacement store. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Runtime

variable {k n : Nat}

def args (k : Nat) (ws : Words) : Fin k → UInt64 := fun i => ws i.val

theorem target_reg (i : Fin k) : target i.val = reg i := by
  unfold reg
  split <;> simp_all [target]

theorem interval (t : Tree k) (small : k ≤ 3) (room : k < n) (ws : Words) :
    let tuple := args k ws
    let y := (t.close tuple).eval.toUInt64
    BodyInterval n (Native.peak t) ws (put ws k y) (body t) (1 + steps tuple t + k) := by
  intro tuple y X start base low a v tmp pre post text atOp scratch adjacent
  obtain ⟨j, enc, storeOp, length⟩ := bodySpan t small pre post
  obtain ⟨_, loadsOp, treeOp⟩ := enc.split
  obtain ⟨rip, rsp, cells⟩ := atOp
  refine (loads small (Nat.le_of_lt room) loadsOp cells rip rsp).bind ?_
  rintro b _ ⟨rfl, entry, stack, ctx, vector, quiet, values⟩
  have inputs : ∀ i, b.gpr.get (reg i) = (tuple i).toBitVec := by
    intro i
    rw [← target_reg i]
    exact values i i.isLt
  have top : b.gpr.get .rsp = addr low (Native.peak t) := by
    rw [stack]
    apply BitVec.eq_of_toNat_eq
    change BitVec.toNat low + 8 * Native.peak t = BitVec.toNat base at adjacent
    simp [addr, disp, Bits.ofNat, BitVec.toNat_add]
    omega
  refine (run t inputs treeOp scratch entry top (Nat.le_refl _)).bind ?_
  rintro c w ⟨done, kept, sp, word, outside⟩
  have still := outside.cells cells scratch.before (.inr (Nat.le_of_eq adjacent))
  refine (writeResult (y := y) room storeOp still done (sp.trans stack) word).mono ?_
  rintro b z ⟨stored, regs, localMem⟩
  rw [length] at stored
  refine ⟨stored, ?_, ?_, ?_, ?_⟩
  · rw [regs, kept .r12 (by decide) (by decide) (by decide) (by decide), ctx]
  · rw [regs, kept .r13 (by decide) (by decide) (by decide) (by decide), vector]
  · refine quiet.trans ?_
    intro r hr
    rw [regs]
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact kept _ (by decide) (by decide) (by decide) (by decide)
  · exact (outside.widen (Nat.le_refl _) (by omega)).trans (localMem.widen (by omega) (by omega))

#print axioms interval

end LeanExe.X86.Register
