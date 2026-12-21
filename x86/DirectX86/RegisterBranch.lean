module

public import DirectX86.RegisterCode

/-! The two paths of a selection have different instruction counts.
The sign bit chooses both the count and the resulting register file. -/

@[expose] public section

open X86 X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Register
open LeanExe.X86.Dispatch LeanExe.X86.Slot LeanExe.X86.Runtime

variable {df : Bool} {bytes : List Byte} {i j start n k : Nat} {a : IntRegs} {v initial : MachineView}
    {sp : U64} {ws : Words} {X : Setting} {g : Registers} {post : IntRegs → MachineView → Prop}

theorem Span.head {instr : Instr} {rest : Code} (h : Span bytes i j (instr :: rest)) :
    ∃ mid, Span bytes i mid [instr] ∧ Span bytes mid j rest :=
  Span.split (x := [instr]) h

def choose (g : Registers) : Registers :=
  if (g.get .r8).msb then g.set .rax (g.get .rcx) else g

theorem Cursor.choose (c : Cursor X start bytes sp n initial df i g ws a v)
    (enc : Span bytes i j (ifNegative .r8 [mov .rax .rcx]))
    (next : ∀ b w, Cursor X start bytes sp n initial df j (Register.choose g) ws b w →
      Reaches X post k b w) :
    Reaches X post (k + (if (g.get .r8).msb then 1 else 0) + 2) a v := by
  unfold ifNegative at enc
  obtain ⟨j1, test, tail⟩ := enc.head
  obtain ⟨j2, jump, move⟩ := tail.head
  obtain ⟨u, rfl, first⟩ := test.one
  obtain ⟨w, rfl, second⟩ := jump.one
  have target : pc start (i+u+w) + codeSize [mov .rax .rcx] = pc start j := by
    unfold pc
    rw [move.after, ← Nat.add_assoc start (i+u+w)]
    exact (BitVec.ofNat_add ..).symm
  have low : (pc start (i+u+w) + codeSize [mov .rax .rcx]).toNat < 2 ^ 47 := by
    rw [target]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left move.bound start) c.cells.low)
  refine Dispatch.next c.cells.text c.cells.low first c.rip fun _ _ _ _ _ =>
    Dispatch.testFlags fun f _ sign kept => ?_
  change f.sf = (a.gpr.get .r8).msb at sign
  rw [c.regs] at sign
  refine Dispatch.next c.cells.text c.cells.low second rfl fun _ _ _ _ _ =>
    .jcc low (fun taken => ?_) fun skipped => ?_
  · change (!f.sf) = true at taken
    simp only [sign, Bool.not_eq_true'] at taken
    simp only [taken, Bool.false_eq_true, ite_eq_right, not_false_eq_true, Nat.add_zero]
    apply next
    rw [Register.choose, taken]
    exact ⟨target, c.regs, c.cells, c.outside, kept.trans c.direction⟩
  · change (!f.sf) = false at skipped
    simp only [sign, Bool.not_eq_false'] at skipped
    rw [ite_eq_left skipped]
    have before : Cursor X start bytes sp n initial df (i+u+w) g ws
        { a with flags := f, rip := pc start (i+u+w) } v := ⟨rfl, c.regs, c.cells, c.outside, kept.trans c.direction⟩
    refine before.sets move .mov fun b z after => next b z ?_
    rw [Register.choose, ite_eq_left skipped]
    exact after

#print axioms Cursor.choose

end LeanExe.X86.Register
