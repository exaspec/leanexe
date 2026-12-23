module

public import DirectX86.NearCall
public import DirectX86.CallFile

/-! Fetch a direct CALL at an arbitrary site and establish a mapped
callee entry. No initial value is assumed for the return-address slot. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Runtime LeanExe.X86.Slot LeanExe.X86.Dispatch

structure DirectCall (X : Setting) (a : IntRegs) (v : MachineView)
    (site start : Nat) (offset : U64) (code : List Byte) : Prop where
  atSite : a.rip = pc site 0
  instruction : Encoded code 0 5 (.branch (.call .b64 offset))
  mapped : PointsTo v.kernel.space X.footprint v.mem .execute site code
  below : site + code.length < 2^47
  target : pc site 5 + offset = pc start 0

variable {X : Setting} {a : IntRegs} {v : MachineView} {site start : Nat}
  {offset sp : U64} {code text : List Byte} {caller : Words}

def returnSlot (caller : Words) (site : Nat) := put caller 2 (.ofBitVec (pc site 5))

theorem DirectCall.valid (h : DirectCall X a v site start offset code) :
    (pc site 5).toNat < 2^47 := by
  have := h.instruction.1
  have := h.below
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem DirectCall.enter (h : DirectCall X a v site start offset code)
    (rsp : a.gpr.get .rsp = sp + 24) (slots : Cells X start text sp 3 caller v) :
    Reaches X (fun b w =>
      b.rip = pc start 0 ∧ b.gpr = a.gpr.set .rsp (sp+16) ∧ b.flags = a.flags ∧
      Cells X start text sp 3 (returnSlot caller site) w ∧ Outside X sp 3 v w) 1 a v := by
  have ok : 2 < 3 := by decide
  have held := slots.data 2 ok .write (.inr rfl)
  obtain ⟨align, low⟩ := slots.limits ok
  have top : addr sp 2 = sp + 16 := rfl
  have target : (pc site 5 + offset).toNat < 2^47 := by
    rw [h.target]
    have := slots.low
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Dispatch.next h.mapped h.below h.instruction h.atSite fun _ _ _ plain restarts =>
    nearCall plain restarts align low ?_ held rfl target ?_
  · rw [top, rsp, BitVec.add_assoc]
    rfl
  rw [Reaches]
  exact ⟨h.target, rfl, rfl, slots.update ok (.ofBitVec (pc site 5)),
    slots.outside ok (.ofBitVec (pc site 5))⟩

#print axioms DirectCall.enter

end LeanExe.X86.Link
