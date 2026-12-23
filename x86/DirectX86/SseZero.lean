module

public import DirectX86.SseLimits
public import DirectX86.TypedAbs

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

def clearOne : Instr := .simdInt (.binary .pxor .b64 (.vec (.legacy 1 (.reg 1))))

theorem clearBytes : Encoded [0x66,0x0f,0xef,0xc9] clearOne := by decide +kernel

def clearWord (v : Bits 128) : Bits 128 :=
  let z := zipLanes 64 (fun a b => a ^^^ b) v (v.zext 128)
  (setLanes v [(0,z.lane 64 0),(1,z.lane 64 1)]).zext 128

theorem clear_eq (s : WpEnv) (r : Regs) :
    clearOne.exec s.env r = writeVec .legacy 1 (clearWord ((r.vec.get 1).zext 128)) s.env r := by
  rfl

theorem clear_low (v : Bits 128) : (clearWord v).zext 64 = 0#64 := by
  have z : zipLanes 64 (fun a b => a ^^^ b) v (v.zext 128) = 0#128 := by
    simp [zipLanes,Bits.zext]
    rfl
  have high (x : Bits 128) (y : Bits 64) : (x.splice 64 y).zext 64 = x.zext 64 := by
    ext i
    simp [Bits.splice,Bits.zext]
  rw [clearWord,z]
  change (((v.splice 0 0#64).splice 64 0#64).zext 128).zext 64 = _
  rw [lower _ (by decide),high,splice_low _ _ (by decide) (by decide)]
  rfl

theorem clear_run (wide : Bool) :
    Evaluates clearOne a f fun b u => b = a ∧ low u wide 0 = low f wide 0 ∧
      low u wide 1 = point wide 0 := by
  rintro s r x ok ⟨rfl,rfl⟩ std
  refine dispatch rfl ok (equivalent (clear_eq s r) ?_)
  refine write _ _ fun out eq =>
    ⟨rfl,intRegs r.user,⟨r.vec.set 1 out,r.mxcsr⟩,rfl,.refl,rfl,rfl,std,rfl,?_,?_⟩
  · unfold low
    simp [Table.get_set]
    rfl
  · simp only [low,Table.get_set_self]
    rw [← lower out (by cases wide <;> decide : width wide ≤ 64),
      ← lower out (by decide : 64 ≤ 128),eq,clear_low]
    rfl

#print axioms clear_run

end LeanExe.X86.Execution.SSE
