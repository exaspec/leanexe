module

public import DirectX86.SseLowest

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

inductive Test | eq | lt | le

def Test.byte : Test → UInt8 | .eq => 0 | .lt => 1 | .le => 2

def Test.predicate (t : Test) := FloatPredicate.ofByte t.byte.toBitVec

def Test.bytes (t : Test) (wide : Bool) : List UInt8 :=
  [FP.scalarPrefix wide,0x0f,0xc2,0xc1,t.byte]

theorem Test.encoded (t : Test) (wide : Bool) :
    Encoded (t.bytes wide) (cmp wide t.predicate) := by
  cases t <;> cases wide <;> decide +kernel

inductive Calculation | add | sub | mul | div

def Calculation.op : Calculation → FloatOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div

def Calculation.byte : Calculation → UInt8
  | .add => 0x58 | .sub => 0x5c | .mul => 0x59 | .div => 0x5e

def Calculation.bytes (op : Calculation) (wide : Bool) : List UInt8 :=
  [FP.scalarPrefix wide,0x0f,op.byte,0xc1]

theorem Calculation.encoded (op : Calculation) (wide : Bool) :
    Encoded (op.bytes wide) (arith wide op.op 1) := by
  cases op <;> cases wide <;> decide +kernel

theorem selfAdd (wide : Bool) :
    Encoded [FP.scalarPrefix wide,0x0f,0x58,0xc0] (arith wide .add 0) := by
  cases wide <;> decide +kernel

theorem sqrtOp (wide : Bool) :
    Encoded [FP.scalarPrefix wide,0x0f,0x51,0xc0] (root wide) := by
  cases wide <;> decide +kernel

theorem nearestSS : Encoded [0x66,0x0f,0x3a,0x0a,0xc0,8] roundSS := by
  decide +kernel

def ucomi (wide : Bool) (v : VReg) : Instr :=
  .simdFloat (.comis .quiet (if wide then .double else .single) 0 (.legacy (.reg v)))

theorem ucomiSelf (wide : Bool) :
    Encoded (FP.ucomi wide 0xc0) (ucomi wide 0) := by
  cases wide <;> decide +kernel

theorem ucomiOther (wide : Bool) :
    Encoded (FP.ucomi wide 0xc1) (ucomi wide 1) := by
  cases wide <;> decide +kernel

#print axioms Test.encoded
#print axioms Calculation.encoded
#print axioms nearestSS

end LeanExe.X86.Execution.SSE
