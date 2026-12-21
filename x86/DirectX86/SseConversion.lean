module

public import DirectX86.SseEncoding

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

def ieee (w : Bool) : IeeePrecision := if w then .double else .single

def intSize (w : Bool) : Size32Up := if w then .b64 else .b32

def cvt (src dst : Bool) : Instr :=
  .simdConvert (.fromGpr .signed (intSize src) (ieee dst) (.legacy 0 (.reg .rax)))

def cvtt (src dst : Bool) : Instr :=
  .simdConvert (.toGpr .truncated (ieee src) .signed (intSize dst) .rax (.legacy (.reg 0)))

def castFloat (src : Bool) : Instr :=
  .simdConvert (.scalar (ieee src) (ieee (!src)) (.legacy 0 (.reg 0)))

def cvtBytes (w : Bool) : List UInt8 := [FP.scalarPrefix w,0x48,0x0f,0x2a,0xc0]

def cvttBytes (w : Bool) : List UInt8 := [FP.scalarPrefix w,0x48,0x0f,0x2c,0xc0]

theorem cvt32 : Encoded [0xf3,0x0f,0x2a,0xc0] (cvt false false) := by decide +kernel

theorem cvt64 (w : Bool) : Encoded (cvtBytes w) (cvt true w) := by
  cases w <;> decide +kernel

theorem cvtt32 : Encoded [0xf3,0x0f,0x2c,0xc0] (cvtt false false) := by decide +kernel

theorem cvtt64 (w : Bool) : Encoded (cvttBytes w) (cvtt w true) := by
  cases w <;> decide +kernel

theorem castEncoding (w : Bool) :
    Encoded [FP.scalarPrefix w,0x0f,0x5a,0xc0] (castFloat w) := by
  cases w <;> decide +kernel

#print axioms cvt64
#print axioms cvtt64
#print axioms castEncoding

end LeanExe.X86.Execution.SSE
