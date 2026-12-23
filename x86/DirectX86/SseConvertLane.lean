module

public import DirectX86.SseConversion
public import DirectX86.SseFlags

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

open _root_.X86.Sem

def sourceGpr (src dst : Bool) : Conversion :=
  .fromInt .signed (intSize src).embed (ieee dst)

def targetGpr (src dst : Bool) : Conversion :=
  .toInt .truncated (ieee src) .signed (intSize dst).embed

def putGpr (dst : Bool) (y : FloatResult (width dst)) : Sem Unit := do
  let result ← computeLanes .mxcsr [0] 0#64 fun _ _ => y
  setGpr .rax result

def Converter (src dst : Bool) := Value src → Mxcsr → Nat → FloatResult (width dst)

def applyAt (src dst : Bool) (op : Conversion) : Converter src dst :=
  fun x c i => op.apply c (width dst) (x.lane (width src) i)

def inputLane (src dst : Bool) (op : Converter src dst) : Sem Unit := do
  let x := (← regs).gpr.get .rax
  let upper ← readVec 128 0
  let result ← computeLanes .mxcsr [0] upper (op (x.zext (width src)))
  writeVec .legacy 0 result

def outputLane (src dst : Bool) (op : Converter src dst) : Sem Unit := do
  let x ← readVec (width src) 0
  let result ← computeLanes .mxcsr [0] 0#64 (op x)
  setGpr .rax result

def castLane (src dst : Bool) (op : Converter src dst) : Sem Unit := do
  let upper ← readVec 128 0
  let x ← readVec (width src) 0
  let result ← computeLanes .mxcsr [0] upper (op x)
  writeScalar (shape dst) 0 result

theorem input_sem (src dst : Bool) (op : Converter src dst) (s : WpEnv) (r : Regs) :
    inputLane src dst op s.env r =
      putLane dst (op ((r.gpr.get .rax).zext (width src)) r.mxcsr 0) s.env r := by
  cases dst <;> rfl

theorem output_sem (src dst : Bool) (op : Converter src dst) (s : WpEnv) (r : Regs) :
    outputLane src dst op s.env r =
      putGpr dst (op (low (simd r.user) src 0) r.mxcsr 0) s.env r := by
  cases dst <;> rfl

theorem scalar_sem (src dst : Bool) (op : Converter src dst) (s : WpEnv) (r : Regs) :
    castLane src dst op s.env r =
      putLane dst (op (low (simd r.user) src 0) r.mxcsr 0) s.env r := by
  cases dst <;> rfl

#print axioms input_sem
#print axioms output_sem
#print axioms scalar_sem

end LeanExe.X86.Execution.SSE
