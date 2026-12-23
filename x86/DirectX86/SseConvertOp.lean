module

public import DirectX86.SseConvertLane

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

theorem cvt_sem (src dst : Bool) (s : WpEnv) (r : Regs) :
    (cvt src dst).exec s.env r =
      putLane dst (applyAt src dst (sourceGpr src dst)
        ((r.gpr.get .rax).zext (width src)) r.mxcsr 0) s.env r := by
  refine Eq.trans ?_ (input_sem src dst (applyAt src dst (sourceGpr src dst)) s r)
  cases src <;> cases dst <;> rfl

theorem cvtt_sem (src dst : Bool) (s : WpEnv) (r : Regs) :
    (cvtt src dst).exec s.env r =
      putGpr dst (applyAt src dst (targetGpr src dst)
        (low (simd r.user) src 0) r.mxcsr 0) s.env r := by
  refine Eq.trans ?_ (output_sem src dst (applyAt src dst (targetGpr src dst)) s r)
  cases src <;> cases dst <;> rfl

theorem cast_sem (src : Bool) (s : WpEnv) (r : Regs) :
    (castFloat src).exec s.env r =
      putLane (!src) (applyAt src (!src) (.float (ieee src) (ieee (!src)))
        (low (simd r.user) src 0) r.mxcsr 0) s.env r := by
  refine Eq.trans ?_ (scalar_sem src (!src) (applyAt src (!src) (.float (ieee src) (ieee (!src)))) s r)
  cases src <;> rfl

#print axioms cvt_sem
#print axioms cvtt_sem
#print axioms cast_sem

end LeanExe.X86.Execution.SSE
