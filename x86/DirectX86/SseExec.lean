module

public import DirectX86.FrameSlot

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

abbrev Encoded (bs : List UInt8) (i : Instr) :=
  bs.map UInt8.toBitVec ∈ portableEncodings Native.dialect i

def Evaluates (i : Instr) (a : IntRegs) (f : SIMD) (post : IntRegs → SIMD → Prop) : Prop :=
  ∀ ⦃s : WpEnv⦄ ⦃r : Regs⦄ ⦃x : InstrState⦄, Ordinary s.config r → agrees a f r.user →
    f.standard → s.Runs i.dispatch r x fun _ r' y => y = x ∧ ∃ b u,
      r' = update r b u ∧ Still a b ∧ b.rip = a.rip ∧ b.flags.df = a.flags.df ∧
        u.standard ∧ post b u

theorem enabled (ok : Ordinary s.config r) (k : Q () r x) :
    s.Runs (requireSimd .legacy) r x Q := by
  have cr0 : r.cr0 = userCr0 := ok.system.cr0
  have sse : r.cr4.osfxsr = true := (Bool.and_eq_true _ _ |>.mp ok.system.sse).1
  unfold requireSimd
  refine .bind (.done rfl ?_)
  simp only [sse,cr0,userCr0]
  exact .done rfl k

theorem dispatch (unit : i.unit = .simd .legacy) (ok : Ordinary s.config r)
    (run : s.Runs i.exec r x Q) : s.Runs i.dispatch r x Q := by
  unfold Instr.dispatch
  rw [unit]
  exact .bind (enabled ok run)

theorem masked (std : f.standard) : f.mxcsr.masked = Mxcsr.initial.masked := by
  unfold SIMD.standard at std
  have eq := congrArg Mxcsr.masked std
  exact eq

theorem flagged (std : f.standard) (exceptions : List FloatException) :
    SIMD.standard {f with mxcsr := f.mxcsr.flagging exceptions} := std

theorem exceptions (raised : List FloatException) (std : (simd r.user).standard)
    (k : Q () {r with mxcsr := r.mxcsr.flagging raised} x) :
    s.Runs (raiseSimdExceptions raised .mxcsr) r x Q := by
  have all (xs : List FloatException) : xs.all r.mxcsr.masked.get = true := by
    apply List.all_eq_true.mpr
    intro e _
    have m : r.mxcsr.masked = _ := masked std
    rw [m]
    rfl
  unfold raiseSimdExceptions
  refine .bind (.done rfl ?_)
  simp only [all,↓reduceIte,Bool.not_true]
  exact .done rfl k

#print axioms enabled
#print axioms exceptions

end LeanExe.X86.Execution.SSE
