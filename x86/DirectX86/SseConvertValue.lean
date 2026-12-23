module

public import DirectX86.SseConvertRun
public import DirectX86.SseRound

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

variable {src dst : Bool}

def fromSigned (dst : Bool) (v : Int) : Value dst :=
  (Ieee.ofInt (format dst) Mxcsr.initial v).value

def toSigned (src dst : Bool) (x : Value src) : Value dst :=
  (Ieee.toSigned (format src) {Mxcsr.initial with mode := .towardZero} (width dst) x).value

def castBits (src : Bool) (x : Value src) : Value (!src) :=
  (Ieee.convert (format src) (format (!src)) Mxcsr.initial x).value

theorem apply_zero (src dst : Bool) (op : Conversion) (x : Value src) (c : Mxcsr) :
    applyAt src dst op x c 0 = op.apply c (width dst) x := by
  simp [applyAt,Bits.lane,Bits.slice,Bits.zext]

theorem from_int (p : IeeePrecision) (sz : Size16Up) (n : Nat) {k : Nat}
    (x : Bits k) (c : Mxcsr) :
    (Conversion.apply c n x (.fromInt .signed sz p)).value =
      (Ieee.ofInt p.precision.format c x.toInt).value.zext n := by
  simp only [Conversion.apply,apply_ite FloatResult.value,ite_self]
  rfl

theorem from_value (src dst : Bool) (a : IntRegs) (std : f.standard) :
    (fromValue src dst a f).value =
      fromSigned dst ((a.gpr.get .rax).zext (width src)).toInt := by
  rw [fromValue,apply_zero,sourceGpr,from_int,normalized std]
  have h (w : Bool) (v : Int) (c : Mxcsr) :
      (Ieee.ofInt (ieee w).precision.format c v).value.zext (width w) =
        (Ieee.ofInt (format w) c v).value := by
    cases w <;> exact BitVec.setWidth_eq _
  rw [h]
  rfl

theorem to_value (src dst : Bool) (std : f.standard) :
    (toValue src dst f).value = toSigned src dst (low f src 0) := by
  rw [toValue,apply_zero,normalized std]
  have h (x : Value src) : x.zext (width src) = x := BitVec.setWidth_eq _
  generalize low f src 0 = x
  refine Eq.trans ?_ (congrArg (toSigned src dst) (h x))
  cases src <;> cases dst <;> rfl

theorem cast_value (src : Bool) (a : IntRegs) (std : f.standard) :
    (castValue src a f).value = castBits src (low f src 0) := by
  rw [castValue,apply_zero,normalized std]
  generalize low f src 0 = x
  refine Eq.trans ?_ (congrArg (castBits src) (show x.zext (width src) = x from BitVec.setWidth_eq _))
  refine Eq.trans ?_ (BitVec.setWidth_eq _)
  cases src <;> rfl

#print axioms from_value
#print axioms to_value
#print axioms cast_value

end LeanExe.X86.Execution.SSE
