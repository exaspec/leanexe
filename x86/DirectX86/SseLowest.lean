module

public import DirectX86.SseLane

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Demo _root_.X86.Insn
open Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {s : WpEnv} {r : Regs} {x : InstrState} {i : Instr}
    {Q : Unit → Regs → InstrState → Prop} {f : SIMD} {a : IntRegs}
    {bs : List UInt8} {g : Gpr} {v : VReg} {wide : Bool}

def at32 (j : VReg) (op : LaneFn .single) : Sem Unit :=
  (_root_.X86.Insn.Scalar.legacy 0 (.reg j) : _root_.X86.Insn.Scalar FloatScalar).run .single op

def at64 (j : VReg) (op : LaneFn .double) : Sem Unit :=
  (_root_.X86.Insn.Scalar.legacy 0 (.reg j) : _root_.X86.Insn.Scalar FloatScalar).run .double op

theorem single (j : VReg) (op : LaneFn .single) (s : WpEnv) (r : Regs) :
    at32 j op s.env r = putLane false (op r.mxcsr
      (low (simd r.user) false 0) (low (simd r.user) false 0)
      (low (simd r.user) false j)) s.env r := by
  rfl

theorem double (j : VReg) (op : LaneFn .double) (s : WpEnv) (r : Regs) :
    at64 j op s.env r = putLane true (op r.mxcsr
      (low (simd r.user) true 0) (low (simd r.user) true 0)
      (low (simd r.user) true j)) s.env r := by
  rfl

def cmp (wide : Bool) (q : FloatPredicate) : Instr :=
  .simdFloat (.cmpScalar q (if wide then .double else .single) (.legacy 0 (.reg 1)))

def predicate : (wide : Bool) → FloatPredicate → ScalarOp wide
  | false, q => fun c x y => q.apply .single c x x y
  | true, q => fun c x y => q.apply .double c x x y

theorem compare (wide : Bool) (q : FloatPredicate) :
    Lane wide (cmp wide q) 1 (predicate wide q) := by
  cases wide
  · exact ⟨rfl,single 1 (q.apply .single)⟩
  · exact ⟨rfl,double 1 (q.apply .double)⟩

def arith (wide : Bool) (op : FloatOp) (v : VReg) : Instr :=
  .simdFloat (.scalar op (if wide then .double else .single) (.legacy 0 (.reg v)))

def arithmetic : (wide : Bool) → FloatOp → ScalarOp wide
  | false, op => fun c x y => op.apply .single c x x y
  | true, op => fun c x y => op.apply .double c x x y

theorem binary (wide : Bool) (op : FloatOp) (v : VReg) :
    Lane wide (arith wide op v) v (arithmetic wide op) := by
  cases wide
  · exact ⟨rfl,single v (op.apply .single)⟩
  · exact ⟨rfl,double v (op.apply .double)⟩

def root (wide : Bool) : Instr :=
  .simdFloat (.sqrtScalar (if wide then .double else .single) (.legacy 0 (.reg 0)))

def radical : (wide : Bool) → ScalarOp wide
  | false => fun c x y => squareRoot .single c x x y
  | true => fun c x y => squareRoot .double c x x y

theorem sqrt (wide : Bool) : Lane wide (root wide) 0 (radical wide) := by
  cases wide
  · exact ⟨rfl,single 0 (squareRoot .single)⟩
  · exact ⟨rfl,double 0 (squareRoot .double)⟩

def rounding := FloatUnaryOp.round ⟨0, some .nearest, .suppressed⟩

def roundSS : Instr := .simdMath (.unaryScalar rounding .single (.legacy 0 (.reg 0)))

def nearestOp : ScalarOp false := fun c x y => rounding.lane .single false c x x y

theorem nearest : Lane false roundSS 0 nearestOp :=
  ⟨rfl,single 0 (rounding.lane .single false)⟩

#print axioms nearest
#print axioms compare
#print axioms binary
#print axioms sqrt

end LeanExe.X86.Execution.SSE
