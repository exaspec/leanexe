module

public import DirectX86.FloatRelation
public import DirectX86.SseSource

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {c : Context e X}
    {a b d : Builder} {m : Wasm.Module} {im : Native.Image}
    {ws us : Words} {st t : Store α} {l r : Locals} {x y z : Machine}
    {base p q i j k n : Nat} {ts ps rs : Stack} {op : Wasm.Instruction}
    {ty : ValueType} {val : Value} {vs ps₀ ls : List Value} {prog : Program}

variable {action : Build Unit} {scalarOp : Scalar} {src dst : ValueType}
    {left word : UInt64} {right output : Option UInt64} {w : UInt64} {first last : Builder}
open SSE _root_.X86.Insn

variable {wide : Bool} {bytes : List UInt8} {instr : Instr}

def binaryOp32 : Calculation → Wasm.Instruction
  | .add => .f32Add | .sub => .f32Sub | .mul => .f32Mul | .div => .f32Div

def calc32 : Calculation → UInt32 → UInt32 → UInt32
  | .add => f32Add | .sub => f32Sub | .mul => f32Mul | .div => f32Div

theorem binary32 (k : Calculation) (x y : UInt32) :
    SSE.result (w := false) k x.toBitVec y.toBitVec = (calc32 k x y).toUInt64.toBitVec := by
  cases k
  · exact SSE.repr_add false x y
  · erw [SSE.result_sub,← SSE.flip32 y]
    exact SSE.repr_add false x (Wasm.IEEE32.negate y)
  · exact SSE.repr_mul false x y
  · exact SSE.repr_div false x y

theorem Handles.floatArithmetic32 (k : Calculation) : Handles c (binaryOp32 k) := by
  refine Handles.binary (FP.arithmetic false k.byte)
    (by cases k <;> intro _ _ <;> rfl) rfl (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w ht hu
  obtain ⟨x,rfl⟩ := Fuel.type_f32 ht
  obtain ⟨y,rfl⟩ := Fuel.type_f32 hu
  refine .ok (val := .f32 (calc32 k x y)) ?_ (.f32 _) ?_
  · cases k <;> exact fun _ _ _ => .scalarFloat2 rfl rfl rfl
  · refine Calculates.floatBinary (left := x.toUInt64) (w := y.toUInt64) (wide := false) k ?_
    rw [narrowValue,narrowValue]
    exact binary32 k x y

def binaryOp64 : Calculation → Wasm.Instruction
  | .add => .f64Add | .sub => .f64Sub | .mul => .f64Mul | .div => .f64Div

def calc64 : Calculation → UInt64 → UInt64 → UInt64
  | .add => f64Add | .sub => f64Sub | .mul => f64Mul | .div => f64Div

set_option exponentiation.threshold 1074 in
theorem binary64 (k : Calculation) (x y : UInt64) :
    SSE.result (w := true) k x.toBitVec y.toBitVec = (calc64 k x y).toBitVec := by
  cases k
  · exact SSE.repr_add true x y
  · erw [SSE.result_sub,← SSE.flip64 y]
    exact SSE.repr_add true x (Wasm.IEEE64.negate y)
  · exact SSE.repr_mul true x y
  · exact SSE.repr_div true x y

theorem Handles.floatArithmetic64 (k : Calculation) : Handles c (binaryOp64 k) := by
  refine Handles.binary (FP.arithmetic true k.byte)
    (by cases k <;> intro _ _ <;> rfl) rfl (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w ht hu
  obtain ⟨x,rfl⟩ := Fuel.type_f64 ht
  obtain ⟨y,rfl⟩ := Fuel.type_f64 hu
  refine .ok (val := .f64 (calc64 k x y)) ?_ (.f64 _) ?_
  · cases k <;> exact fun _ _ _ => .scalarFloat2 rfl rfl rfl
  · refine Calculates.floatBinary (left := x) (w := y) (wide := true) k ?_
    rw [wideValue,wideValue]
    exact binary64 k x y

#print axioms Handles.floatArithmetic32
#print axioms Handles.floatArithmetic64

end LeanExe.X86.Execution.Sim
