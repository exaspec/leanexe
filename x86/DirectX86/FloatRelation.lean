module

public import DirectX86.SseOrder
public import DirectX86.FloatCalculation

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

theorem narrowValue (x : UInt32) : Bits.zext (width false) x.toUInt64.toBitVec = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change BitVec.toNat (x.toUInt64.toBitVec.setWidth 32) = _
  simp
  rfl

theorem wideValue (x : UInt64) : Bits.zext (width true) x.toBitVec = x.toBitVec :=
  BitVec.setWidth_eq _

theorem resultBit (b : Bool) :
    (if b then 1#64 else 0#64) = (if b then (1 : UInt32) else 0).toUInt64.toBitVec := by
  cases b <;> rfl

def operation32 : Test → Wasm.Instruction
  | .eq => .f32Eq | .lt => .f32Lt | .le => .f32Le

def compare32 : Test → UInt32 → UInt32 → Bool
  | .eq => f32Eq | .lt => f32Lt | .le => f32Le

theorem compare32_eq (t : Test) (x y : UInt32) :
    t.answer false x.toBitVec y.toBitVec = compare32 t x y := by
  erw [Test.source]
  cases t <;> rfl

theorem Handles.floatCompare32 (t : Test) : Handles c (operation32 t) := by
  refine Handles.binary (FP.comparison false t.byte)
    (by cases t <;> intro _ _ <;> rfl) rfl (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w ht hu
  obtain ⟨x,rfl⟩ := Fuel.type_f32 ht
  obtain ⟨y,rfl⟩ := Fuel.type_f32 hu
  let result : UInt32 := if compare32 t x y then 1 else 0
  refine .ok (val := .i32 result) ?_ (.i32 result) ?_
  · cases t <;> exact fun _ _ _ => .scalarFloat2 rfl rfl rfl
  · refine Calculates.floatTest (left := x.toUInt64) (w := y.toUInt64) (wide := false) t ?_
    rw [narrowValue,narrowValue,compare32_eq]
    exact resultBit _

def operation64 : Test → Wasm.Instruction
  | .eq => .f64Eq | .lt => .f64Lt | .le => .f64Le

def compare64 : Test → UInt64 → UInt64 → Bool
  | .eq => f64Eq | .lt => f64Lt | .le => f64Le

theorem compare64_eq (t : Test) (x y : UInt64) :
    t.answer true x.toBitVec y.toBitVec = compare64 t x y := by
  erw [Test.source]
  cases t <;> rfl

theorem Handles.floatCompare64 (t : Test) : Handles c (operation64 t) := by
  refine Handles.binary (FP.comparison true t.byte)
    (by cases t <;> intro _ _ <;> rfl) rfl (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w ht hu
  obtain ⟨x,rfl⟩ := Fuel.type_f64 ht
  obtain ⟨y,rfl⟩ := Fuel.type_f64 hu
  let result : UInt32 := if compare64 t x y then 1 else 0
  refine .ok (val := .i32 result) ?_ (.i32 result) ?_
  · cases t <;> exact fun _ _ _ => .scalarFloat2 rfl rfl rfl
  · refine Calculates.floatTest (left := x) (w := y) (wide := true) t ?_
    rw [wideValue,wideValue,compare64_eq]
    exact resultBit _

#print axioms Handles.floatCompare32
#print axioms Handles.floatCompare64

end LeanExe.X86.Execution.Sim
