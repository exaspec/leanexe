module

public import DirectX86.FloatCast
public import DirectX86.FloatToUnsigned
public import DirectX86.FloatClamp
public import DirectX86.OperationList

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting}

theorem FloatRules.all : FloatRules e X := by
  intro c op present
  unfold Native.floating at present
  split at present
  · exact Handles.floatArithmetic32 .add
  · exact Handles.floatArithmetic32 .sub
  · exact Handles.floatArithmetic32 .mul
  · exact Handles.floatArithmetic32 .div
  · exact Handles.floatArithmetic64 .add
  · exact Handles.floatArithmetic64 .sub
  · exact Handles.floatArithmetic64 .mul
  · exact Handles.floatArithmetic64 .div
  · exact Handles.f32Sqrt
  · exact Handles.f64Sqrt
  · exact Handles.floatCompare32 .eq
  · exact Handles.floatCompare32 .lt
  · exact Handles.floatCompare32 .le
  · exact Handles.floatCompare64 .eq
  · exact Handles.floatCompare64 .lt
  · exact Handles.floatCompare64 .le
  · exact Handles.f32Nearest
  · exact Handles.f32Abs
  · exact Handles.f64Abs
  · exact Handles.f32ConvertI32S
  · exact Handles.f32ConvertI64U
  · exact Handles.f64ConvertI64U
  · exact Handles.i32TruncSatF32S
  · exact Handles.i64TruncSatF32U
  · exact Handles.i64TruncSatF64U
  · exact Handles.f32DemoteF64
  · exact Handles.f64PromoteF32
  · exact Handles.i32ReinterpretF32
  · exact Handles.i64ReinterpretF64
  · exact Handles.f32ReinterpretI32
  · exact Handles.f64ReinterpretI64
  · contradiction

theorem Operations.all : Operations e X := Operations.of_float FloatRules.all

#print axioms FloatRules.all
#print axioms Operations.all

end LeanExe.X86.Execution.Sim
