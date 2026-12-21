module

public import DirectX86.FloatCast
public import DirectX86.FloatToUnsigned
public import DirectX86.FloatClamp
public import DirectX86.OperationList
public import DirectX86.SyntaxProof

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

structure Casts (e : Fuel.Env α) : Prop where
  promote : Uses e .f64PromoteF32 → ∀ x, Wasm.f64PromoteF32 x = SSE.promote x
  demote : Uses e .f32DemoteF64 → ∀ x, Wasm.f32DemoteF64 x = SSE.demote x

def fixedWidth : Wasm.Instruction → Bool
  | .f64PromoteF32 | .f32DemoteF64 => false
  | _ => true

theorem Casts.checked (all : Syntax.Checked e.m fixedWidth) : Casts e where
  promote used := False.elim (Bool.noConfusion (show false = true from all.used used))
  demote used := False.elim (Bool.noConfusion (show false = true from all.used used))

theorem FloatRules.of_casts (agree : Casts e) : FloatRules e X := by
  intro c op used present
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
  · exact Handles.f32DemoteF64 (agree.demote used)
  · exact Handles.f64PromoteF32 (agree.promote used)
  · exact Handles.i32ReinterpretF32
  · exact Handles.i64ReinterpretF64
  · exact Handles.f32ReinterpretI32
  · exact Handles.f64ReinterpretI64
  · contradiction

theorem Operations.of_casts (agree : Casts e) : Operations e X :=
  Operations.of_float (FloatRules.of_casts agree)

theorem Operations.fixed (all : Syntax.Checked e.m fixedWidth) : Operations e X :=
  Operations.of_casts (.checked all)

#print axioms Operations.fixed
#print axioms Operations.of_casts

end LeanExe.X86.Execution.Sim
