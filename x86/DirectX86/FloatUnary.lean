module

public import DirectX86.SseRootBits
public import DirectX86.SseNearest
public import DirectX86.FloatArithmetic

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

theorem Handles.f32Sqrt : Handles c .f32Sqrt := by
  refine Handles.unary (FP.sqrt false) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f32 ok
  refine .ok (val := .f32 (Wasm.f32Sqrt x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f32 _) (Calculates.floatSqrt (left := x.toUInt64) (wide := false) ?_)
  dsimp only
  erw [narrowValue]
  exact SSE.radical32 x

theorem Handles.f64Sqrt : Handles c .f64Sqrt := by
  refine Handles.unary (FP.sqrt true) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f64 ok
  refine .ok (val := .f64 (Wasm.f64Sqrt x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f64 _) (Calculates.floatSqrt (left := x) (wide := true) ?_)
  dsimp only
  erw [wideValue]
  exact SSE.radical64 x

theorem Handles.f32Nearest : Handles c .f32Nearest := by
  refine Handles.unary (Native.unary .f32 .f32
    (FP.input false ++ [0x66,0x0f,0x3a,0x0a,0xc0,8] ++ FP.canonical false)) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f32 ok
  refine .ok (val := .f32 (Wasm.f32Nearest x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f32 _) (Calculates.floatNearest (left := x.toUInt64) ?_)
  dsimp only
  erw [narrowValue]
  exact SSE.nearest32 x

#print axioms Handles.f32Sqrt
#print axioms Handles.f64Sqrt
#print axioms Handles.f32Nearest

end LeanExe.X86.Execution.Sim
