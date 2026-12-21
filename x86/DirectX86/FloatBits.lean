module

public import DirectX86.ScalarRule
public import DirectX86.TypedAbs
public import DirectX86.WordArithmetic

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
theorem Calculates.abs32 (a : UInt32) :
    Calculates c (raw [0x25,0xff,0xff,0xff,0x7f]) a.toUInt64 none
      (some (Wasm.f32Abs a).toUInt64) := by
  refine Calculates.instr ?_ sets32DF ?_
  · decide +kernel
  intro g ha _
  rw [ha,clear32_correct,low_of_i32]

theorem Calculates.abs64 (a : UInt64) :
    Calculates c (raw [0x48,0x0f,0xba,0xf0,63]) a none
      (some (Wasm.f64Abs a)) := by
  refine Calculates.instr ?_ sets64DF ?_
  · decide +kernel
  intro g ha _
  rw [ha,clear64_correct]

theorem Handles.i32ReinterpretF32 : Handles c .i32ReinterpretF32 := by
  refine Handles.unary (Native.unary .f32 .i32 []) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_f32 ok
  exact .ok (val := .i32 a) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.i32 _) Calculates.identity

theorem Handles.f32ReinterpretI32 : Handles c .f32ReinterpretI32 := by
  refine Handles.unary (Native.unary .i32 .f32 []) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_i32 ok
  exact .ok (val := .f32 a) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f32 _) Calculates.identity

theorem Handles.f32Abs : Handles c .f32Abs := by
  refine Handles.unary (Native.unary .f32 .f32 [0x25,0xff,0xff,0xff,0x7f]) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_f32 ok
  exact .ok (val := .f32 (Wasm.f32Abs a)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f32 _) (Calculates.abs32 a)

theorem Handles.i64ReinterpretF64 : Handles c .i64ReinterpretF64 := by
  refine Handles.unary (Native.unary .f64 .i64 []) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_f64 ok
  exact .ok (val := .i64 a) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.i64 _) Calculates.identity

theorem Handles.f64ReinterpretI64 : Handles c .f64ReinterpretI64 := by
  refine Handles.unary (Native.unary .i64 .f64 []) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_i64 ok
  exact .ok (val := .f64 a) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f64 _) Calculates.identity

theorem Handles.f64Abs : Handles c .f64Abs := by
  refine Handles.unary (Native.unary .f64 .f64 [0x48,0x0f,0xba,0xf0,63]) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_f64 ok
  exact .ok (val := .f64 (Wasm.f64Abs a)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f64 _) (Calculates.abs64 a)

#print axioms Handles.f32Abs
#print axioms Handles.f64Abs

end LeanExe.X86.Execution.Sim
