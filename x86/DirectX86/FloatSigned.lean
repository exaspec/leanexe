module

public import DirectX86.SseIntegral
public import DirectX86.SseConvertFrame
public import DirectX86.FloatUnary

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

theorem Calculates.convertSigned (x : UInt32) :
    Calculates c (Native.raw ([0xf3,0x0f,0x2a,0xc0] ++ FP.outputBits false)) x.toUInt64 none
      (some (Wasm.f32ConvertI32S x).toUInt64) := by
  rintro a b st ws y seen ⟨here,lhs,_⟩
  obtain ⟨code,stop⟩ := seen.raw
  rw [stop]
  refine (here.convertBits code cvt32).mono ?_
  rintro z ⟨r,eq⟩
  exact ⟨r,by rw [eq,lhs,narrowValue]; exact SSE.convert32 x⟩

theorem Handles.f32ConvertI32S : Handles c .f32ConvertI32S := by
  refine Handles.unary (Native.unary .i32 .f32 ([0xf3,0x0f,0x2a,0xc0] ++ FP.outputBits false))
    (fun _ _ => rfl) rfl (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_i32 ok
  exact .ok (val := .f32 (Wasm.f32ConvertI32S x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f32 _) (Calculates.convertSigned x)

#print axioms Handles.f32ConvertI32S

end LeanExe.X86.Execution.Sim
