module

public import DirectX86.SseSignedFrame
public import DirectX86.FloatSigned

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

theorem Calculates.clampSigned (x : UInt32) :
    Calculates c FP.toSigned.emit x.toUInt64 none (some (Wasm.i32TruncSatF32S x).toUInt64) := by
  rintro a b st ws y seen ⟨here,lhs,_⟩
  have run : Seen c.view (Native.raw signedBytes) a () b := seen
  obtain ⟨code,stop⟩ := run.raw
  rw [stop]
  refine (here.signed code).mono ?_
  rintro z ⟨r,eq⟩
  exact ⟨r,by rw [eq,lhs,narrowValue]; exact SSE.clamp32 x⟩

theorem Handles.i32TruncSatF32S : Handles c .i32TruncSatF32S := by
  refine Handles.unary FP.toSigned (fun _ _ => rfl) rfl (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f32 ok
  exact .ok (val := .i32 (Wasm.i32TruncSatF32S x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.i32 _) (Calculates.clampSigned x)

#print axioms Handles.i32TruncSatF32S

end LeanExe.X86.Execution.Sim
