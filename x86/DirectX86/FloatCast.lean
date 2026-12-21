module

public import DirectX86.SseCast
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

theorem Calculates.promote (x : UInt32) :
    Calculates c (Native.raw (FP.input false ++ [0xf3,0x0f,0x5a,0xc0] ++ FP.canonical true))
      x.toUInt64 none (some (SSE.promote x)) := by
  rintro a b st ws y seen ⟨here,lhs,_⟩
  obtain ⟨code,stop⟩ := seen.raw
  rw [stop]
  refine (here.castScalar (src := false) code).mono ?_
  rintro z ⟨r,eq⟩
  exact ⟨r,by rw [eq,lhs,narrowValue]; exact SSE.promote_eq x⟩

theorem Handles.f64PromoteF32 (h : ∀ x, Wasm.f64PromoteF32 x = SSE.promote x) :
    Handles c .f64PromoteF32 := by
  refine Handles.unary (Native.unary .f32 .f64
    (FP.input false ++ [0xf3,0x0f,0x5a,0xc0] ++ FP.canonical true))
    (fun _ _ => rfl) rfl (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f32 ok
  refine .ok (val := .f64 (Wasm.f64PromoteF32 x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f64 _) ?_
  rw [h]
  exact Calculates.promote x

theorem Calculates.demote (x : UInt64) :
    Calculates c (Native.raw (FP.input true ++ [0xf2,0x0f,0x5a,0xc0] ++ FP.canonical false))
      x none (some (SSE.demote x).toUInt64) := by
  rintro a b st ws y seen ⟨here,lhs,_⟩
  obtain ⟨code,stop⟩ := seen.raw
  rw [stop]
  refine (here.castScalar (src := true) code).mono ?_
  rintro z ⟨r,eq⟩
  exact ⟨r,by rw [eq,lhs,wideValue]; exact SSE.demote_eq x⟩

theorem Handles.f32DemoteF64 (h : ∀ x, Wasm.f32DemoteF64 x = SSE.demote x) :
    Handles c .f32DemoteF64 := by
  refine Handles.unary (Native.unary .f64 .f32
    (FP.input true ++ [0xf2,0x0f,0x5a,0xc0] ++ FP.canonical false))
    (fun _ _ => rfl) rfl (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨x,rfl⟩ := Fuel.type_f64 ok
  refine .ok (val := .f32 (Wasm.f32DemoteF64 x)) (fun _ _ _ => .scalarFloat1 rfl rfl)
    (.f32 _) ?_
  rw [h]
  exact Calculates.demote x

#print axioms Calculates.promote
#print axioms Calculates.demote
#print axioms Handles.f64PromoteF32
#print axioms Handles.f32DemoteF64

end LeanExe.X86.Execution.Sim
