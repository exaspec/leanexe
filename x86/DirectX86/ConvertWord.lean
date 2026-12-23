module

public import DirectX86.WordArithmetic
public import DirectX86.TypedSign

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

theorem Calculates.wrap (a : UInt64) :
    Calculates c (raw [0x89,0xc0]) a none (some (low32 a).toUInt64) := by
  have effect : SetsKeepingDF truncateA .rax (fun t => ((t.get .rax).setWidth 32).setWidth 64) :=
    fun _ _ _ _ k => Slot.truncate (k _ rfl)
  refine Calculates.instr ?_ effect ?_
  · decide +kernel
  intro g ha _
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  simp [low32,BitVec.toNat_setWidth]

theorem Calculates.extend8 (a : UInt32) :
    Calculates c (raw [0x0f,0xbe,0xc0]) a.toUInt64 none (some (signed8 a).toUInt64) := by
  have effect : SetsKeepingDF signByte .rax (fun t => extendByte (t.get .rax)) :=
    fun _ _ _ _ k => signedMove (k _ rfl)
  refine Calculates.instr ?_ effect ?_
  · decide +kernel
  intro g ha _
  rw [ha,byte_result,low_of_i32]

theorem Handles.wrap : Handles c .wrapI64 := by
  refine Handles.unary (Native.unary .i64 .i32 [0x89,0xc0]) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_i64 ok
  exact .ok (val := .i32 (low32 a)) (fun _ _ _ => .wrapI64) (.i32 _) (Calculates.wrap a)

theorem Handles.extend8 : Handles c .extend8S := by
  refine Handles.unary (Native.unary .i32 .i32 [0x0f,0xbe,0xc0]) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_i32 ok
  exact .ok (val := .i32 (signed8 a)) (fun _ _ _ => .extend8S) (.i32 _) (Calculates.extend8 a)

theorem Handles.extend : Handles c .extendUI32 := by
  refine Handles.unary (Native.unary .i32 .i64 []) (fun _ _ => rfl) rfl
    (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_i32 ok
  refine .ok (val := .i64 a.toUInt64) ?_ (.i64 _) Calculates.identity
  have eq : a.toUInt64 = extendUnsigned32To64 a := by
    apply UInt64.toNat_inj.mp
    simp [extendUnsigned32To64]
  rw [eq]
  exact fun _ _ _ => .extendUI32

#print axioms Handles.wrap
#print axioms Handles.extend8
#print axioms Handles.extend

end LeanExe.X86.Execution.Sim
