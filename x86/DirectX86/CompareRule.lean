module

public import DirectX86.CompareCalc
public import DirectX86.ScalarRule
public import DirectX86.TypedCompare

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

open Native.Control _root_.X86.Insn _root_.X86.Encode _root_.X86.Decode

theorem Handles.compare64 (s : Relation) : Handles c s.op := by
  refine Handles.binary (compareWords .i64 (condCode s.cond).toUInt8)
    (by cases s <;> intro _ _ <;> rfl) rfl (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w left right
  obtain ⟨a,rfl⟩ := Fuel.type_i64 left
  obtain ⟨b,rfl⟩ := Fuel.type_i64 right
  refine .ok (val := .i32 (s.test a b)) ?_ (.i32 _)
    (Calculates.compare s.cond a b _ (s.correct a b))
  intro prog cs calls
  cases s
  · exact .eqI64 rfl
  · exact .neI64 rfl
  · exact .ltUI64 rfl
  · exact .leUI64 rfl
  · exact .geUI64 rfl
  · exact .ltSI64 rfl
  · exact .leSI64 rfl

theorem widen_eq (a b : UInt32) : a.toUInt64 = b.toUInt64 ↔ a = b := by
  rw [← UInt64.toNat_inj,← UInt32.toNat_inj]
  simp

theorem Handles.compare32 (s : Compare32) : Handles c s.op := by
  refine Handles.binary (compareWords .i32 (condCode s.cond).toUInt8)
    (by cases s <;> intro _ _ <;> rfl) rfl (Stays.bin_t _ _ _) ?_
  intro st ps ls vs v w left right
  obtain ⟨a,rfl⟩ := Fuel.type_i32 left
  obtain ⟨b,rfl⟩ := Fuel.type_i32 right
  refine .ok (val := .i32 (s.test a.toUInt64 b.toUInt64)) ?_ (.i32 _)
    (Calculates.compare s.cond a.toUInt64 b.toUInt64 _ (s.correct _ _))
  intro prog cs calls
  cases s
  · exact .eq (by simp [Compare32.test,Relation.test,widen_eq])
  · exact .ltU (by simp [Compare32.test,Relation.test])
  · exact .gtU (by simp [Compare32.test])
  · exact .leU (by simp [Compare32.test,Relation.test])
  · exact .geU (by simp [Compare32.test,Relation.test])

theorem Handles.eqzI64 : Handles c .eqzI64 := by
  refine Handles.unary (zeroTest .i64) (fun _ _ => rfl) rfl (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_i64 ok
  exact .ok (val := .i32 (zeroValue a)) (fun _ _ _ => .eqzI64 rfl) (.i32 _) (Calculates.eqz a)

theorem Handles.eqz : Handles c .eqz := by
  refine Handles.unary (zeroTest .i32) (fun _ _ => rfl) rfl (Stays.unary_t _ _ _) ?_
  intro st ps ls vs v ok
  obtain ⟨a,rfl⟩ := Fuel.type_i32 ok
  refine .ok (val := .i32 (zeroValue a.toUInt64)) ?_ (.i32 _) (Calculates.eqz a.toUInt64)
  intro prog cs calls
  exact .eqz (by simp [zeroValue, show a.toUInt64 = 0 ↔ a = 0 from widen_eq a 0])

#print axioms Handles.compare64
#print axioms Handles.compare32
#print axioms Handles.eqz
#print axioms Handles.eqzI64

end LeanExe.X86.Execution.Sim
