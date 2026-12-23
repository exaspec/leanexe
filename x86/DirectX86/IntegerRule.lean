module

public import DirectX86.ConvertWord
public import DirectX86.CompareRule
public import DirectX86.DivideRule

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


theorem Handles.integer {fault : Label} (present : (Native.integer fault op).isSome = true) :
    Handles c op := by
  unfold Native.integer at present
  split at present
  · exact Handles.eqz
  · exact Handles.eqzI64
  · exact Handles.compare32 .eq
  · exact Handles.compare32 .lt
  · exact Handles.compare32 .gt
  · exact Handles.compare32 .le
  · exact Handles.compare32 .ge
  · exact Handles.compare64 .eq
  · exact Handles.compare64 .ne
  · exact Handles.compare64 .ult
  · exact Handles.compare64 .ule
  · exact Handles.compare64 .uge
  · exact Handles.compare64 .slt
  · exact Handles.compare64 .sle
  · exact Handles.narrow .add
  · exact Handles.narrow .and
  · exact Handles.binOp .add
  · exact Handles.binOp .sub
  · exact Handles.binOp .mul
  · exact Handles.binOp .and
  · exact Handles.binOp .or
  · exact Handles.binOp .xor
  · exact Handles.division false
  · exact Handles.division true
  · exact Handles.shift .left
  · exact Handles.shift .logical
  · exact Handles.shift .signed
  · exact Handles.wrap
  · exact Handles.extend
  · exact Handles.extend8
  · contradiction

#print axioms Handles.integer

end LeanExe.X86.Execution.Sim
