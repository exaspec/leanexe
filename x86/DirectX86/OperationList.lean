module

public import DirectX86.LoadRule
public import DirectX86.StoreRule
public import DirectX86.IntegerRule
public import DirectX86.LocalStep
public import DirectX86.BodyCases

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

def FloatRules (e : Fuel.Env α) (X : Setting) : Prop :=
  ∀ {c : Context e X} {op}, Uses e op → (floating op).isSome = true → Handles c op

theorem Operations.of_float (floats : FloatRules e X) : Operations e X := by
  intro c op use _ normal
  by_cases number : (Native.integer c.view.frame.division op).isSome
  · exact Handles.integer number
  by_cases fp : (floating op).isSome
  · exact floats use fp
  have noInt := Option.not_isSome_iff_eq_none.mp number
  have noFloat := Option.not_isSome_iff_eq_none.mp fp
  intro seen level start
  have done (h : Handles c op) := h seen level start
  unfold plain at seen
  split at seen
  · exact done Handles.nop
  · exact done Handles.drop
  · exact done (Handles.const _)
  · exact done (Handles.constI64 _)
  · exact done (Handles.f32Const _)
  · exact done (Handles.f64Const _)
  · exact done (Handles.localGet _)
  · exact done (Handles.localSet _)
  · exact done (Handles.localTee _)
  · exact done (Handles.globalGet _)
  · exact done (Handles.globalSet _)
  · exact done Handles.memorySize
  · exact done Handles.memoryGrow
  · exact done (Handles.load8U _)
  · exact done (Handles.load32 _)
  · exact done (Handles.load64 _)
  · exact done (Handles.store8 _)
  · exact done (Handles.store32 _)
  · exact done (Handles.store64 _)
  · exact False.elim (normal _ rfl)
  · have run := seen.run
    rw [noInt,noFloat] at run
    contradiction

#print axioms Operations.of_float

end LeanExe.X86.Execution.Sim
