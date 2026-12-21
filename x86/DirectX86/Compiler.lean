module

public import DirectX86.FloatRule
public import DirectX86.IntegerBodies

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep Dispatch Slot
open Native Native.Interval Native.Interval.Stays Native.Typed

set_option maxRecDepth 12000

variable {m : Wasm.Module} {im : Native.Image}

theorem BodyRules.of_casts
    (agree : ∀ {α : Type} {e : Fuel.Env α}, e.m = m → Casts e) : BodyRules m im :=
  BodyRules.all (fun same => Operations.of_casts (agree same))

theorem compiler_of_casts (promote : ∀ x, Wasm.f64PromoteF32 x = SSE.promote x)
    (demote : ∀ x, Wasm.f32DemoteF64 x = SSE.demote x) : CompilerCorrect :=
  compiler_of_bodies fun _ => BodyRules.of_casts fun _ => ⟨fun _ => promote,fun _ => demote⟩

theorem compiled_fixed {src obj : ByteArray} (valid : Encoding.Spec.Validity.Module m)
    (decoded : Encoding.decode src = .ok m) (built : Object.compileObject src = .ok obj)
    (all : Syntax.Checked m fixedWidth) :
    ∃ im info, Native.compile m = .ok im ∧ Native.Object.describe m im = .ok info ∧
      obj = Native.Object.elf im.code info ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧ Implements m im :=
  compiled valid decoded built fun _ _ =>
    BodyRules.of_casts fun same => .checked (same.symm ▸ all)

#print axioms compiler_of_casts
#print axioms compiled_fixed

end LeanExe.X86.Execution.Sim
