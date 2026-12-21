module

public import DirectX86.SyntaxProof
public import DirectX86.OperationList
public import DirectX86.RegisterStart
public import DirectX86.FromBodies
public import DirectX86.StringBodies

@[expose] public section

namespace LeanExe.X86.Execution.Sim
open _root_.X86 _root_.X86.User _root_.X86.Demo Wasm Wasm.SmallStep
open Dispatch Slot Native Native.Interval Native.Typed

set_option maxRecDepth 12000

variable {α : Type} {e : Fuel.Env α} {X : Setting} {m : Wasm.Module} {im : Native.Image}

def integerOnly (i : Wasm.Instruction) := !(floating i).isSome

theorem Operations.integer (all : Syntax.Checked e.m integerOnly) : Operations e X := by
  refine Operations.of_float ?_
  intro c op use fp
  have := all.used use
  simp [integerOnly,fp] at this

theorem BodyRules.all (ops : ∀ {α : Type} {e : Fuel.Env α} {X : Setting},
    e.m = m → Operations e X) : BodyRules m im := by
  intro α e X g same _
  exact ⟨start_all (fun _ which => Copies.compact which),ops same,Results.all⟩

theorem BodyRules.integer (all : Syntax.Checked m integerOnly) : BodyRules m im := by
  apply BodyRules.all
  intro α e X same
  subst m
  exact Operations.integer all

theorem compiled {src obj : ByteArray} (valid : Encoding.Spec.Validity.Module m)
    (decoded : Encoding.decode src = .ok m) (built : Object.compileObject src = .ok obj)
    (rules : ∀ im, Native.compile m = .ok im → BodyRules m im) :
    ∃ im info, Native.compile m = .ok im ∧ Native.Object.describe m im = .ok info ∧
      obj = Native.Object.elf im.code info ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧ Implements m im := by
  obtain ⟨im,info,b,done,desc,file,emit,table,link,text,origins⟩ :=
    Native.Object.compiled_origins decoded built
  exact ⟨im,info,done,desc,file,text,implements_of_bodies
    (lab := b) ⟨valid,done,emit,table,link,origins⟩ (rules im done)⟩

theorem compiled_integer {src obj : ByteArray} (valid : Encoding.Spec.Validity.Module m)
    (decoded : Encoding.decode src = .ok m) (built : Object.compileObject src = .ok obj)
    (all : Syntax.Checked m integerOnly) :
    ∃ im info, Native.compile m = .ok im ∧ Native.Object.describe m im = .ok info ∧
      obj = Native.Object.elf im.code info ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧ Implements m im :=
  compiled valid decoded built (fun _ _ => BodyRules.integer all)

#print axioms BodyRules.integer
#print axioms compiled_integer

end LeanExe.X86.Execution.Sim
