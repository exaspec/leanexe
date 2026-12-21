module

public import DirectX86.SyntaxProof
public import DirectX86.OperationList
public import DirectX86.RegisterStart
public import DirectX86.FromBodies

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

def integerOnly (i : Wasm.Instruction) := !(floating i).isSome

theorem Operations.integer (all : Syntax.Checked e.m integerOnly) : Operations e X := by
  refine Operations.of_float ?_
  intro c op use fp
  have := all.used use
  simp [integerOnly,fp] at this

def CompactInputs (m : Wasm.Module) :=
  ∀ {α : Type} {e : Fuel.Env α} {X : Setting}, e.m = m → ∀ {j : Nat} {fn},
    m.funcs[j]? = some fn → directFrame fn = false → Copies e X fn

def MultipleResults (m : Wasm.Module) :=
  ∀ {α : Type} {e : Fuel.Env α} {X : Setting}, e.m = m → ∀ {c : Context e X},
    Syntax.HasResult m c.view.frame.results.length → 1 < c.view.frame.results.length → Outputs c

theorem BodyRules.integer (all : Syntax.Checked m integerOnly)
    (copy : CompactInputs m) (out : MultipleResults m) : BodyRules m im := by
  intro α e X g same _
  subst m
  refine ⟨start_all (fun hit other => copy rfl hit other),Operations.integer all,?_⟩
  intro c arity
  by_cases short : c.view.frame.results.length ≤ 1
  · exact Outputs.short short
  · exact out rfl (all.arity arity) (Nat.lt_of_not_ge short)

theorem BodyRules.direct (all : Syntax.Checked m integerOnly)
    (frames : ∀ f ∈ m.funcs, directFrame f = true ∧ f.results.length ≤ 1) :
    BodyRules m im := by
  refine BodyRules.integer all ?_ ?_
  · intro α e X eq j fn hit other
    exact False.elim (Bool.noConfusion ((frames _ (List.mem_of_getElem? hit)).1.symm.trans other))
  · intro α e X eq c arity big
    obtain ⟨f,mem,result⟩ := arity
    rw [← result] at big
    exact False.elim (Nat.not_le_of_lt big (frames _ mem).2)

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

theorem compiled_direct {src obj : ByteArray} (valid : Encoding.Spec.Validity.Module m)
    (decoded : Encoding.decode src = .ok m) (built : Object.compileObject src = .ok obj)
    (all : Syntax.Checked m integerOnly)
    (frames : ∀ f ∈ m.funcs, directFrame f = true ∧ f.results.length ≤ 1) :
    ∃ im info, Native.compile m = .ok im ∧ Native.Object.describe m im = .ok info ∧
      obj = Native.Object.elf im.code info ∧
      (obj.data.toList.drop 64).take im.code.size = im.code.data.toList ∧ Implements m im :=
  compiled valid decoded built (fun _ _ => BodyRules.direct all frames)

#print axioms BodyRules.integer
#print axioms compiled_direct

end LeanExe.X86.Execution.Sim
