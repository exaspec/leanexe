module

public import DirectX86.BodyCases
public import DirectX86.BodySimulation
public import DirectX86.SourceValid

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

variable {cs : List ControlFrame} {calls : List CallFrame} {ty₀ : FuncType}
    {child : Site} {args rest : List Value} {first : Nat} {status : UInt32}

variable {g : Root e X} {stack : List Activation} {s : Site} {origin : Machine}
    {fn : Wasm.Function} {out : ObservableOutcome} {why : TrapReason}
    {src dst : Source α} {xs : List (Request α)} {lab : Builder}

theorem Root.simulation (entries : Entries g) (body : Bodies g)
    (found : e.m.funcs[j]? = some fn) (types : typed args fn.params)
    (entry : Entry e g.image X g.site (e.m.imports.length+j) st args g.origin)
    (reserve : Reserved e.m g.image g.site e.h.env (e.m.imports.length+j) st args)
    (safe : (definedStart e.m g.image e.h (e.m.imports.length+j) fn st args).config.Safe) :
    Execution.Simulation e.m g.image X g.site e.h g.origin
      (definedStart e.m g.image e.h (e.m.imports.length+j) fn st args) := by
  have trail : Callers g g.site g.origin fn.results [] [] := .root
  refine body.simulation safe
    (reserve _ (begin_defined (h := e.h) found types)) ?_ ?_
  · intro fits room
    exact entries found types trail entry (trail.space.mp fits) (trail.available room)
  · intro low
    exact trail.reject found entry (Nat.lt_of_not_ge fun ok =>
      Nat.not_le_of_lt low (trail.space.mpr ok))

def BodyRules (m : Wasm.Module) (im : Native.Image) : Prop :=
  ∀ {α : Type} {e : Fuel.Env α} {X : Setting} (g : Root e X), e.m = m → g.image = im →
    Entries g ∧ Operations e X ∧ Results e X

theorem defined_of_bodies (built : Generated m im lab) (rules : BodyRules m im)
    (found : m.funcs[j]? = some fn) : DefinedCorrect m im j fn := by
  intro α h X s x st args resolved stable responsive start rip types reserve
  have valid : Fuel.ScalarValid m := ⟨built.valid, Native.compile_scalar built.built⟩
  let e : Fuel.Env α := ⟨m,h,valid,resolved⟩
  let g : Root e X := ⟨im,lab,built,stable,responsive,s,x⟩
  obtain ⟨entries,ops,output⟩ := rules g rfl rfl
  obtain ⟨safe,matchFuel⟩ := Fuel.source (im := im) valid resolved found
    start.1.data.toShape start.2.2.2.1 types
  exact ⟨matchFuel,Root.simulation entries (bodies entries ops output) found types
    ⟨⟨start.1,rip⟩,start⟩ reserve safe⟩

theorem implements_of_bodies (built : Generated m im lab) (rules : BodyRules m im) :
    Implements m im :=
  implements_of_defined built.built fun _ _ found => defined_of_bodies built rules found

theorem compiler_of_bodies
    (rules : ∀ {m im lab}, Generated m im lab → BodyRules m im) :
    CompilerCorrect :=
  compiler_of_defined fun built _ _ found => defined_of_bodies built (rules built) found

#print axioms Root.simulation
#print axioms implements_of_bodies
#print axioms compiler_of_bodies

end LeanExe.X86.Execution.Sim
