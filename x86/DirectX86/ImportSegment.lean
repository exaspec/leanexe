module

public import DirectX86.CallPoint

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

variable {hf : HostFn α} {decl : ImportDecl}

theorem calling.dispatch
    (site : calling c st i args l prog cs child ty₀ y)
    (code : Emitted g c) (trail : Callers g c.site c.origin c.view.frame.results calls stack)
    (lt : i < e.m.imports.length) (found : e.h.env.funcs[i]? = some hf)
    {P : Nat → Machine → Prop}
    (post : ∀ origin z, ReturnsTo c i ty₀ child origin l prog cs →
      replied e.m c.view.image X child e.h origin (hf.invoke st args) z →
      Execution.Runs X g.host (Related P) [] z) :
    Segment X (g.hostAt (cost (current c stack))) P k [⟨i,st,args⟩] y := by
  refine segment_after (pred := fun b w =>
    Entry e c.view.image X child i st args ⟨b,w,y.f⟩ ∧
    ReturnsTo c i ty₀ child ⟨b,w,y.f⟩ l prog cs) (n := 2) site ?_
  rintro b w ⟨entry,back⟩
  rw [code.image] at entry
  have run := (Callers.push code trail back).extend
    (importRun g.gen.built entry.start entry.ready.rip lt found g.responsive)
  refine run.bind (ys := []) ?_
  intro z reply
  rw [← code.image] at reply
  exact (post _ z back reply).silent

theorem callEffects (hit : e.m.imports[i]? = some decl)
    (take : (l.values.take decl.params.length).reverse = args) :
    effects (ActiveConfig c st l (.call i::prog) cs calls) (.host i) = [⟨i,st,args⟩] := by
  simp [effects,ActiveConfig,Fuel.Env.store,machineStore,hit,take]

#print axioms calling.dispatch
#print axioms callEffects

end LeanExe.X86.Execution.Sim
