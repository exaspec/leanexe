module

public import DirectX86.EntrySetup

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
variable {v : View} {start stop size debit ret : Nat} {last : Builder} {exitStack : Option Stack}
  {F : Allocation e.m v.image X s e.h origin size debit stop}
variable {f : Native.Frame} {slots : Nat} {head tail : Builder} {form : Wasm.Function}

def Accepts (g : Root e X) (j : Nat) (fn : Wasm.Function) : Prop :=
  ∀ {st args calls stack s origin}, typed args fn.params →
    Callers g s origin fn.results calls stack →
    Entry e g.image X s (e.m.imports.length+j) st args origin →
    charge e.m g.image (e.m.imports.length+j) ≤ s.budget.toNat →
    charge e.m g.image (e.m.imports.length+j) ≤ s.stackBytes →
    Execution.Runs X g.host
      (Related (Matched g (invocation e g.image j fn st args calls stack))) [] origin

theorem stackStart (found : e.m.funcs[j]? = some fn)
    (sel : selected e.m (e.m.imports.length+j) fn.numParams = none)
    (copy : Copies e X fn) : Accepts g j fn := by
  intro st args calls stack s origin types trail entry funds space
  obtain ⟨head,tail,defn⟩ := definition g.gen found
  obtain ⟨f,slots,first,last,_,code⟩ := defn.stack g.gen.built found sel
  have valid := (Native.scalar_function e.valid.scalar (List.mem_of_getElem? found)).1
  obtain ⟨F,run⟩ := entry.setup (g := g) found types funds space defn code.toEdges rfl valid copy
  have cap := (entry.capacity found).2
  have res : f.results = fn.results := code.results
  let c : Context e X := ⟨imageView g f slots,_,_,_,last.code.size,s,origin,F,
    room_of_edges code.toEdges,res.symm ▸ cap,code.toEdges.departures⟩
  have ok : Emitted g c := ⟨rfl,g.gen⟩
  have past : Callers g c.site c.origin c.view.frame.results calls stack := by
    change Callers _ s origin f.results _ _
    rw [res]
    exact trail
  have same : invocation e g.image j fn st args calls stack =
      active c st (fn.toLocals args) fn.body [] calls stack := by
    simp only [invocation,active,ActiveConfig,current,c,imageView,res,allocate,specialized,
      Nat.not_lt_of_ge (Nat.le_add_right _ _),↓reduceIte,Nat.add_sub_cancel_left,found,sel,
      Option.isSome_none]
  rw [same]
  refine run.mono ?_
  rintro y ⟨ws,here,locals⟩
  exact ⟨_,.running ok past ⟨ws,_,here,locals,initial_stack code⟩⟩

theorem entries (start : ∀ {j fn}, e.m.funcs[j]? = some fn → Accepts g j fn) : Entries g :=
  fun found => start found

#print axioms stackStart
#print axioms entries

end LeanExe.X86.Execution.Sim
