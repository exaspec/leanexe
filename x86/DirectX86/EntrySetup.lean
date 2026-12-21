module

public import DirectX86.InputCopy
public import DirectX86.FrameOpening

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

def imageView (g : Root e X) (f : Native.Frame) (slots : Nat) : View :=
  ⟨f,g.image,g.labels,slots⟩

theorem room_of_edges (edges : Edges v form start stop a b) :
    v.slots ≤ readWord v.image.code (start+34)/8 := by
  have := edges.slots
  omega

theorem Entry.setup
    (entry : Entry e g.image X s (e.m.imports.length+j) st args origin)
    (found : e.m.funcs[j]? = some fn) (types : typed args fn.params)
    (funds : charge e.m g.image (e.m.imports.length+j) ≤ s.budget.toNat)
    (space : charge e.m g.image (e.m.imports.length+j) ≤ s.stackBytes)
    (defn : Definition e.m g.image g.labels j fn head tail)
    (edges : Edges (imageView g f slots) form head.code.size tail.code.size a b)
    (params : form.params = fn.params) (valid : Encoding.Spec.Validity.Types form.locals)
    (copy : Copies e X form) :
    ∃ F : Allocation e.m g.image X s e.h origin (readWord g.image.code (head.code.size+34))
        (charge e.m g.image (e.m.imports.length+j)) tail.code.size,
      Execution.Runs X g.host
        (Initialized (e := e) (v := imageView g f slots) F st form args a.code.size) [] origin := by
  have openFrame := opening g.gen.built found defn.entry entry.ready entry.start g.stable funds space
  rw [defn.stop] at openFrame
  obtain ⟨F,run⟩ := openFrame
  obtain ⟨first,middle,atFirst,seen,atMiddle⟩ := edges.init
  refine ⟨F,Execution.Runs.bind (xs := []) (ys := []) (of_reaches run origin.f) ?_⟩
  rintro ⟨r,w,u⟩ ⟨⟨ws,here,src,inputs⟩,eq⟩
  change u = origin.f at eq
  subst u
  rw [← atFirst] at here
  rw [← atMiddle]
  exact copy edges.locals edges.capacity seen (room_of_edges edges) valid (params.symm ▸ types)
    (params.symm ▸ (entry.capacity found).1) here src inputs g.host

#print axioms Entry.setup

end LeanExe.X86.Execution.Sim
