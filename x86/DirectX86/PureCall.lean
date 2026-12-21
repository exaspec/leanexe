module

public import DirectX86.InlineBalance
public import DirectX86.Resumption
public import DirectX86.EntryRule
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
variable {tree : Runtime.Tree fn.numParams} {fuel : Nat} {value : UInt64}

theorem purePath (found : e.m.funcs[j]? = some fn) (types : typed args fn.params)
    (ok : e.good st) (same : Fuel.Here calls)
    (eval : Wasm.run fuel e.m (e.m.imports.length+j) st args.reverse e.h.env =
      .Success vs st) :
    Fuel.Path (invocation e im j fn st args calls stack).config (e.backTo calls st vs) 0
      (.exit calls) := by
  have hit : e.m.funcs[e.m.imports.length+j-e.m.imports.length]? = some fn := by
    simpa using found
  have checked := Fuel.ValidOps.invoke (Fuel.validOps e fuel) same (Nat.not_lt_of_ge
    (Nat.le_add_right _ _)) hit ok (base := []) (vs := args.reverse)
    ⟨args.reverse,(List.append_nil _).symm,types.rev⟩
  have len : fn.numParams = args.reverse.length := by simp [Wasm.Function.numParams,types.length]
  rw [len,List.take_length,List.reverse_reverse,eval] at checked
  cases checked with
  | success _ _ path =>
    rw [List.append_nil]
    exact path

theorem exit_frames {frame : Activation} :
    inlined frame stack ((Fuel.Change.exit calls).after 0) =
      if calls.isEmpty then frame::stack else stack := by
  cases calls <;> rfl

theorem inline_call (found : e.m.funcs[j]? = some fn) (types : typed args fn.params)
    (trail : Callers g s origin fn.results calls stack) (ok : e.good st)
    (sel : selected e.m (e.m.imports.length+j) fn.numParams = some tree)
    (empty : e.m.imports = [])
    (eval : Wasm.run fuel e.m (e.m.imports.length+j) st args.reverse e.h.env =
      .Success vs st)
    (funds : charge e.m g.image (e.m.imports.length+j) ≤ s.budget.toNat)
    (done : Related (Matched g (backTo e st vs calls
      (allocate e.m g.image (e.m.imports.length+j)) stack)) z) :
    Related (Matched g (invocation e g.image j fn st args calls stack)) z := by
  have path := purePath (im := g.image) (stack := stack) found types ok trail.same eval
  obtain ⟨ks,steps,_,order⟩ := path
  have kept := (order (by cases calls <;> simp [Fuel.Change.exit]) empty).2 0
  let frame := allocate e.m g.image (e.m.imports.length+j)
  have chosen : frame.inlines = true := by
    simp [frame,allocate,specialized,found,sel]
  have fit : frame.bytes + cost stack ≤ g.site.budget.toNat := by
    rw [← trail.budget]
    exact Nat.add_le_add_right funds _
  refine delay chosen fit steps kept ?_
  rw [exit_frames]
  exact done

#print axioms purePath
#print axioms inline_call

end LeanExe.X86.Execution.Sim
